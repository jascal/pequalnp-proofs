import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25418 : ∀ (n len : ℕ) (adj : Fin n → Fin n → Bool)
  (pos neg : ℕ → Fin n → Fin 3 → Bool) (sup : ℕ → Fin n → Fin n → Bool),
  0 < len →
  (∀ i : ℕ, i < len →
    ((∃ v : Fin n, ∀ a : Fin 3, pos i v a = true) ∨
     (∃ (v : Fin n) (a b : Fin 3), a ≠ b ∧ neg i v a = true ∧ neg i v b = true) ∨
     (∃ (u v : Fin n) (a : Fin 3), sup i u v = true ∧ neg i u a = true ∧ neg i v a = true) ∨
     (∃ j k : ℕ, j < i ∧ k < i ∧ ∃ (w : Fin n) (e : Fin 3),
        (∀ (v : Fin n) (a : Fin 3), pos j v a = true → (v = w ∧ a = e) ∨ pos i v a = true) ∧
        (∀ (v : Fin n) (a : Fin 3), neg j v a = true → neg i v a = true) ∧
        (∀ (v : Fin n) (a : Fin 3), pos k v a = true → pos i v a = true) ∧
        (∀ (v : Fin n) (a : Fin 3), neg k v a = true → (v = w ∧ a = e) ∨ neg i v a = true) ∧
        (∀ u v : Fin n, sup j u v = true → sup i u v = true) ∧
        (∀ u v : Fin n, sup k u v = true → sup i u v = true)) ∨
     (∃ j : ℕ, j < i ∧ ∃ f : Fin n → Fin n,
        (∀ (v : Fin n) (a : Fin 3), pos j v a = true → pos i (f v) a = true) ∧
        (∀ (v : Fin n) (a : Fin 3), neg j v a = true → neg i (f v) a = true) ∧
        (∀ u v : Fin n, sup j u v = true → sup i (f u) (f v) = true)))) →
  (∀ (v : Fin n) (a : Fin 3), pos (len - 1) v a = false) →
  (∀ (v : Fin n) (a : Fin 3), neg (len - 1) v a = false) →
  (∀ u v : Fin n, sup (len - 1) u v = true → adj u v = true) →
  ¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n, adj u v = true → c u ≠ c v := by
  intro n len adj pos neg sup hlen hstep hpos hneg hsup hex
  obtain ⟨c0, hc0⟩ := hex
  have inv : ∀ i : ℕ, i < len → ∀ c : Fin n → Fin 3, (∀ u v : Fin n, sup i u v = true → c u ≠ c v) →
      (∃ (v : Fin n) (a : Fin 3), pos i v a = true ∧ c v = a) ∨
      (∃ (v : Fin n) (a : Fin 3), neg i v a = true ∧ c v ≠ a) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi c hc
      rcases hstep i hi with ⟨v, hv⟩ | ⟨v, a, b, hab, ha, hb⟩ | ⟨u, v, a, huv, hu, hv⟩ |
        ⟨j, k, hj, hk, w, e, p1, p2, p3, p4, p5, p6⟩ | ⟨j, hj, f, q1, q2, q3⟩
      · exact Or.inl ⟨v, c v, hv (c v), rfl⟩
      · by_cases h : c v = a
        · exact Or.inr ⟨v, b, hb, fun h2 => hab (h.symm.trans h2)⟩
        · exact Or.inr ⟨v, a, ha, h⟩
      · by_cases h : c u = a
        · exact Or.inr ⟨v, a, hv, fun h2 => hc u v huv (h.trans h2.symm)⟩
        · exact Or.inr ⟨u, a, hu, h⟩
      · rcases ih j hj (by omega) c (fun u v h => hc u v (p5 u v h)) with ⟨v, a, hva, hca⟩ | ⟨v, a, hva, hca⟩
        · rcases p1 v a hva with ⟨rfl, rfl⟩ | h
          · rcases ih k hk (by omega) c (fun u v h => hc u v (p6 u v h)) with ⟨v', a', hva', hca'⟩ | ⟨v', a', hva', hca'⟩
            · exact Or.inl ⟨v', a', p3 v' a' hva', hca'⟩
            · rcases p4 v' a' hva' with ⟨rfl, rfl⟩ | h
              · exact absurd hca hca'
              · exact Or.inr ⟨v', a', h, hca'⟩
          · exact Or.inl ⟨v, a, h, hca⟩
        · exact Or.inr ⟨v, a, p2 v a hva, hca⟩
      · rcases ih j hj (by omega) (fun v => c (f v)) (fun u v h => hc (f u) (f v) (q3 u v h)) with
          ⟨v, a, hva, hca⟩ | ⟨v, a, hva, hca⟩
        · exact Or.inl ⟨f v, a, q1 v a hva, hca⟩
        · exact Or.inr ⟨f v, a, q2 v a hva, hca⟩
  rcases inv (len - 1) (by omega) c0 (fun u v h => hc0 u v (hsup u v h)) with ⟨v, a, hva, _⟩ | ⟨v, a, hva, _⟩
  · rw [hpos v a] at hva
    exact Bool.noConfusion hva
  · rw [hneg v a] at hva
    exact Bool.noConfusion hva
