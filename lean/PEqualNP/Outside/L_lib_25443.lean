import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25443_aux

/-- adjacency of a pair mask is symmetric -/
theorem adj_symm (m u v : ℕ) :
    PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
  unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx
  rw [Nat.min_comm u v, Nat.max_comm u v]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [ne_comm]

/-- adjacency of a pair mask has no loop -/
theorem adj_irrefl (m u : ℕ) : PEqualNP.UniformTemplate.adj m u u = false := by
  unfold PEqualNP.UniformTemplate.adj
  simp

/-- the base-3 code of the first n values of col -/
def enc (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => enc col n + col n * 3 ^ n

theorem enc_lt (col : ℕ → ℕ) (h : ∀ u, col u < 3) : ∀ n, enc col n < 3 ^ n
  | 0 => by simp [enc]
  | n + 1 => by
    have h1 := enc_lt col h n
    have h2 : col n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (h n))
    simp only [enc, pow_succ]
    generalize col n * 3 ^ n = Q at *
    generalize 3 ^ n = P at *
    omega

theorem enc_dig (col : ℕ → ℕ) (h : ∀ u, col u < 3) :
    ∀ n u, u < n → enc col n / 3 ^ u % 3 = col u
  | 0, u, hu => absurd hu (Nat.not_lt_zero _)
  | n + 1, u, hu => by
    simp only [enc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · have e : col n * 3 ^ n = 3 ^ u * (3 * (col n * 3 ^ (n - u - 1))) := by
        have e2 : 3 ^ n = 3 ^ u * (3 * 3 ^ (n - u - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        rw [e2]
        ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.add_mul_mod_self_left]
      exact enc_dig col h n u hlt
    · subst heq
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)),
        Nat.div_eq_of_lt (enc_lt col h u), Nat.zero_add]
      exact Nat.mod_eq_of_lt (h u)

/-- threeCol of the definitions root says: some map to Fin 3 separates adjacent vertices below n.
    One direction is the content of checked row L-lib-25379 (seat-d4alg-1); proved here again from scratch. -/
theorem threeCol_iff (n m : ℕ) :
    PEqualNP.UniformTemplate.threeCol n m = true ↔
      ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n →
        PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v := by
  unfold PEqualNP.UniformTemplate.threeCol
  constructor
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨c, _, hc⟩ := h
    refine ⟨fun u => ⟨PEqualNP.UniformTemplate.dig 3 c (u + 1), Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    intro u v hu hv hadj heq
    rw [List.all_eq_true] at hc
    have h1 := hc u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    have h3 : PEqualNP.UniformTemplate.dig 3 c (u + 1) = PEqualNP.UniformTemplate.dig 3 c (v + 1) :=
      congrArg Fin.val heq
    simp [hadj, h3] at h2
  · rintro ⟨c, hc⟩
    rw [List.any_eq_true]
    have hlt : ∀ u, (fun u => (c u).val) u < 3 := fun u => (c u).isLt
    refine ⟨enc (fun u => (c u).val) n, List.mem_range.mpr (enc_lt _ hlt n), ?_⟩
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have du : PEqualNP.UniformTemplate.dig 3 (enc (fun u => (c u).val) n) (u + 1) = (c u).val := by
      unfold PEqualNP.UniformTemplate.dig
      simp only [Nat.add_sub_cancel]
      exact enc_dig _ hlt n u hu
    have dv : PEqualNP.UniformTemplate.dig 3 (enc (fun u => (c u).val) n) (v + 1) = (c v).val := by
      unfold PEqualNP.UniformTemplate.dig
      simp only [Nat.add_sub_cancel]
      exact enc_dig _ hlt n v hv
    rw [du, dv]
    by_cases ha : PEqualNP.UniformTemplate.adj m u v = true
    · have := hc u v hu hv ha
      simp [ha, Fin.val_inj, this]
    · simp [ha]

theorem four_in_three : ∀ p q r s : Fin 3, p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s := by decide

end PEqualNP.Outside.L_lib_25443_aux

theorem PEqualNP.Outside.L_lib_25443 : ∀ n m : ℕ,
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ∃ R : ℕ → ℕ → Prop,
      (∀ u v : ℕ, u < n → v < n → R u v → R v u) ∧
      (∀ u v w : ℕ, u < n → v < n → w < n → R u v → R v w → R u w) ∧
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → ¬ R u v) ∧
      (∀ a b c d : ℕ, a < n → b < n → c < n → d < n →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        R a b ∨ R a c ∨ R a d ∨ R b c ∨ R b d ∨ R c d)) := by
  intro n m
  rw [L_lib_25443_aux.threeCol_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u v => c u = c v, ?_, ?_, ?_, ?_⟩
    · intro u v _ _ h; exact h.symm
    · intro u v w _ _ _ h1 h2; exact h1.trans h2
    · intro u v hu hv h; exact hc u v hu hv h
    · intro a b c' d _ _ _ _ _ _ _ _ _ _
      exact L_lib_25443_aux.four_in_three (c a) (c b) (c c') (c d)
  · rintro ⟨R, hs, ht, he, h4⟩
    classical
    by_cases hn : n = 0
    · exact ⟨fun _ => 0, fun u v hu => absurd hu (by omega)⟩
    have h0 : 0 < n := Nat.pos_of_ne_zero hn
    have Psymm : ∀ x y : ℕ, x < n → y < n → (x = y ∨ R x y) → (y = x ∨ R y x) := by
      intro x y hx hy h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (hs x y hx hy h)
    have Ptrans : ∀ x y z : ℕ, x < n → y < n → z < n → (x = y ∨ R x y) → (y = z ∨ R y z) → (x = z ∨ R x z) := by
      intro x y z hx hy hz h1 h2
      rcases h1 with h1 | h1
      · rw [h1]; exact h2
      · rcases h2 with h2 | h2
        · rw [← h2]; exact Or.inr h1
        · exact Or.inr (ht x y z hx hy hz h1 h2)
    have noedge : ∀ x y : ℕ, x < n → y < n → (x = y ∨ R x y) →
        PEqualNP.UniformTemplate.adj m x y = true → False := by
      intro x y hx hy h hadj
      rcases h with h | h
      · rw [h, L_lib_25443_aux.adj_irrefl] at hadj
        exact Bool.false_ne_true hadj
      · exact he x y hx hy hadj h
    by_cases hb : ∃ b : ℕ, b < n ∧ ¬ (0 = b ∨ R 0 b)
    · obtain ⟨b, hbn, hb0⟩ := hb
      refine ⟨fun v => if (0 = v ∨ R 0 v) then 0 else if (b = v ∨ R b v) then 1 else 2, ?_⟩
      intro u v hu hv hadj heq
      by_cases a1 : (0 = u ∨ R 0 u)
      · by_cases a2 : (0 = v ∨ R 0 v)
        · exact noedge u v hu hv (Ptrans u 0 v hu h0 hv (Psymm 0 u h0 hu a1) a2) hadj
        · by_cases a3 : (b = v ∨ R b v)
          · simp [a1, a2, a3] at heq
          · simp [a1, a2, a3] at heq
      · by_cases a2 : (0 = v ∨ R 0 v)
        · by_cases a4 : (b = u ∨ R b u)
          · simp [a1, a2, a4] at heq
          · simp [a1, a2, a4] at heq
        · by_cases a4 : (b = u ∨ R b u)
          · by_cases a3 : (b = v ∨ R b v)
            · exact noedge u v hu hv (Ptrans u b v hu hbn hv (Psymm b u hbn hu a4) a3) hadj
            · simp [a1, a2, a3, a4] at heq
          · by_cases a3 : (b = v ∨ R b v)
            · simp [a1, a2, a3, a4] at heq
            · have huv : u ≠ v := by
                intro e
                rw [e, L_lib_25443_aux.adj_irrefl] at hadj
                exact Bool.false_ne_true hadj
              have := h4 0 b u v h0 hbn hu hv (fun e => hb0 (Or.inl e)) (fun e => a1 (Or.inl e))
                (fun e => a2 (Or.inl e)) (fun e => a4 (Or.inl e)) (fun e => a3 (Or.inl e)) huv
              rcases this with h | h | h | h | h | h
              · exact hb0 (Or.inr h)
              · exact a1 (Or.inr h)
              · exact a2 (Or.inr h)
              · exact a4 (Or.inr h)
              · exact a3 (Or.inr h)
              · exact he u v hu hv hadj h
    · refine ⟨fun _ => 0, ?_⟩
      intro u v hu hv hadj _
      have a1 : (0 = u ∨ R 0 u) := by
        by_contra h
        exact hb ⟨u, hu, h⟩
      have a2 : (0 = v ∨ R 0 v) := by
        by_contra h
        exact hb ⟨v, hv, h⟩
      exact noedge u v hu hv (Ptrans u 0 v hu h0 hv (Psymm 0 u h0 hu a1) a2) hadj
