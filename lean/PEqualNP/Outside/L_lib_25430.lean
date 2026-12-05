import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25430_aux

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

theorem third_eq : ∀ p q r s : Fin 3, p ≠ r → p ≠ s → r ≠ s → q ≠ r → q ≠ s → p = q := by decide

end PEqualNP.Outside.L_lib_25430_aux

theorem PEqualNP.Outside.L_lib_25430 : ∀ n m : ℕ, 1 ≤ n →
  (∀ v : ℕ, 3 ≤ v → v < n →
    ∃ a b w : ℕ, a < v ∧ b < v ∧ w < v ∧
      PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a w = true ∧ PEqualNP.UniformTemplate.adj m b w = true ∧
      PEqualNP.UniformTemplate.adj m v a = true ∧ PEqualNP.UniformTemplate.adj m v b = true) →
  let D : ℕ → ℕ → Prop := fun u v =>
    u < n ∧ v < n ∧ ∃ a b : ℕ, a < n ∧ b < n ∧
      PEqualNP.UniformTemplate.adj m a b = true ∧
      PEqualNP.UniformTemplate.adj m u a = true ∧ PEqualNP.UniformTemplate.adj m u b = true ∧
      PEqualNP.UniformTemplate.adj m v a = true ∧ PEqualNP.UniformTemplate.adj m v b = true
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ∀ u v : ℕ, u < n → v < n → Relation.ReflTransGen D u v → PEqualNP.UniformTemplate.adj m u v = false) := by
  intro n m hn H D
  rw [L_lib_25430_aux.threeCol_iff]
  have Dsymm : ∀ x y : ℕ, D x y → D y x := by
    rintro x y ⟨hx, hy, a, b, ha, hb, hab, hxa, hxb, hya, hyb⟩
    exact ⟨hy, hx, a, b, ha, hb, hab, hya, hyb, hxa, hxb⟩
  have Rsymm : ∀ x y : ℕ, Relation.ReflTransGen D x y → Relation.ReflTransGen D y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (Dsymm _ _ hbc) ih
  constructor
  · rintro ⟨c, hc⟩ u v hu hv hD
    have key : ∀ x y : ℕ, D x y → c x = c y := by
      rintro x y ⟨hx, hy, a, b, ha, hb, hab, hxa, hxb, hya, hyb⟩
      exact L_lib_25430_aux.third_eq (c x) (c y) (c a) (c b) (hc x a hx ha hxa) (hc x b hx hb hxb)
        (hc a b ha hb hab) (hc y a hy ha hya) (hc y b hy hb hyb)
    have key3 : ∀ y : ℕ, Relation.ReflTransGen D u y → c u = c y := by
      intro y h
      induction h with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (key _ _ hbc)
    have key2 : c u = c v := key3 v hD
    cases hadj : PEqualNP.UniformTemplate.adj m u v
    · rfl
    · exact absurd key2 (hc u v hu hv hadj)
  · intro H2
    classical
    have L : ∀ v : ℕ, v < n → ∃ r : ℕ, r < 3 ∧ Relation.ReflTransGen D v r := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro hv
        by_cases h3 : v < 3
        · exact ⟨v, h3, Relation.ReflTransGen.refl⟩
        · obtain ⟨a, b, w, hav, hbv, hwv, hab, haw, hbw, hva, hvb⟩ := H v (by omega) hv
          obtain ⟨r, hr, hwr⟩ := ih w hwv (by omega)
          refine ⟨r, hr, Relation.ReflTransGen.head ?_ hwr⟩
          refine ⟨hv, by omega, a, b, by omega, by omega, hab, hva, hvb, ?_, ?_⟩
          · rw [L_lib_25430_aux.adj_symm]; exact haw
          · rw [L_lib_25430_aux.adj_symm]; exact hbw
    refine ⟨fun v => if Relation.ReflTransGen D v 0 then 0 else if Relation.ReflTransGen D v 1 then 1 else 2, ?_⟩
    intro u v hu hv hadj heq
    have fin : ∀ r : ℕ, Relation.ReflTransGen D u r → Relation.ReflTransGen D v r → False := by
      intro r h1 h2
      have := H2 u v hu hv (h1.trans (Rsymm _ _ h2))
      rw [hadj] at this
      exact Bool.noConfusion this
    by_cases a1 : Relation.ReflTransGen D u 0
    · by_cases a2 : Relation.ReflTransGen D v 0
      · exact fin 0 a1 a2
      · by_cases a3 : Relation.ReflTransGen D v 1
        · simp [a1, a2, a3] at heq
        · simp [a1, a2, a3] at heq
    · by_cases a2 : Relation.ReflTransGen D v 0
      · by_cases a4 : Relation.ReflTransGen D u 1
        · simp [a1, a2, a4] at heq
        · simp [a1, a2, a4] at heq
      · by_cases a4 : Relation.ReflTransGen D u 1
        · by_cases a3 : Relation.ReflTransGen D v 1
          · exact fin 1 a4 a3
          · simp [a1, a2, a3, a4] at heq
        · by_cases a3 : Relation.ReflTransGen D v 1
          · simp [a1, a2, a3, a4] at heq
          · obtain ⟨r, hr, hur⟩ := L u hu
            obtain ⟨s, hs, hvs⟩ := L v hv
            have e1 : r = 2 := by
              interval_cases r
              · exact absurd hur a1
              · exact absurd hur a4
              · rfl
            have e2 : s = 2 := by
              interval_cases s
              · exact absurd hvs a2
              · exact absurd hvs a3
              · rfl
            rw [e1] at hur
            rw [e2] at hvs
            exact fin 2 hur hvs
