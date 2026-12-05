import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25442_aux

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

/-- two values of one colouring can be renamed onto two values of another with the same equal/different pattern -/
theorem rename2 : ∀ x y x' y' : Fin 3, (x = y ↔ x' = y') →
    ∃ p : Fin 3 → Fin 3, (∀ s t : Fin 3, p s = p t → s = t) ∧ p x = x' ∧ p y = y' := by decide

/-- one value can be renamed onto any other -/
theorem rename1 : ∀ x x' : Fin 3,
    ∃ p : Fin 3 → Fin 3, (∀ s t : Fin 3, p s = p t → s = t) ∧ p x = x' := by decide

end PEqualNP.Outside.L_lib_25442_aux

theorem PEqualNP.Outside.L_lib_25442 : ∀ (n m a b : ℕ) (P : ℕ → Bool), a < n → b < n → a ≠ b → P a = false → P b = false →
  (∀ u v : ℕ, u < n → v < n → P u = true → P v = false → v ≠ a → v ≠ b →
    PEqualNP.UniformTemplate.adj m u v = false) →
  let inn : ℕ → Prop := fun u => P u = true ∨ u = a ∨ u = b
  let out : ℕ → Prop := fun u => P u = false
  let ext : (ℕ → Prop) → Bool → Prop := fun X e =>
    ∃ col : ℕ → Fin 3, (col a = col b ↔ e = true) ∧
      ∀ u v : ℕ, u < n → v < n → X u → X v →
        PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    (ext inn true ∧ ext out true) ∨ (ext inn false ∧ ext out false)) := by
  intro n m a b P ha hb hab hPa hPb hcut inn out ext
  rw [L_lib_25442_aux.threeCol_iff]
  constructor
  · rintro ⟨col, hc⟩
    by_cases h : col a = col b
    · left
      exact ⟨⟨col, by simp [h], fun u v hu hv _ _ hadj => hc u v hu hv hadj⟩,
        ⟨col, by simp [h], fun u v hu hv _ _ hadj => hc u v hu hv hadj⟩⟩
    · right
      exact ⟨⟨col, by simp [h], fun u v hu hv _ _ hadj => hc u v hu hv hadj⟩,
        ⟨col, by simp [h], fun u v hu hv _ _ hadj => hc u v hu hv hadj⟩⟩
  · intro h
    have main : ∀ col1 col2 : ℕ → Fin 3, (col1 a = col1 b ↔ col2 a = col2 b) →
        (∀ u v : ℕ, u < n → v < n → inn u → inn v → PEqualNP.UniformTemplate.adj m u v = true → col1 u ≠ col1 v) →
        (∀ u v : ℕ, u < n → v < n → out u → out v → PEqualNP.UniformTemplate.adj m u v = true → col2 u ≠ col2 v) →
        ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v := by
      intro col1 col2 hpat h1 h2
      obtain ⟨p, pinj, pa, pb⟩ := L_lib_25442_aux.rename2 (col1 a) (col1 b) (col2 a) (col2 b) hpat
      have mixed : ∀ u v : ℕ, u < n → v < n → P u = true → P v = false →
          PEqualNP.UniformTemplate.adj m u v = true → p (col1 u) ≠ col2 v := by
        intro u v hu hv hPu hPv hadj heq
        by_cases hva : v = a
        · rw [hva, ← pa] at heq
          rw [hva] at hadj
          exact h1 u a hu ha (Or.inl hPu) (Or.inr (Or.inl rfl)) hadj (pinj _ _ heq)
        · by_cases hvb : v = b
          · rw [hvb, ← pb] at heq
            rw [hvb] at hadj
            exact h1 u b hu hb (Or.inl hPu) (Or.inr (Or.inr rfl)) hadj (pinj _ _ heq)
          · have := hcut u v hu hv hPu hPv hva hvb
            rw [hadj] at this
            exact Bool.noConfusion this
      refine ⟨fun u => if P u = true then p (col1 u) else col2 u, ?_⟩
      intro u v hu hv hadj heq
      cases hPu : P u <;> cases hPv : P v
      · simp only [hPu, hPv] at heq
        exact h2 u v hu hv hPu hPv hadj (by simpa using heq)
      · simp only [hPu, hPv] at heq
        rw [L_lib_25442_aux.adj_symm] at hadj
        exact mixed v u hv hu hPv hPu hadj (by simpa using heq.symm)
      · simp only [hPu, hPv] at heq
        exact mixed u v hu hv hPu hPv hadj (by simpa using heq)
      · simp only [hPu, hPv] at heq
        exact h1 u v hu hv (Or.inl hPu) (Or.inl hPv) hadj (pinj _ _ (by simpa using heq))
    rcases h with ⟨⟨col1, e1, h1⟩, ⟨col2, e2, h2⟩⟩ | ⟨⟨col1, e1, h1⟩, ⟨col2, e2, h2⟩⟩
    · exact main col1 col2 (by simp at e1 e2; simp [e1, e2]) h1 h2
    · exact main col1 col2 (by simp at e1 e2; simp [e1, e2]) h1 h2
