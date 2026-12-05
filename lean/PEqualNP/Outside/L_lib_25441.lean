import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25441_aux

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

end PEqualNP.Outside.L_lib_25441_aux

theorem PEqualNP.Outside.L_lib_25441 : ∀ (c n m : ℕ), 1 ≤ n →
  (∀ S : Finset ℕ, S ⊆ Finset.range n → c < S.card →
    ∃ x : ℕ, x ∈ S ∧ ∃ T : Finset ℕ, T ⊆ S.erase x ∧ T.Nonempty ∧ T ≠ S.erase x ∧
      ∀ u : ℕ, u ∈ T → ∀ v : ℕ, v ∈ S.erase x → v ∉ T → PEqualNP.UniformTemplate.adj m u v = false) →
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ∀ S : Finset ℕ, S ⊆ Finset.range n → S.card ≤ c →
      ∃ col : ℕ → Fin 3, ∀ u : ℕ, u ∈ S → ∀ v : ℕ, v ∈ S →
        PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v) := by
  intro c n m hn hcut
  rw [L_lib_25441_aux.threeCol_iff]
  constructor
  · rintro ⟨col, hc⟩ S hS _
    refine ⟨col, fun u hu v hv hadj => hc u v ?_ ?_ hadj⟩
    · exact Finset.mem_range.mp (hS hu)
    · exact Finset.mem_range.mp (hS hv)
  · intro hsmall
    have all : ∀ S : Finset ℕ, S ⊆ Finset.range n →
        ∃ col : ℕ → Fin 3, ∀ u : ℕ, u ∈ S → ∀ v : ℕ, v ∈ S →
          PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v := by
      intro S
      induction S using Finset.strongInduction with
      | H S ih =>
        intro hS
        by_cases hc : S.card ≤ c
        · exact hsmall S hS hc
        · obtain ⟨x, hx, T, hT, hTne, hTneq, hno⟩ := hcut S hS (by omega)
          obtain ⟨y, hy, hyT⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hT, hTneq⟩)
          obtain ⟨t, ht⟩ := hTne
          have hTS : T ⊆ S := fun z hz => Finset.mem_of_mem_erase (hT hz)
          have s1 : insert x T ⊂ S := by
            rw [Finset.ssubset_iff_of_subset (Finset.insert_subset hx hTS)]
            refine ⟨y, Finset.mem_of_mem_erase hy, ?_⟩
            rw [Finset.mem_insert]
            rintro (h | h)
            · exact (Finset.ne_of_mem_erase hy) h
            · exact hyT h
          have s2 : S \ T ⊂ S := by
            rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
            refine ⟨t, hTS ht, ?_⟩
            rw [Finset.mem_sdiff]
            exact fun h => h.2 ht
          obtain ⟨col1, h1⟩ := ih (insert x T) s1 (fun z hz => hS (s1.1 hz))
          obtain ⟨col2, h2⟩ := ih (S \ T) s2 (fun z hz => hS (s2.1 hz))
          obtain ⟨p, pinj, px⟩ := L_lib_25441_aux.rename1 (col1 x) (col2 x)
          have mixed : ∀ u v : ℕ, u ∈ T → v ∈ S → v ∉ T →
              PEqualNP.UniformTemplate.adj m u v = true → p (col1 u) ≠ col2 v := by
            intro u v hu hv hvT hadj heq
            by_cases hvx : v = x
            · rw [hvx, ← px] at heq
              rw [hvx] at hadj
              exact h1 u (Finset.mem_insert_of_mem hu) x (Finset.mem_insert_self x T) hadj (pinj _ _ heq)
            · have := hno u hu v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hvT
              rw [hadj] at this
              exact Bool.noConfusion this
          classical
          refine ⟨fun u => if u ∈ T then p (col1 u) else col2 u, ?_⟩
          intro u hu v hv hadj heq
          by_cases a1 : u ∈ T
          · by_cases a2 : v ∈ T
            · simp only [a1, a2, ite_true] at heq
              exact h1 u (Finset.mem_insert_of_mem a1) v (Finset.mem_insert_of_mem a2) hadj (pinj _ _ heq)
            · simp only [a1, a2, ite_true, ite_false] at heq
              exact mixed u v a1 hv a2 hadj heq
          · by_cases a2 : v ∈ T
            · simp only [a1, a2, ite_true, ite_false] at heq
              rw [L_lib_25441_aux.adj_symm] at hadj
              exact mixed v u a2 hu a1 hadj heq.symm
            · simp only [a1, a2, ite_false] at heq
              exact h2 u (Finset.mem_sdiff.mpr ⟨hu, a1⟩) v (Finset.mem_sdiff.mpr ⟨hv, a2⟩) hadj heq
    obtain ⟨col, hcol⟩ := all (Finset.range n) (Finset.Subset.refl _)
    exact ⟨col, fun u v hu hv hadj => hcol u (Finset.mem_range.mpr hu) v (Finset.mem_range.mpr hv) hadj⟩
