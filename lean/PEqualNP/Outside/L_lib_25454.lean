import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25454_aux

/-- adjacency of a pair mask is symmetric -/
theorem adj_symm (m u v : ℕ) :
    PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
  unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx
  rw [Nat.min_comm u v, Nat.max_comm u v]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [ne_comm]

/-- a closed proper part of a two-class set gives a second colouring that is no renaming of c -/
theorem swapT (U V T : Finset ℕ) (E : ℕ → ℕ → Prop) (c : ℕ → Fin 3) (a b : Fin 3) (hab : a ≠ b)
    (hV : ∀ v, v ∈ V ↔ v ∈ U ∧ (c v = a ∨ c v = b))
    (hsym : ∀ x y, x ∈ U → y ∈ U → E x y → E y x) (hprop : ∀ x y, x ∈ U → y ∈ U → E x y → c x ≠ c y)
    (hT : T ⊆ V) (x y : ℕ) (hx : x ∈ T) (hyV : y ∈ V) (hyT : y ∉ T)
    (hclosed : ∀ u, u ∈ T → ∀ v, v ∈ V → E u v → v ∈ T) :
    ∃ c' : ℕ → Fin 3, (∀ p q, p ∈ U → q ∈ U → E p q → c' p ≠ c' q) ∧
      ¬ ∃ π : Equiv.Perm (Fin 3), ∀ v, v ∈ U → c' v = π (c v) := by
  have hTab : ∀ u, u ∈ T → (c u = a ∨ c u = b) := fun u hu => ((hV u).1 (hT hu)).2
  have hTU : ∀ u, u ∈ T → u ∈ U := fun u hu => ((hV u).1 (hT hu)).1
  refine ⟨fun v => if v ∈ T then (if c v = a then b else a) else c v, ?_, ?_⟩
  · intro p q hpU hqU hpq
    have hpqc := hprop p q hpU hqU hpq
    by_cases hp : p ∈ T
    · by_cases hq : q ∈ T
      · simp only [hp, hq, ite_true]
        rcases hTab p hp with h1 | h1 <;> rcases hTab q hq with h2 | h2
        · exact absurd (h1.trans h2.symm) hpqc
        · simp [h1, h2, Ne.symm hab]
        · simp [h1, h2, hab, Ne.symm hab]
        · exact absurd (h1.trans h2.symm) hpqc
      · simp only [hp, hq, ite_true, ite_false]
        have hq1 : c q ≠ a := fun h => hq (hclosed p hp q ((hV q).2 ⟨hqU, Or.inl h⟩) hpq)
        have hq2 : c q ≠ b := fun h => hq (hclosed p hp q ((hV q).2 ⟨hqU, Or.inr h⟩) hpq)
        split_ifs
        · exact Ne.symm hq2
        · exact Ne.symm hq1
    · by_cases hq : q ∈ T
      · simp only [hp, hq, ite_true, ite_false]
        have hp1 : c p ≠ a := fun h => hp (hclosed q hq p ((hV p).2 ⟨hpU, Or.inl h⟩) (hsym p q hpU hqU hpq))
        have hp2 : c p ≠ b := fun h => hp (hclosed q hq p ((hV p).2 ⟨hpU, Or.inr h⟩) (hsym p q hpU hqU hpq))
        split_ifs
        · exact hp2
        · exact hp1
      · simp only [hp, hq, ite_false]
        exact hpqc
  · rintro ⟨π, hπ⟩
    have hy := hπ y ((hV y).1 hyV).1
    have hx' := hπ x (hTU x hx)
    simp only [hyT, hx, ite_true, ite_false] at hy hx'
    rcases hTab x hx with h1 | h1 <;> rcases ((hV y).1 hyV).2 with h2 | h2
    · rw [h1] at hx'
      rw [h2] at hy
      simp only [ite_true] at hx'
      exact hab (hy.trans hx'.symm)
    · rw [h1] at hx'
      rw [h2] at hy
      simp only [ite_true] at hx'
      exact hab (π.injective (hx'.symm.trans hy))
    · rw [h1] at hx'
      rw [h2] at hy
      simp only [Ne.symm hab, ite_false] at hx'
      exact hab (π.injective (hy.symm.trans hx'))
    · rw [h1] at hx'
      rw [h2] at hy
      simp only [Ne.symm hab, ite_false] at hx'
      exact hab (hx'.trans hy.symm)

theorem grow (U V : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E] (c : ℕ → Fin 3) (a b : Fin 3)
    (hV : ∀ v, v ∈ V ↔ v ∈ U ∧ (c v = a ∨ c v = b))
    (hsym : ∀ x y, x ∈ U → y ∈ U → E x y → E y x) (hprop : ∀ x y, x ∈ U → y ∈ U → E x y → c x ≠ c y)
    (hleave : ∀ T : Finset ℕ, T ⊆ V → T.Nonempty → T ≠ V → ∃ u ∈ T, ∃ v ∈ V, v ∉ T ∧ E u v) :
    ∀ (k : ℕ) (T : Finset ℕ), T ⊆ V → T.Nonempty → V.card ≤ T.card + k →
      T.card ≤ ((U ×ˢ U).filter fun p : ℕ × ℕ =>
        E p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ T ∧ p.2 ∈ T).card + 1 →
      V.card ≤ ((U ×ˢ U).filter fun p : ℕ × ℕ =>
        E p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ V ∧ p.2 ∈ V).card + 1 := by
  intro k
  induction k with
  | zero =>
    intro T hT hne hcard hP
    have : T = V := Finset.eq_of_subset_of_card_le hT (by omega)
    rw [this] at hP
    exact hP
  | succ k ih =>
    intro T hT hne hcard hP
    by_cases hTV : T = V
    · rw [hTV] at hP
      exact hP
    · obtain ⟨u, hu, v, hv, hvT, huv⟩ := hleave T hT hne hTV
      have huU : u ∈ U := ((hV u).1 (hT hu)).1
      have hvU : v ∈ U := ((hV v).1 hv).1
      apply ih (insert v T)
      · exact Finset.insert_subset hv hT
      · exact Finset.insert_nonempty _ _
      · rw [Finset.card_insert_of_notMem hvT]
        omega
      · rw [Finset.card_insert_of_notMem hvT]
        have hlt : ((U ×ˢ U).filter fun p : ℕ × ℕ =>
              E p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ T ∧ p.2 ∈ T).card <
            ((U ×ˢ U).filter fun p : ℕ × ℕ =>
              E p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ insert v T ∧ p.2 ∈ insert v T).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · have hcu := ((hV u).1 (hT hu)).2
            have hcv := ((hV v).1 hv).2
            have hne' := hprop u v huU hvU huv
            rcases hcu with hua | hub
            · have hvb : c v = b := by
                rcases hcv with h | h
                · exact absurd (hua.trans h.symm) hne'
                · exact h
              refine ⟨(u, v), ?_, ?_⟩
              · simp [huv, hua, hvb, hu, huU, hvU]
              · simp [hvT]
            · have hva : c v = a := by
                rcases hcv with h | h
                · exact h
                · exact absurd (hub.trans h.symm) hne'
              refine ⟨(v, u), ?_, ?_⟩
              · simp [hsym u v huU hvU huv, hub, hva, hu, huU, hvU]
              · simp [hvT]
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert] at hp ⊢
            tauto
        omega

/-- no second colouring: the two classes hold at most one more vertex than edges between them -/
theorem bound (U : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E] (c : ℕ → Fin 3) (a b : Fin 3) (hab : a ≠ b)
    (hsym : ∀ x y, x ∈ U → y ∈ U → E x y → E y x) (hprop : ∀ x y, x ∈ U → y ∈ U → E x y → c x ≠ c y)
    (huniq : ¬ ∃ c' : ℕ → Fin 3, (∀ p q, p ∈ U → q ∈ U → E p q → c' p ≠ c' q) ∧
      ¬ ∃ π : Equiv.Perm (Fin 3), ∀ v, v ∈ U → c' v = π (c v)) :
    (U.filter fun v : ℕ => c v = a ∨ c v = b).card ≤
      ((U ×ˢ U).filter fun p : ℕ × ℕ => E p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b).card + 1 := by
  have hV : ∀ v, v ∈ (U.filter fun v : ℕ => c v = a ∨ c v = b) ↔ v ∈ U ∧ (c v = a ∨ c v = b) := by
    intro v
    simp
  rcases Finset.eq_empty_or_nonempty (U.filter fun v : ℕ => c v = a ∨ c v = b) with he | ⟨x0, hx0⟩
  · rw [he]
    simp
  · have hleave : ∀ T : Finset ℕ, T ⊆ (U.filter fun v : ℕ => c v = a ∨ c v = b) →
        T.Nonempty → T ≠ (U.filter fun v : ℕ => c v = a ∨ c v = b) →
        ∃ u ∈ T, ∃ v ∈ (U.filter fun v : ℕ => c v = a ∨ c v = b), v ∉ T ∧ E u v := by
      intro T hT hne hTV
      by_contra hcl
      have hclosed : ∀ u, u ∈ T → ∀ v, v ∈ (U.filter fun v : ℕ => c v = a ∨ c v = b) → E u v → v ∈ T := by
        intro u hu v hv huv
        by_contra hvT
        exact hcl ⟨u, hu, v, hv, hvT, huv⟩
      obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hyV, hyT⟩ : ∃ y, y ∈ (U.filter fun v : ℕ => c v = a ∨ c v = b) ∧ y ∉ T := by
        by_contra hno
        apply hTV
        apply Finset.Subset.antisymm hT
        intro y hy
        by_contra hyT
        exact hno ⟨y, hy, hyT⟩
      exact huniq (swapT U _ T E c a b hab hV hsym hprop hT x y hx hyV hyT hclosed)
    have hg := grow U _ E c a b hV hsym hprop hleave
      (U.filter fun v : ℕ => c v = a ∨ c v = b).card {x0}
      (Finset.singleton_subset_iff.2 hx0) (Finset.singleton_nonempty x0) (by omega) (by simp)
    refine le_trans hg (Nat.add_le_add_right (Finset.card_le_card ?_) 1)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

theorem perm3 : ∀ a b : Fin 3, a ≠ b → ∀ e : Fin 3 → Fin 3 → ℕ, ∀ N : Fin 3 → ℕ, ∀ A EE n : ℕ,
    (∀ x y : Fin 3, x ≠ y → N x + N y ≤ e x y + 1) →
    e 0 0 + e 0 1 + e 0 2 + (e 1 0 + e 1 1 + e 1 2) + (e 2 0 + e 2 1 + e 2 2) = A →
    A ≤ 2 * EE → EE + 3 = 2 * n → N 0 + N 1 + N 2 = n →
    e a b + 1 = N a + N b := by
  intro a b hab e N A EE n h hA hA2 hE hN
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h10 := h 1 0 (by decide)
  have h12 := h 1 2 (by decide)
  have h20 := h 2 0 (by decide)
  have h21 := h 2 1 (by decide)
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega

end PEqualNP.Outside.L_lib_25454_aux

theorem PEqualNP.Outside.L_lib_25454 : ∀ (n m : ℕ) (c : ℕ → Fin 3),
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
  (∀ c' : ℕ → Fin 3,
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c' u ≠ c' v) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v : ℕ, v < n → c' v = π (c v)) →
  3 ≤ n →
  ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)).card + 3 = 2 * n →
  (∀ a b : Fin 3, a ≠ b →
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ c p.1 = a ∧ c p.2 = b)).card + 1 =
    ((Finset.range n).filter (fun v : ℕ => c v = a ∨ c v = b)).card) ∧
  (∀ x y : ℕ, x < n → y < n → PEqualNP.UniformTemplate.adj m x y = true →
    ∃ c' : ℕ → Fin 3,
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true →
        ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → c' u ≠ c' v) ∧
      ¬ ∃ π : Equiv.Perm (Fin 3), ∀ v : ℕ, v < n → c' v = π (c v)) := by
  intro n m c hprop huniq hn hE
  have hsym : ∀ x y : ℕ, x ∈ Finset.range n → y ∈ Finset.range n →
      PEqualNP.UniformTemplate.adj m x y = true → PEqualNP.UniformTemplate.adj m y x = true := by
    intro x y _ _ h
    rw [PEqualNP.Outside.L_lib_25454_aux.adj_symm]
    exact h
  have hprop' : ∀ x y : ℕ, x ∈ Finset.range n → y ∈ Finset.range n →
      PEqualNP.UniformTemplate.adj m x y = true → c x ≠ c y :=
    fun x y hx hy h => hprop x y (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) h
  have hu : ¬ ∃ c' : ℕ → Fin 3, (∀ p q, p ∈ Finset.range n → q ∈ Finset.range n →
        PEqualNP.UniformTemplate.adj m p q = true → c' p ≠ c' q) ∧
      ¬ ∃ π : Equiv.Perm (Fin 3), ∀ v, v ∈ Finset.range n → c' v = π (c v) := by
    rintro ⟨c', h1, h2⟩
    obtain ⟨π, hπ⟩ := huniq c' (fun u v hu hv h => h1 u v (Finset.mem_range.2 hu) (Finset.mem_range.2 hv) h)
    exact h2 ⟨π, fun v hv => hπ v (Finset.mem_range.1 hv)⟩
  have hb : ∀ a b : Fin 3, a ≠ b →
      ((Finset.range n).filter fun v : ℕ => c v = a ∨ c v = b).card ≤
      ((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ =>
        PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ c p.1 = a ∧ c p.2 = b).card + 1 :=
    fun a b hab => PEqualNP.Outside.L_lib_25454_aux.bound (Finset.range n)
      (fun x y => PEqualNP.UniformTemplate.adj m x y = true) c a b hab hsym hprop' hu
  have hVc : ∀ a b : Fin 3, a ≠ b → ((Finset.range n).filter fun v : ℕ => c v = a ∨ c v = b).card =
      ((Finset.range n).filter fun v : ℕ => c v = a).card + ((Finset.range n).filter fun v : ℕ => c v = b).card := by
    intro a b hab
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    exact hab (hx.2.symm.trans hx'.2)
  have hS1 : ((Finset.range n).filter fun v : ℕ => c v = 0).card + ((Finset.range n).filter fun v : ℕ => c v = 1).card +
      ((Finset.range n).filter fun v : ℕ => c v = 2).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.range n)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_range, Fin.sum_univ_three] at this
    exact this.symm
  have hA := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (c p.1, c p.2))
      (s := ((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true))
      (t := (Finset.univ : Finset (Fin 3 × Fin 3))) (fun _ _ => Finset.mem_univ _)
  have hfil : ∀ a b : Fin 3,
      ((((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true)).filter
        fun p : ℕ × ℕ => (c p.1, c p.2) = (a, b)).card =
      ((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ =>
        PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ c p.1 = a ∧ c p.2 = b).card := by
    intro a b
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr ?_)
    intro p _
    simp only [Prod.mk.injEq]
  rw [Fintype.sum_prod_type] at hA
  simp only [hfil, Fin.sum_univ_three] at hA
  have hA2 : ((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true).card ≤
      2 * ((Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)).card := by
    have hsub : ((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true) ⊆
        ((Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)) ∪
        ((Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)).image Prod.swap := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Finset.mem_union_left _ (by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨hp.1, h, hp.2⟩)
      · exact absurd (congrArg c h) (hprop' _ _ hp.1.1 hp.1.2 hp.2)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p.2, p.1), ?_, rfl⟩)
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, h, hsym _ _ hp.1.1 hp.1.2 hp.2⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := ((Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)))
      (f := Prod.swap)
    omega
  have part1 : ∀ a b : Fin 3, a ≠ b →
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ c p.1 = a ∧ c p.2 = b)).card + 1 =
    ((Finset.range n).filter (fun v : ℕ => c v = a ∨ c v = b)).card := by
    intro a b hab
    rw [hVc a b hab]
    exact PEqualNP.Outside.L_lib_25454_aux.perm3 a b hab
      (fun a b => ((Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ c p.1 = a ∧ c p.2 = b)).card)
      (fun a => ((Finset.range n).filter fun v : ℕ => c v = a).card) _ _ n
      (fun x y hxy => by rw [← hVc x y hxy]; exact hb x y hxy) hA.symm hA2 hE hS1
  refine ⟨part1, ?_⟩
  intro x y hx hy hxy
  have hcxy := hprop x y hx hy hxy
  have hxU := Finset.mem_range.2 hx
  have hyU := Finset.mem_range.2 hy
  have hlt : ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ =>
        (PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ ¬ (p.1 = x ∧ p.2 = y) ∧ ¬ (p.1 = y ∧ p.2 = x)) ∧
        c p.1 = c x ∧ c p.2 = c y)).card <
      ((Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ => PEqualNP.UniformTemplate.adj m p.1 p.2 = true ∧ c p.1 = c x ∧ c p.2 = c y)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(x, y), ?_, ?_⟩
      · simp [hx, hy, hxy]
      · simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      tauto
  have h1 := part1 (c x) (c y) hcxy
  by_contra hno
  have hbd := PEqualNP.Outside.L_lib_25454_aux.bound (Finset.range n)
    (fun u v => PEqualNP.UniformTemplate.adj m u v = true ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)) c (c x) (c y) hcxy
    (by
      intro u v hu hv h
      refine ⟨hsym u v hu hv h.1, ?_, ?_⟩
      · rintro ⟨e1, e2⟩
        exact h.2.2 ⟨e2, e1⟩
      · rintro ⟨e1, e2⟩
        exact h.2.1 ⟨e2, e1⟩)
    (fun u v hu hv h => hprop' u v hu hv h.1)
    (by
      rintro ⟨c', h1', h2'⟩
      apply hno
      refine ⟨c', ?_, ?_⟩
      · intro u v hu hv hadj hn1 hn2
        exact h1' u v (Finset.mem_range.2 hu) (Finset.mem_range.2 hv) ⟨hadj, hn1, hn2⟩
      · rintro ⟨π, hπ⟩
        exact h2' ⟨π, fun v hv => hπ v (Finset.mem_range.1 hv)⟩)
  omega
