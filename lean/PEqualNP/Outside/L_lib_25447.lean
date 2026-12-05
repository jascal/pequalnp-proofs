import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25447_aux

theorem grow {s k : ℕ} (Adj : Fin s → Fin s → Prop) [DecidableRel Adj] (c : Fin s → Fin k) (a b : Fin k)
    (V : Finset (Fin s)) (hV : ∀ v, v ∈ V ↔ (c v = a ∨ c v = b))
    (hsym : ∀ x y, Adj x y → Adj y x) (hprop : ∀ x y, Adj x y → c x ≠ c y)
    (hleave : ∀ T : Finset (Fin s), T ⊆ V → T.Nonempty → T ≠ V → ∃ u ∈ T, ∃ v ∈ V, v ∉ T ∧ Adj u v) :
    ∀ (m : ℕ) (T : Finset (Fin s)), T ⊆ V → T.Nonempty → V.card ≤ T.card + m →
      T.card ≤ (Finset.univ.filter fun p : Fin s × Fin s =>
        Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ T ∧ p.2 ∈ T).card + 1 →
      V.card ≤ (Finset.univ.filter fun p : Fin s × Fin s =>
        Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ V ∧ p.2 ∈ V).card + 1 := by
  intro m
  induction m with
  | zero =>
    intro T hT hne hcard hP
    have : T = V := Finset.eq_of_subset_of_card_le hT (by omega)
    rw [this] at hP
    exact hP
  | succ m ih =>
    intro T hT hne hcard hP
    by_cases hTV : T = V
    · rw [hTV] at hP
      exact hP
    · obtain ⟨u, hu, v, hv, hvT, huv⟩ := hleave T hT hne hTV
      apply ih (insert v T)
      · exact Finset.insert_subset hv hT
      · exact Finset.insert_nonempty _ _
      · rw [Finset.card_insert_of_notMem hvT]
        omega
      · rw [Finset.card_insert_of_notMem hvT]
        have hlt : (Finset.univ.filter fun p : Fin s × Fin s =>
              Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ T ∧ p.2 ∈ T).card <
            (Finset.univ.filter fun p : Fin s × Fin s =>
              Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b ∧ p.1 ∈ insert v T ∧ p.2 ∈ insert v T).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · have hcu := (hV u).1 (hT hu)
            have hcv := (hV v).1 hv
            have hne' := hprop u v huv
            rcases hcu with hua | hub
            · have hvb : c v = b := by
                rcases hcv with h | h
                · exact absurd (hua.trans h.symm) hne'
                · exact h
              refine ⟨(u, v), ?_, ?_⟩
              · simp [huv, hua, hvb, hu]
              · simp [hvT]
            · have hva : c v = a := by
                rcases hcv with h | h
                · exact h
                · exact absurd (hub.trans h.symm) hne'
              refine ⟨(v, u), ?_, ?_⟩
              · simp [hsym u v huv, hub, hva, hu]
              · simp [hvT]
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hp ⊢
            tauto
        omega

theorem pair {s k : ℕ} (Adj : Fin s → Fin s → Prop) [DecidableRel Adj]
    (hsym : ∀ x y, Adj x y → Adj y x) (c : Fin s → Fin k) (hprop : ∀ x y, Adj x y → c x ≠ c y)
    (huniq : ∀ c' : Fin s → Fin k, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin k), ∀ v, c' v = π (c v))
    (a b : Fin k) (hab : a ≠ b) :
    (Finset.univ.filter fun v : Fin s => c v = a).card + (Finset.univ.filter fun v : Fin s => c v = b).card ≤
      (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b).card + 1 := by
  have hVc : (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b).card =
      (Finset.univ.filter fun v : Fin s => c v = a).card + (Finset.univ.filter fun v : Fin s => c v = b).card := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hab (hx.symm.trans hx')
  rw [← hVc]
  have hV : ∀ v, v ∈ (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b) ↔ (c v = a ∨ c v = b) := by
    intro v
    simp
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b) with he | ⟨x0, hx0⟩
  · rw [he]
    simp
  · have hleave : ∀ T : Finset (Fin s), T ⊆ (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b) →
        T.Nonempty → T ≠ (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b) →
        ∃ u ∈ T, ∃ v ∈ (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b), v ∉ T ∧ Adj u v := by
      intro T hT hne hTV
      by_contra hcl
      have hclosed : ∀ u, u ∈ T → ∀ v, (c v = a ∨ c v = b) → Adj u v → v ∈ T := by
        intro u hu v hv huv
        by_contra hvT
        exact hcl ⟨u, hu, v, (hV v).2 hv, hvT, huv⟩
      have hTab : ∀ u, u ∈ T → (c u = a ∨ c u = b) := fun u hu => (hV u).1 (hT hu)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hyV, hyT⟩ : ∃ y, y ∈ (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b) ∧ y ∉ T := by
        by_contra hno
        apply hTV
        apply Finset.Subset.antisymm hT
        intro y hy
        by_contra hyT
        exact hno ⟨y, hy, hyT⟩
      obtain ⟨π, hπ⟩ := huniq (fun v => if v ∈ T then (if c v = a then b else a) else c v) (by
        intro p q hpq
        have hpqc := hprop p q hpq
        by_cases hp : p ∈ T
        · by_cases hq : q ∈ T
          · simp only [hp, hq, ite_true]
            rcases hTab p hp with h1 | h1 <;> rcases hTab q hq with h2 | h2
            · exact absurd (h1.trans h2.symm) hpqc
            · simp [h1, h2, Ne.symm hab]
            · simp [h1, h2, hab, Ne.symm hab]
            · exact absurd (h1.trans h2.symm) hpqc
          · simp only [hp, hq, ite_true, ite_false]
            have hq1 : c q ≠ a := fun h => hq (hclosed p hp q (Or.inl h) hpq)
            have hq2 : c q ≠ b := fun h => hq (hclosed p hp q (Or.inr h) hpq)
            split_ifs
            · exact Ne.symm hq2
            · exact Ne.symm hq1
        · by_cases hq : q ∈ T
          · simp only [hp, hq, ite_true, ite_false]
            have hp1 : c p ≠ a := fun h => hp (hclosed q hq p (Or.inl h) (hsym p q hpq))
            have hp2 : c p ≠ b := fun h => hp (hclosed q hq p (Or.inr h) (hsym p q hpq))
            split_ifs
            · exact hp2
            · exact hp1
          · simp only [hp, hq, ite_false]
            exact hpqc)
      have hy := hπ y
      have hx' := hπ x
      simp only [hyT, hx, ite_true, ite_false] at hy hx'
      rcases hTab x hx with h1 | h1 <;> rcases (hV y).1 hyV with h2 | h2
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
    have hg := grow Adj c a b _ hV hsym hprop hleave
      (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b).card {x0}
      (Finset.singleton_subset_iff.2 hx0) (Finset.singleton_nonempty x0) (by omega) (by simp)
    refine le_trans hg (Nat.add_le_add_right (Finset.card_le_card ?_) 1)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

end PEqualNP.Outside.L_lib_25447_aux

theorem PEqualNP.Outside.L_lib_25447 : ∀ (k s : ℕ) (Adj : Fin s → Fin s → Prop) [DecidableRel Adj],
  (∀ x y, Adj x y → Adj y x) →
  ∀ c : Fin s → Fin k, (∀ x y, Adj x y → c x ≠ c y) →
  (∀ c' : Fin s → Fin k, (∀ x y, Adj x y → c' x ≠ c' y) →
    ∃ π : Equiv.Perm (Fin k), ∀ v, c' v = π (c v)) →
  (k - 1) * s ≤ (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2).card + k * (k - 1) / 2 := by
  intro k s Adj _ hsym c hprop huniq
  have hpair := PEqualNP.Outside.L_lib_25447_aux.pair Adj hsym c hprop huniq
  generalize hn : (fun a : Fin k => (Finset.univ.filter fun v : Fin s => c v = a).card) = n at *
  generalize he : (fun a b : Fin k =>
    (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b).card) = e at *
  have hpair' : ∀ a b : Fin k, a ≠ b → n a + n b ≤ e a b + 1 := by
    intro a b hab
    have := hpair a b hab
    rw [← hn, ← he]
    exact this
  have hS1 : (Finset.univ : Finset (Fin k)).sum n = s := by
    rw [← hn]
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hA : (Finset.univ : Finset (Fin k)).sum (fun a => (Finset.univ : Finset (Fin k)).sum (fun b => e a b)) =
      (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2).card := by
    rw [← he]
    have := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin s × Fin s => (c p.1, c p.2))
      (s := (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2))
      (t := (Finset.univ : Finset (Fin k × Fin k))) (fun _ _ => Finset.mem_univ _)
    rw [this, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr ?_)
    intro p _
    simp only [Prod.mk.injEq]
  have hA2 : (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2).card ≤
      2 * (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2).card := by
    have hsub : (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2) ⊆
        (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2) ∪
        (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2).image Prod.swap := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Finset.mem_union_left _ (by simp [h, hp])
      · exact absurd (congrArg c h) (hprop _ _ hp)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p.2, p.1), ?_, rfl⟩)
        simp [h, hsym _ _ hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2))
      (f := Prod.swap)
    omega
  have hce : ∀ a : Fin k, ((Finset.univ : Finset (Fin k)).erase a).card = k - 1 := by
    intro a
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ a : Fin k, ((Finset.univ : Finset (Fin k)).erase a).sum (fun b => n a + n b) + n a = (k - 1) * n a + s := by
    intro a
    rw [Finset.sum_add_distrib, Finset.sum_const, hce, smul_eq_mul, add_assoc,
      Finset.sum_erase_add _ _ (Finset.mem_univ a), hS1]
  have h2 : (Finset.univ : Finset (Fin k)).sum (fun a => ((Finset.univ : Finset (Fin k)).erase a).sum (fun b => n a + n b)) + s
      = (k - 1) * s + k * s := by
    have := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl (fun a _ => h1 a)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hS1, ← Finset.mul_sum, hS1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact this
  have h3 : (Finset.univ : Finset (Fin k)).sum (fun a => ((Finset.univ : Finset (Fin k)).erase a).sum (fun b => e a b + 1))
      ≤ (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2).card + k * (k - 1) := by
    rw [← hA]
    have : ∀ a : Fin k, ((Finset.univ : Finset (Fin k)).erase a).sum (fun b => e a b + 1) ≤
        (Finset.univ : Finset (Fin k)).sum (fun b => e a b) + (k - 1) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_const, hce, smul_eq_mul, mul_one]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) _
    refine le_trans (Finset.sum_le_sum (fun a _ => this a)) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h4 : (Finset.univ : Finset (Fin k)).sum (fun a => ((Finset.univ : Finset (Fin k)).erase a).sum (fun b => n a + n b))
      ≤ (Finset.univ : Finset (Fin k)).sum (fun a => ((Finset.univ : Finset (Fin k)).erase a).sum (fun b => e a b + 1)) := by
    refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b hb => hpair' a b ?_))
    exact (Finset.ne_of_mem_erase hb).symm
  have hks : k * s = (k - 1) * s + s := by
    rcases k with _ | k
    · have : s = 0 := by
        by_contra hs
        exact (c ⟨0, Nat.pos_of_ne_zero hs⟩).elim0
      simp [this]
    · simp [Nat.succ_mul]
  have hq := Nat.div_add_mod (k * (k - 1)) 2
  have hev : (k * (k - 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self k)
  omega
