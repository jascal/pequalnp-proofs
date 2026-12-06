import Mathlib
import PEqualNP.Defs

/-
L-clb-498. Idea: if some member of F has at most one vertex it is rainbow under every map, so the two sets of maps on the left are
the same set. Otherwise every member X of F holds two different vertices a, b, and a k-set K containing X is determined by the
(k-2)-set K minus a, b inside the other q-2 vertices: at most C(q-2, k-2) k-sets contain X, so at most m C(q-2, k-2) accepted
k-sets contain a member of F. The function g plays no part beyond naming the accepted sets.
-/

namespace PEqualNP.Outside.L_clb_502_aux

theorem contain_count (q k : ℕ) (X : Finset (Fin q)) (hX : 1 < X.card) :
    (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧ X ⊆ K)).card ≤ (q - 2).choose (k - 2) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hX
  have hcard : (((Finset.univ : Finset (Fin q)).erase a).erase b).card = q - 2 := by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
    omega
  rw [← hcard, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun K => (K.erase a).erase b)
  · intro K hK
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hK
    obtain ⟨hk, hXK⟩ := hK
    have haK := hXK ha
    have hbK := hXK hb
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ _)), ?_⟩
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hab, hbK]), Finset.card_erase_of_mem haK, hk]
    omega
  · intro K1 h1 K2 h2 h12
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    have e : ∀ K : Finset (Fin q), X ⊆ K → K = insert a (insert b ((K.erase a).erase b)) := by
      intro K hXK
      rw [Finset.insert_erase (by simp [Ne.symm hab, hXK hb]), Finset.insert_erase (hXK ha)]
    rw [e K1 h1.2, e K2 h2.2]
    simp only at h12
    rw [h12]

theorem main : ∀ (q k c m : ℕ) (g : (Fin q → Fin q → Bool) → Bool) (F : Finset (Finset (Fin q))),
  F.card ≤ m →
  (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)).card ≤
      (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false ∧
        ∃ X ∈ F, ∀ u ∈ X, ∀ u' ∈ X, u ≠ u' → χ u ≠ χ u')).card ∨
    (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧
        g (fun i j => decide (i ∈ K ∧ j ∈ K ∧ i ≠ j)) = true)).card ≤
      (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧
        g (fun i j => decide (i ∈ K ∧ j ∈ K ∧ i ≠ j)) = true ∧ ∀ X ∈ F, ¬ X ⊆ K)).card +
        m * (q - 2).choose (k - 2) := by
  classical
  intro q k c m g F hF
  by_cases h : ∃ X ∈ F, X.card ≤ 1
  · left
    obtain ⟨X, hX, hc⟩ := h
    apply Finset.card_le_card
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    refine ⟨hχ, X, hX, ?_⟩
    intro u hu u' hu' hne
    exact absurd (Finset.card_le_one.mp hc u hu u' hu') hne
  · right
    simp only [not_exists, not_and, not_le] at h
    have hsub : (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧
        g (fun i j => decide (i ∈ K ∧ j ∈ K ∧ i ≠ j)) = true)) ⊆
        (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧
          g (fun i j => decide (i ∈ K ∧ j ∈ K ∧ i ≠ j)) = true ∧ ∀ X ∈ F, ¬ X ⊆ K)) ∪
        F.biUnion (fun X => Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧ X ⊆ K)) := by
      intro K hK
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      by_cases hc : ∀ X ∈ F, ¬ X ⊆ K
      · exact Or.inl ⟨hK.1, hK.2, hc⟩
      · simp only [not_forall, not_not] at hc
        obtain ⟨X, hX, hXK⟩ := hc
        exact Or.inr ⟨X, hX, hK.1, hXK⟩
    have hbi : (F.biUnion (fun X => Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧ X ⊆ K))).card
        ≤ m * (q - 2).choose (k - 2) := by
      calc _ ≤ ∑ X ∈ F, (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧ X ⊆ K)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ F, (q - 2).choose (k - 2) :=
            Finset.sum_le_sum (fun X hX => contain_count q k X (h X hX))
        _ = F.card * (q - 2).choose (k - 2) := by simp
        _ ≤ m * (q - 2).choose (k - 2) := Nat.mul_le_mul_right _ hF
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left hbi _

end PEqualNP.Outside.L_clb_502_aux

theorem PEqualNP.Outside.L_clb_502 : ∀ (q k c m : ℕ) (g : (Fin q → Fin q → Bool) → Bool) (F : Finset (Finset (Fin q))),
  F.card ≤ m →
  (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)).card ≤
      (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false ∧
        ∃ X ∈ F, ∀ u ∈ X, ∀ u' ∈ X, u ≠ u' → χ u ≠ χ u')).card ∨
    (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧
        g (fun i j => decide (i ∈ K ∧ j ∈ K ∧ i ≠ j)) = true)).card ≤
      (Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧
        g (fun i j => decide (i ∈ K ∧ j ∈ K ∧ i ≠ j)) = true ∧ ∀ X ∈ F, ¬ X ⊆ K)).card +
        m * (q - 2).choose (k - 2) := PEqualNP.Outside.L_clb_502_aux.main
