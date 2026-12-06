import Mathlib
import PEqualNP.Defs

/-!
Formula version of the open slice floor L-meta-171456: every de Morgan formula (AND, OR, leaves
are inputs or negated inputs) that computes the (v div 16)-clique slice function at the half-edge
layer of v vertices, v >= 64, has at least as many leaves as the checked floor L-meta-171476
gives for k-clique on 2k vertices, k = v div 16.

Credit for reused public proof text, re-proved inside this file:
* section K76: the leaf floor of L-meta-171476, proof file by artemkolmykov (pull request 217100),
  copied whole with its names moved under this file's own names;
* section M95: the half-edge map of L-meta-171495, proof file by rraina (pull request 217711).
New here: section Plug (putting copied, negated and constant bits into the leaves of a formula
never adds leaves) and the short glue.
-/

namespace PEqualNP.Outside.L_meta_171534_aux.K76

open PEqualNP.MetaComplexity

def leavesIn {N : ℕ} (B : Finset (Fin N)) : DMFormula N → ℕ
  | .lit i _ => if i ∈ B then 1 else 0
  | .and φ ψ => leavesIn B φ + leavesIn B ψ
  | .or φ ψ => leavesIn B φ + leavesIn B ψ

lemma sum_leavesIn_le {α : Type*} [DecidableEq α] {N : ℕ} (I : Finset α) (B : α → Finset (Fin N))
    (hdisj : ∀ b₁ ∈ I, ∀ b₂ ∈ I, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂))
    (φ : DMFormula N) :
    ∑ b ∈ I, leavesIn (B b) φ ≤ φ.leaves := by
  induction φ with
  | lit i c =>
    simp only [leavesIn, DMFormula.leaves]
    by_cases h : ∃ b ∈ I, i ∈ B b
    · rcases h with ⟨b₀, hb₀, hi₀⟩
      have hsub : ∑ b ∈ I, (if i ∈ B b then (1 : ℕ) else 0) =
          ∑ b ∈ I, (if b = b₀ then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        by_cases hbb : b = b₀
        · subst hbb
          simp [hi₀]
        · have hnot : i ∉ B b := fun hib =>
            Finset.disjoint_left.mp (hdisj b hb b₀ hb₀ hbb) hib hi₀
          simp [hbb, hnot]
      rw [hsub, Finset.sum_ite_eq' I b₀]
      simp [hb₀]
    · push Not at h
      have hzero : ∑ b ∈ I, (if i ∈ B b then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb => by simp [h b hb]
      omega
  | and φ ψ ih₁ ih₂ =>
    simp only [leavesIn, DMFormula.leaves, Finset.sum_add_distrib]
    exact Nat.add_le_add ih₁ ih₂
  | or φ ψ ih₁ ih₂ =>
    simp only [leavesIn, DMFormula.leaves, Finset.sum_add_distrib]
    exact Nat.add_le_add ih₁ ih₂

noncomputable section Nechiporuk

open Classical

def subfn {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N) (r : Fin N → Bool) :
    (B → Bool) → Bool :=
  fun y => φ.eval (fun e => if h : e ∈ B then y ⟨e, h⟩ else r e)

def nonConstSubfns {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N) :
    Finset ((B → Bool) → Bool) :=
  (Finset.univ.image (subfn B φ)).filter
    (fun f => f ≠ (fun _ => false) ∧ f ≠ (fun _ => true))

lemma subfn_and {N : ℕ} (B : Finset (Fin N)) (φ ψ : DMFormula N) (r : Fin N → Bool) :
    subfn B (.and φ ψ) r = fun y => subfn B φ r y && subfn B ψ r y := by
  funext y
  rfl

lemma subfn_or {N : ℕ} (B : Finset (Fin N)) (φ ψ : DMFormula N) (r : Fin N → Bool) :
    subfn B (.or φ ψ) r = fun y => subfn B φ r y || subfn B ψ r y := by
  funext y
  rfl

lemma subfn_const_of_leavesIn_zero {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N)
    (h0 : leavesIn B φ = 0) (r : Fin N → Bool) :
    subfn B φ r = (fun _ => false) ∨ subfn B φ r = (fun _ => true) := by
  induction φ with
  | lit i b =>
    have hi : i ∉ B := by
      intro him
      simp [leavesIn, him] at h0
    cases hval : (if b then r i else !r i) with
    | false =>
      left
      funext y
      simp only [subfn, DMFormula.eval, dif_neg hi, hval]
    | true =>
      right
      funext y
      simp only [subfn, DMFormula.eval, dif_neg hi, hval]
  | and φ ψ ih₁ ih₂ =>
    simp only [leavesIn, Nat.add_eq_zero_iff] at h0
    rcases ih₁ h0.1 with h₁ | h₁ <;> rcases ih₂ h0.2 with h₂ | h₂
    · left; rw [subfn_and, h₁, h₂]; funext y; rfl
    · left; rw [subfn_and, h₁, h₂]; funext y; rfl
    · left; rw [subfn_and, h₁, h₂]; funext y; rfl
    · right; rw [subfn_and, h₁, h₂]; funext y; rfl
  | or φ ψ ih₁ ih₂ =>
    simp only [leavesIn, Nat.add_eq_zero_iff] at h0
    rcases ih₁ h0.1 with h₁ | h₁ <;> rcases ih₂ h0.2 with h₂ | h₂
    · left; rw [subfn_or, h₁, h₂]; funext y; rfl
    · right; rw [subfn_or, h₁, h₂]; funext y; rfl
    · right; rw [subfn_or, h₁, h₂]; funext y; rfl
    · right; rw [subfn_or, h₁, h₂]; funext y; rfl

lemma card_nonConstSubfns_zero {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N)
    (h0 : leavesIn B φ = 0) :
    (nonConstSubfns B φ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
  rcases subfn_const_of_leavesIn_zero B φ h0 r with h | h
  · exact hne1 h
  · exact hne2 h

lemma card_nonConstSubfns_le {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N)
    (hpos : 1 ≤ leavesIn B φ) :
    (nonConstSubfns B φ).card + 1 ≤ 2 ^ (leavesIn B φ) := by
  induction φ with
  | lit i b =>
    have hi : i ∈ B := by
      by_contra hni
      simp [leavesIn, hni] at hpos
    have hL : leavesIn B (.lit i b) = 1 := by simp [leavesIn, hi]
    rw [hL]
    have hsub : nonConstSubfns B (.lit i b) ⊆ {fun y => if b then y ⟨i, hi⟩ else !y ⟨i, hi⟩} := by
      intro f hf
      simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      rcases hf with ⟨⟨r, rfl⟩, _, _⟩
      rw [Finset.mem_singleton]
      funext y
      simp only [subfn, DMFormula.eval, dif_pos hi]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  | and φ ψ ih₁ ih₂ =>
    simp only [leavesIn] at hpos ⊢
    by_cases h1 : leavesIn B φ = 0
    · have h2 : 1 ≤ leavesIn B ψ := by omega
      have hsub : nonConstSubfns B (.and φ ψ) ⊆ nonConstSubfns B ψ := by
        intro f hf
        simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hf ⊢
        rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
        rcases subfn_const_of_leavesIn_zero B φ h1 r with hc | hc
        · exfalso
          apply hne1
          rw [subfn_and, hc]
          funext y
          rfl
        · have heq : subfn B (.and φ ψ) r = subfn B ψ r := by
            rw [subfn_and, hc]
            funext y
            simp
          rw [heq] at hne1 hne2 ⊢
          exact ⟨⟨r, rfl⟩, hne1, hne2⟩
      have hle := Finset.card_le_card hsub
      have := ih₂ h2
      rw [h1, zero_add]
      omega
    · by_cases h2 : leavesIn B ψ = 0
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have hsub : nonConstSubfns B (.and φ ψ) ⊆ nonConstSubfns B φ := by
          intro f hf
          simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and] at hf ⊢
          rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
          rcases subfn_const_of_leavesIn_zero B ψ h2 r with hc | hc
          · exfalso
            apply hne1
            rw [subfn_and, hc]
            funext y
            simp
          · have heq : subfn B (.and φ ψ) r = subfn B φ r := by
              rw [subfn_and, hc]
              funext y
              simp
            rw [heq] at hne1 hne2 ⊢
            exact ⟨⟨r, rfl⟩, hne1, hne2⟩
        have hle := Finset.card_le_card hsub
        have := ih₁ h1p
        rw [h2, add_zero]
        omega
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have h2p : 1 ≤ leavesIn B ψ := by omega
        let A₁ : Finset ((B → Bool) → Bool) := insert (fun _ => true) (nonConstSubfns B φ)
        let A₂ : Finset ((B → Bool) → Bool) := insert (fun _ => true) (nonConstSubfns B ψ)
        have hsub : insert (fun _ => true) (nonConstSubfns B (.and φ ψ)) ⊆
            (A₁ ×ˢ A₂).image (fun p y => p.1 y && p.2 y) := by
          intro f hf
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · rw [Finset.mem_image]
            refine ⟨((fun _ => true), (fun _ => true)), ?_, by funext y; rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
              true_and] at hf
            rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
            have h1_nf : subfn B φ r ≠ (fun _ => false) := by
              intro h
              apply hne1
              rw [subfn_and, h]
              funext y
              rfl
            have h2_nf : subfn B ψ r ≠ (fun _ => false) := by
              intro h
              apply hne1
              rw [subfn_and, h]
              funext y
              simp
            have hm1 : subfn B φ r ∈ A₁ := by
              by_cases ht : subfn B φ r = (fun _ => true)
              · rw [ht]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, h1_nf, ht⟩)
            have hm2 : subfn B ψ r ∈ A₂ := by
              by_cases ht : subfn B ψ r = (fun _ => true)
              · rw [ht]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, h2_nf, ht⟩)
            rw [Finset.mem_image]
            exact ⟨(subfn B φ r, subfn B ψ r), Finset.mem_product.mpr ⟨hm1, hm2⟩,
              (subfn_and B φ ψ r).symm⟩
        have hnt : (fun _ : B → Bool => true) ∉ nonConstSubfns B (.and φ ψ) := by
          simp [nonConstSubfns]
        have hnt1 : (fun _ : B → Bool => true) ∉ nonConstSubfns B φ := by
          simp [nonConstSubfns]
        have hnt2 : (fun _ : B → Bool => true) ∉ nonConstSubfns B ψ := by
          simp [nonConstSubfns]
        have hcard : (nonConstSubfns B (.and φ ψ)).card + 1 ≤ A₁.card * A₂.card := by
          calc (nonConstSubfns B (.and φ ψ)).card + 1
              = (insert (fun _ => true) (nonConstSubfns B (.and φ ψ))).card := by
                rw [Finset.card_insert_of_notMem hnt]
            _ ≤ ((A₁ ×ˢ A₂).image (fun p y => p.1 y && p.2 y)).card := Finset.card_le_card hsub
            _ ≤ (A₁ ×ˢ A₂).card := Finset.card_image_le
            _ = A₁.card * A₂.card := Finset.card_product A₁ A₂
        have hA1 : A₁.card = (nonConstSubfns B φ).card + 1 := Finset.card_insert_of_notMem hnt1
        have hA2 : A₂.card = (nonConstSubfns B ψ).card + 1 := Finset.card_insert_of_notMem hnt2
        rw [hA1, hA2] at hcard
        rw [pow_add]
        exact le_trans hcard (Nat.mul_le_mul (ih₁ h1p) (ih₂ h2p))
  | or φ ψ ih₁ ih₂ =>
    simp only [leavesIn] at hpos ⊢
    by_cases h1 : leavesIn B φ = 0
    · have h2 : 1 ≤ leavesIn B ψ := by omega
      have hsub : nonConstSubfns B (.or φ ψ) ⊆ nonConstSubfns B ψ := by
        intro f hf
        simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hf ⊢
        rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
        rcases subfn_const_of_leavesIn_zero B φ h1 r with hc | hc
        · have heq : subfn B (.or φ ψ) r = subfn B ψ r := by
            rw [subfn_or, hc]
            funext y
            simp
          rw [heq] at hne1 hne2 ⊢
          exact ⟨⟨r, rfl⟩, hne1, hne2⟩
        · exfalso
          apply hne2
          rw [subfn_or, hc]
          funext y
          rfl
      have hle := Finset.card_le_card hsub
      have := ih₂ h2
      rw [h1, zero_add]
      omega
    · by_cases h2 : leavesIn B ψ = 0
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have hsub : nonConstSubfns B (.or φ ψ) ⊆ nonConstSubfns B φ := by
          intro f hf
          simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and] at hf ⊢
          rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
          rcases subfn_const_of_leavesIn_zero B ψ h2 r with hc | hc
          · have heq : subfn B (.or φ ψ) r = subfn B φ r := by
              rw [subfn_or, hc]
              funext y
              simp
            rw [heq] at hne1 hne2 ⊢
            exact ⟨⟨r, rfl⟩, hne1, hne2⟩
          · exfalso
            apply hne2
            rw [subfn_or, hc]
            funext y
            simp
        have hle := Finset.card_le_card hsub
        have := ih₁ h1p
        rw [h2, add_zero]
        omega
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have h2p : 1 ≤ leavesIn B ψ := by omega
        let A₁ : Finset ((B → Bool) → Bool) := insert (fun _ => false) (nonConstSubfns B φ)
        let A₂ : Finset ((B → Bool) → Bool) := insert (fun _ => false) (nonConstSubfns B ψ)
        have hsub : insert (fun _ => false) (nonConstSubfns B (.or φ ψ)) ⊆
            (A₁ ×ˢ A₂).image (fun p y => p.1 y || p.2 y) := by
          intro f hf
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · rw [Finset.mem_image]
            refine ⟨((fun _ => false), (fun _ => false)), ?_, by funext y; rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
              true_and] at hf
            rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
            have h1_nt : subfn B φ r ≠ (fun _ => true) := by
              intro h
              apply hne2
              rw [subfn_or, h]
              funext y
              rfl
            have h2_nt : subfn B ψ r ≠ (fun _ => true) := by
              intro h
              apply hne2
              rw [subfn_or, h]
              funext y
              simp
            have hm1 : subfn B φ r ∈ A₁ := by
              by_cases hf0 : subfn B φ r = (fun _ => false)
              · rw [hf0]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, hf0, h1_nt⟩)
            have hm2 : subfn B ψ r ∈ A₂ := by
              by_cases hf0 : subfn B ψ r = (fun _ => false)
              · rw [hf0]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, hf0, h2_nt⟩)
            rw [Finset.mem_image]
            exact ⟨(subfn B φ r, subfn B ψ r), Finset.mem_product.mpr ⟨hm1, hm2⟩,
              (subfn_or B φ ψ r).symm⟩
        have hnf : (fun _ : B → Bool => false) ∉ nonConstSubfns B (.or φ ψ) := by
          simp [nonConstSubfns]
        have hnf1 : (fun _ : B → Bool => false) ∉ nonConstSubfns B φ := by
          simp [nonConstSubfns]
        have hnf2 : (fun _ : B → Bool => false) ∉ nonConstSubfns B ψ := by
          simp [nonConstSubfns]
        have hcard : (nonConstSubfns B (.or φ ψ)).card + 1 ≤ A₁.card * A₂.card := by
          calc (nonConstSubfns B (.or φ ψ)).card + 1
              = (insert (fun _ => false) (nonConstSubfns B (.or φ ψ))).card := by
                rw [Finset.card_insert_of_notMem hnf]
            _ ≤ ((A₁ ×ˢ A₂).image (fun p y => p.1 y || p.2 y)).card := Finset.card_le_card hsub
            _ ≤ (A₁ ×ˢ A₂).card := Finset.card_image_le
            _ = A₁.card * A₂.card := Finset.card_product A₁ A₂
        have hA1 : A₁.card = (nonConstSubfns B φ).card + 1 := Finset.card_insert_of_notMem hnf1
        have hA2 : A₂.card = (nonConstSubfns B ψ).card + 1 := Finset.card_insert_of_notMem hnf2
        rw [hA1, hA2] at hcard
        rw [pow_add]
        exact le_trans hcard (Nat.mul_le_mul (ih₁ h1p) (ih₂ h2p))

lemma nechiporuk_block_le {N : ℕ} {γ : Type*} (B : Finset (Fin N)) (φ : DMFormula N)
    (M : ℕ) (hM : 1 ≤ M) (Fam : Finset γ) (ρ : γ → (Fin N → Bool))
    (hcard : 2 ^ M ≤ Fam.card + 1)
    (hnc : ∀ c ∈ Fam, subfn B φ (ρ c) ≠ (fun _ => false) ∧ subfn B φ (ρ c) ≠ (fun _ => true))
    (hinj : ∀ c₁ ∈ Fam, ∀ c₂ ∈ Fam, subfn B φ (ρ c₁) = subfn B φ (ρ c₂) → c₁ = c₂) :
    M ≤ leavesIn B φ := by
  have himg : Fam.image (fun c => subfn B φ (ρ c)) ⊆ nonConstSubfns B φ := by
    intro f hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨c, hc, rfl⟩
    simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨ρ c, rfl⟩, (hnc c hc).1, (hnc c hc).2⟩
  have hle_nc : Fam.card ≤ (nonConstSubfns B φ).card := by
    calc Fam.card
        = (Fam.image (fun c => subfn B φ (ρ c))).card :=
          (Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ heq => hinj c₁ hc₁ c₂ hc₂ heq).symm
      _ ≤ (nonConstSubfns B φ).card := Finset.card_le_card himg
  have hpow2 : 2 ≤ 2 ^ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM
  have hpos_L : 1 ≤ leavesIn B φ := by
    by_contra h0
    have hz : leavesIn B φ = 0 := by omega
    have hcz := card_nonConstSubfns_zero B φ hz
    omega
  have hpow : 2 ^ M ≤ 2 ^ (leavesIn B φ) := by
    calc 2 ^ M ≤ Fam.card + 1 := hcard
      _ ≤ (nonConstSubfns B φ).card + 1 := Nat.add_le_add_right hle_nc 1
      _ ≤ 2 ^ (leavesIn B φ) := card_nonConstSubfns_le B φ hpos_L
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

end Nechiporuk

def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

lemma two_dvd_mul_pred (j : ℕ) : 2 ∣ j * (j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ k =>
      have heq : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [Nat.add_sub_cancel, heq]
      exact dvd_add ih (dvd_mul_right 2 (k + 1))

lemma edgeIdx_succ_bound (j : ℕ) : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
  have hd : 2 ∣ j * (j - 1) := two_dvd_mul_pred j
  rcases hd with ⟨t, ht⟩
  have h1 : j * (j - 1) / 2 = t := by
    rw [ht]
    exact Nat.mul_div_right t (by omega)
  have h2 : (j + 1) * j = 2 * (t + j) := by
    cases j with
    | zero =>
      simp at ht
      omega
    | succ m =>
      have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [this]
      simp only [Nat.add_sub_cancel] at ht
      omega
  rw [h1, h2]
  exact (Nat.mul_div_right (t + j) (by omega)).symm

lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hj : j < n) :
    edgeIdx i j < n * (n - 1) / 2 := by
  have h1 : edgeIdx i j < (j + 1) * j / 2 := by
    rw [edgeIdx, ← edgeIdx_succ_bound j]
    omega
  have h2 : (j + 1) * j ≤ n * (n - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact lt_of_lt_of_le h1 (Nat.div_le_div_right h2)

lemma edgeIdx_lt_of_lt {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (hj : j₁ < j₂) :
    edgeIdx i₁ j₁ < edgeIdx i₂ j₂ := by
  have ha : edgeIdx i₁ j₁ < (j₁ + 1) * j₁ / 2 := by
    rw [edgeIdx, ← edgeIdx_succ_bound j₁]
    omega
  have hb : (j₁ + 1) * j₁ / 2 ≤ j₂ * (j₂ - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have hc : j₂ * (j₂ - 1) / 2 ≤ edgeIdx i₂ j₂ := Nat.le_add_right _ _
  exact lt_of_lt_of_le ha (le_trans hb hc)

lemma edgeIdx_inj {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    exact ne_of_lt (edgeIdx_lt_of_lt h1 hlt) heq
  · simp only [edgeIdx, Nat.add_left_cancel_iff] at heq
    exact ⟨heq, rfl⟩
  · exfalso
    exact ne_of_gt (edgeIdx_lt_of_lt h2 hgt) heq

lemma getD_ofFn_eq {N : ℕ} (x : Fin N → Bool) (idx : ℕ) (h : idx < N) :
    (List.ofFn x).getD idx false = x ⟨idx, h⟩ := by
  have hlen : idx < (List.ofFn x).length := by simp [h]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]

inductive VTag (g a a' u : ℕ) : Type
  | center : VTag g a a' u
  | leftPart : Fin a → Fin g → VTag g a a' u
  | rightPart : Fin a' → Fin g → VTag g a a' u
  | leftTrans : (Fin a → Fin g) → VTag g a a' u
  | rightTrans : (Fin a' → Fin g) → VTag g a a' u
  | univVert : Fin u → VTag g a a' u
  deriving DecidableEq

def vtagEquiv (g a a' u : ℕ) :
    VTag g a a' u ≃
      Unit ⊕ (Fin a × Fin g) ⊕ (Fin a' × Fin g) ⊕
      (Fin a → Fin g) ⊕ (Fin a' → Fin g) ⊕ Fin u where
  toFun
    | .center => Sum.inl ()
    | .leftPart r c => Sum.inr (Sum.inl (r, c))
    | .rightPart r c => Sum.inr (Sum.inr (Sum.inl (r, c)))
    | .leftTrans t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .rightTrans t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
    | .univVert v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr v))))
  invFun
    | Sum.inl () => .center
    | Sum.inr (Sum.inl (r, c)) => .leftPart r c
    | Sum.inr (Sum.inr (Sum.inl (r, c))) => .rightPart r c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .leftTrans t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => .rightTrans t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr v)))) => .univVert v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨r, c⟩ | ⟨r, c⟩ | t | t | v <;> rfl

instance instFintypeVTag (g a a' u : ℕ) : Fintype (VTag g a a' u) :=
  Fintype.ofEquiv _ (vtagEquiv g a a' u).symm

abbrev TransPair (g a a' : ℕ) := (Fin a → Fin g) × (Fin a' → Fin g)

abbrev StarLeaf (g a a' : ℕ) := (Fin a × Fin g) ⊕ (Fin a' × Fin g)

def starAdj {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) : VTag g a a' u → VTag g a a' u → Bool
  | .center, .center => false
  | .center, .leftPart r c => y (Sum.inl (r, c))
  | .center, .rightPart r c => y (Sum.inr (r, c))
  | .center, .leftTrans _ => true
  | .center, .rightTrans _ => true
  | .center, .univVert _ => true
  | .leftPart r c, .center => y (Sum.inl (r, c))
  | .leftPart r₁ _, .leftPart r₂ _ => decide (r₁ ≠ r₂)
  | .leftPart _ _, .rightPart _ _ => true
  | .leftPart r c, .leftTrans t => decide (t r = c)
  | .leftPart _ _, .rightTrans _ => true
  | .leftPart _ _, .univVert _ => true
  | .rightPart r c, .center => y (Sum.inr (r, c))
  | .rightPart _ _, .leftPart _ _ => true
  | .rightPart r₁ _, .rightPart r₂ _ => decide (r₁ ≠ r₂)
  | .rightPart _ _, .leftTrans _ => true
  | .rightPart r c, .rightTrans t => decide (t r = c)
  | .rightPart _ _, .univVert _ => true
  | .leftTrans _, .center => true
  | .leftTrans t, .leftPart r c => decide (t r = c)
  | .leftTrans _, .rightPart _ _ => true
  | .leftTrans _, .leftTrans _ => false
  | .leftTrans t₁, .rightTrans t₂ => decide ((t₁, t₂) ∈ F)
  | .leftTrans _, .univVert _ => true
  | .rightTrans _, .center => true
  | .rightTrans _, .leftPart _ _ => true
  | .rightTrans t, .rightPart r c => decide (t r = c)
  | .rightTrans t₂, .leftTrans t₁ => decide ((t₁, t₂) ∈ F)
  | .rightTrans _, .rightTrans _ => false
  | .rightTrans _, .univVert _ => true
  | .univVert _, .center => true
  | .univVert _, .leftPart _ _ => true
  | .univVert _, .rightPart _ _ => true
  | .univVert _, .leftTrans _ => true
  | .univVert _, .rightTrans _ => true
  | .univVert v₁, .univVert v₂ => decide (v₁ ≠ v₂)

lemma starAdj_symm {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) (v₁ v₂ : VTag g a a' u) :
    starAdj F y v₁ v₂ = starAdj F y v₂ v₁ := by
  cases v₁ <;> cases v₂ <;> simp [starAdj, ne_comm]

def coreColor {g a a' u : ℕ} : VTag g a a' u → Option (Fin (a + a' + 3))
  | .center => some ⟨0, by omega⟩
  | .leftPart r _ => some ⟨1 + r.1, by omega⟩
  | .rightPart r _ => some ⟨1 + a + r.1, by omega⟩
  | .leftTrans _ => some ⟨1 + a + a', by omega⟩
  | .rightTrans _ => some ⟨2 + a + a', by omega⟩
  | .univVert _ => none

lemma starAdj_ne_color {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) (v₁ v₂ : VTag g a a' u) (c : Fin (a + a' + 3))
    (h1 : coreColor v₁ = some c) (h2 : coreColor v₂ = some c) :
    starAdj F y v₁ v₂ = false := by
  cases v₁ with
  | center =>
    cases v₂ <;> simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
      first | contradiction | omega | (simp [starAdj]; done)
  | leftPart r₁ c₁ =>
    cases v₂ with
    | leftPart r₂ c₂ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff] at h1 h2
      have hr : r₁ = r₂ := Fin.ext (by omega)
      simp [starAdj, hr]
    | _ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
        first | contradiction | omega
  | rightPart r₁ c₁ =>
    cases v₂ with
    | rightPart r₂ c₂ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff] at h1 h2
      have hr : r₁ = r₂ := Fin.ext (by omega)
      simp [starAdj, hr]
    | _ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
        first | contradiction | omega
  | leftTrans t₁ =>
    cases v₂ <;> simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
      first | contradiction | omega | (simp [starAdj]; done)
  | rightTrans t₁ =>
    cases v₂ <;> simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
      first | contradiction | omega | (simp [starAdj]; done)
  | univVert w₁ =>
    simp [coreColor] at h1

lemma tag_clique_iff {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) :
    (∃ S : Finset (VTag g a a' u), S.card = a + a' + 3 + u ∧
      ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → starAdj F y v₁ v₂ = true) ↔
    ∃ p ∈ F, (∀ r : Fin a, y (Sum.inl (r, p.1 r)) = true) ∧
      (∀ r : Fin a', y (Sum.inr (r, p.2 r)) = true) := by
  constructor
  · rintro ⟨S, hcard, hclq⟩
    let S_core := S.filter (fun v => (coreColor v).isSome = true)
    let S_univ := S.filter (fun v => ¬ ((coreColor v).isSome = true))
    have hdisj_cu : Disjoint S_core S_univ := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [S_core, S_univ, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion_cu : S_core ∪ S_univ = S := by
      ext v
      simp only [S_core, S_univ, Finset.mem_union, Finset.mem_filter]
      tauto
    have hpart : S_core.card + S_univ.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj_cu, hunion_cu]
    have huniv_sub : S_univ ⊆ Finset.univ.image (VTag.univVert : Fin u → VTag g a a' u) := by
      intro v hv
      simp only [S_univ, Finset.mem_filter] at hv
      cases v with
      | univVert w => exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      | _ => simp [coreColor] at hv
    have huniv_le : S_univ.card ≤ u := by
      calc S_univ.card ≤ (Finset.univ.image (VTag.univVert : Fin u → VTag g a a' u)).card :=
            Finset.card_le_card huniv_sub
        _ ≤ (Finset.univ : Finset (Fin u)).card := Finset.card_image_le
        _ = u := Finset.card_fin u
    have hcore_ge : a + a' + 3 ≤ S_core.card := by omega
    let colOf : VTag g a a' u → Fin (a + a' + 3) :=
      fun v => (coreColor v).getD ⟨0, by omega⟩
    have hcol_some : ∀ v ∈ S_core, coreColor v = some (colOf v) := by
      intro v hv
      simp only [S_core, Finset.mem_filter] at hv
      cases h : coreColor v with
      | none => simp [h] at hv
      | some c => simp [colOf, h]
    have hcol_inj : Set.InjOn colOf (S_core : Set (VTag g a a' u)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      by_contra hne
      have hadj := hclq v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1 hne
      have hfalse := starAdj_ne_color F y v₁ v₂ (colOf v₁)
        (hcol_some v₁ hv₁) (heq ▸ hcol_some v₂ hv₂)
      rw [hfalse] at hadj
      contradiction
    have himg_card : (S_core.image colOf).card = S_core.card :=
      Finset.card_image_of_injOn hcol_inj
    have himg_univ : S_core.image colOf = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : (S_core.image colOf).card ≤ Fintype.card (Fin (a + a' + 3)) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at hle
      rw [Fintype.card_fin]
      omega
    have hex_color : ∀ c : Fin (a + a' + 3), ∃ v ∈ S_core, coreColor v = some c := by
      intro c
      have hc : c ∈ S_core.image colOf := by rw [himg_univ]; exact Finset.mem_univ c
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      exact ⟨v, hv, hcol_some v hv⟩
    have hcenter : VTag.center ∈ S := by
      rcases hex_color ⟨0, by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | center => exact hvs
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    have hleftTrans : ∃ T₁ : Fin a → Fin g, VTag.leftTrans T₁ ∈ S := by
      rcases hex_color ⟨1 + a + a', by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | leftTrans T₁ => exact ⟨T₁, hvs⟩
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    have hrightTrans : ∃ T₂ : Fin a' → Fin g, VTag.rightTrans T₂ ∈ S := by
      rcases hex_color ⟨2 + a + a', by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | rightTrans T₂ => exact ⟨T₂, hvs⟩
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    rcases hleftTrans with ⟨T₁, hT₁⟩
    rcases hrightTrans with ⟨T₂, hT₂⟩
    have hF : (T₁, T₂) ∈ F := by
      have hadj := hclq (VTag.leftTrans T₁) hT₁ (VTag.rightTrans T₂) hT₂ (by simp)
      simpa [starAdj] using hadj
    refine ⟨(T₁, T₂), hF, ?_, ?_⟩
    · intro r
      rcases hex_color ⟨1 + r.1, by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | leftPart r' c =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff] at hcv
        have hr : r' = r := Fin.ext (by omega)
        subst hr
        have htc := hclq (VTag.leftPart r' c) hvs (VTag.leftTrans T₁) hT₁ (by simp)
        simp only [starAdj, decide_eq_true_eq] at htc
        dsimp only
        rw [htc]
        have hcc := hclq VTag.center hcenter (VTag.leftPart r' c) hvs (by simp)
        simpa [starAdj] using hcc
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    · intro r
      rcases hex_color ⟨1 + a + r.1, by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | rightPart r' c =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff] at hcv
        have hr : r' = r := Fin.ext (by omega)
        subst hr
        have htc := hclq (VTag.rightPart r' c) hvs (VTag.rightTrans T₂) hT₂ (by simp)
        simp only [starAdj, decide_eq_true_eq] at htc
        dsimp only
        rw [htc]
        have hcc := hclq VTag.center hcenter (VTag.rightPart r' c) hvs (by simp)
        simpa [starAdj] using hcc
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
  · rintro ⟨⟨T₁, T₂⟩, hF, hy₁, hy₂⟩
    let S1 : Finset (VTag g a a' u) := {VTag.center, VTag.leftTrans T₁, VTag.rightTrans T₂}
    let S2 : Finset (VTag g a a' u) := Finset.univ.image (fun r : Fin a => VTag.leftPart r (T₁ r))
    let S3 : Finset (VTag g a a' u) := Finset.univ.image (fun r : Fin a' => VTag.rightPart r (T₂ r))
    let S4 : Finset (VTag g a a' u) := Finset.univ.image (fun v : Fin u => VTag.univVert v)
    let S : Finset (VTag g a a' u) := S1 ∪ S2 ∪ S3 ∪ S4
    have hS1 : S1.card = 3 := by
      simp [S1]
    have hS2 : S2.card = a := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h), Finset.card_fin]
    have hS3 : S3.card = a' := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h), Finset.card_fin]
    have hS4 : S4.card = u := by
      rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => by injection h), Finset.card_fin]
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [S1, S2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv2 with ⟨r, rfl⟩
      rcases hv1 with h | h | h <;> cases h
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro v hv12 hv3
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hv12 hv3
      rcases hv3 with ⟨r, rfl⟩
      rcases hv12 with (h | h | h) | ⟨r', h⟩ <;> cases h
    have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
      rw [Finset.disjoint_left]
      intro v hv123 hv4
      simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hv123 hv4
      rcases hv4 with ⟨w, rfl⟩
      rcases hv123 with ((h | h | h) | ⟨r, h⟩) | ⟨r, h⟩ <;> cases h
    have hcard : S.card = a + a' + 3 + u := by
      simp only [S]
      rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hS1, hS2, hS3, hS4]
      omega
    refine ⟨S, hcard, ?_⟩
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [S, S1, S2, S3, S4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hv₁ hv₂
    rcases hv₁ with (((rfl | rfl | rfl) | ⟨r₁, rfl⟩) | ⟨r₁, rfl⟩) | ⟨w₁, rfl⟩ <;>
    rcases hv₂ with (((rfl | rfl | rfl) | ⟨r₂, rfl⟩) | ⟨r₂, rfl⟩) | ⟨w₂, rfl⟩ <;>
    simp only [starAdj, decide_eq_true_eq] <;>
    first | rfl | exact hF | exact hy₁ _ | exact hy₂ _ | exact absurd rfl hne | (intro h; subst h; exact hne rfl)

noncomputable section BlockEmbedding

open Classical

def blockStarIdx {n g a a' : ℕ} (i q : ℕ) (t : Fin (g * (a + a')))
    (hq : q < (n - 1 - i) / (g * (a + a'))) : Fin n :=
  ⟨i + 1 + q * (g * (a + a')) + t.1, by
    have hmul : (q + 1) * (g * (a + a')) ≤ n - 1 - i := by
      calc (q + 1) * (g * (a + a'))
          ≤ ((n - 1 - i) / (g * (a + a'))) * (g * (a + a')) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
        _ ≤ n - 1 - i := Nat.div_mul_le_self _ _
    have hlt : i + 1 + q * (g * (a + a')) + t.1 < i + 1 + (q + 1) * (g * (a + a')) := by
      have : (q + 1) * (g * (a + a')) = q * (g * (a + a')) + g * (a + a') := by ring
      omega
    have hpos : 0 < n - 1 - i := by
      have : 0 < (n - 1 - i) / (g * (a + a')) := Nat.zero_lt_of_lt hq
      exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at this)
    omega⟩

def starLeafIdx {g a a' : ℕ} : StarLeaf g a a' → Fin (g * (a + a'))
  | Sum.inl (r, c) => ⟨r.1 * g + c.1, by
      have h1 : (r.1 + 1) * g ≤ a * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r.2)
      have h2 : a * g ≤ (a + a') * g := Nat.mul_le_mul_right g (Nat.le_add_right a a')
      have h3 : r.1 * g + c.1 < (r.1 + 1) * g := by
        have : (r.1 + 1) * g = r.1 * g + g := by ring
        omega
      have h4 : (a + a') * g = g * (a + a') := Nat.mul_comm _ _
      omega⟩
  | Sum.inr (r, c) => ⟨a * g + r.1 * g + c.1, by
      have h1 : (r.1 + 1) * g ≤ a' * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r.2)
      have h2 : r.1 * g + c.1 < (r.1 + 1) * g := by
        have : (r.1 + 1) * g = r.1 * g + g := by ring
        omega
      have h3 : g * (a + a') = a * g + a' * g := by ring
      omega⟩

lemma starLeafIdx_inj {g a a' : ℕ} : Function.Injective (@starLeafIdx g a a') := by
  intro x₁ x₂ heq
  rcases x₁ with ⟨r₁, c₁⟩ | ⟨r₁, c₁⟩ <;> rcases x₂ with ⟨r₂, c₂⟩ | ⟨r₂, c₂⟩ <;>
  simp only [starLeafIdx, Fin.ext_iff] at heq
  · have hr : r₁.1 = r₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (r₁.1 + 1) * g ≤ r₂.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₁.1 + 1) * g = r₁.1 * g + g := by ring
        omega
      · have : (r₂.1 + 1) * g ≤ r₁.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₂.1 + 1) * g = r₂.1 * g + g := by ring
        omega
    have hc : c₁.1 = c₂.1 := by rw [hr] at heq; omega
    rw [Fin.ext hr, Fin.ext hc]
  · exfalso
    have h1 : (r₁.1 + 1) * g ≤ a * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r₁.2)
    have h2 : (r₁.1 + 1) * g = r₁.1 * g + g := by ring
    omega
  · exfalso
    have h1 : (r₂.1 + 1) * g ≤ a * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r₂.2)
    have h2 : (r₂.1 + 1) * g = r₂.1 * g + g := by ring
    omega
  · have hr : r₁.1 = r₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (r₁.1 + 1) * g ≤ r₂.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₁.1 + 1) * g = r₁.1 * g + g := by ring
        omega
      · have : (r₂.1 + 1) * g ≤ r₁.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₂.1 + 1) * g = r₂.1 * g + g := by ring
        omega
    have hc : c₁.1 = c₂.1 := by rw [hr] at heq; omega
    rw [Fin.ext hr, Fin.ext hc]

def blockEdgeFin {n g a a' : ℕ} (i q : ℕ) (hq : q < (n - 1 - i) / (g * (a + a')))
    (t : Fin (g * (a + a'))) : Fin (n * (n - 1) / 2) :=
  ⟨edgeIdx i (blockStarIdx i q t hq).1, edgeIdx_lt (by simp [blockStarIdx]; omega) (blockStarIdx i q t hq).2⟩

def blockEdges {n g a a' : ℕ} (i q : ℕ) (hq : q < (n - 1 - i) / (g * (a + a'))) :
    Finset (Fin (n * (n - 1) / 2)) :=
  Finset.univ.image (blockEdgeFin i q hq)

lemma blockEdges_disjoint {n g a a' : ℕ}
    (i₁ q₁ : ℕ) (hq₁ : q₁ < (n - 1 - i₁) / (g * (a + a')))
    (i₂ q₂ : ℕ) (hq₂ : q₂ < (n - 1 - i₂) / (g * (a + a')))
    (hne : (i₁, q₁) ≠ (i₂, q₂)) :
    Disjoint (blockEdges i₁ q₁ hq₁) (blockEdges i₂ q₂ hq₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [blockEdges, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨t₁, rfl⟩
  rcases he₂ with ⟨t₂, ht₂⟩
  have hval : edgeIdx i₂ (blockStarIdx i₂ q₂ t₂ hq₂).1 =
      edgeIdx i₁ (blockStarIdx i₁ q₁ t₁ hq₁).1 := congrArg Fin.val ht₂
  have hinj := edgeIdx_inj (by simp [blockStarIdx]; omega) (by simp [blockStarIdx]; omega) hval
  have hi : i₂ = i₁ := hinj.1
  have hv : blockStarIdx i₂ q₂ t₂ hq₂ = ⟨(blockStarIdx i₁ q₁ t₁ hq₁).1,
      (blockStarIdx i₁ q₁ t₁ hq₁).2⟩ := Fin.ext hinj.2
  have hv' : i₂ + 1 + q₂ * (g * (a + a')) + t₂.1 =
      i₁ + 1 + q₁ * (g * (a + a')) + t₁.1 := hinj.2
  rw [hi] at hv'
  have hqt : q₂ * (g * (a + a')) + t₂.1 = q₁ * (g * (a + a')) + t₁.1 := by omega
  have hqeq : q₂ = q₁ := by
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : (q₂ + 1) * (g * (a + a')) ≤ q₁ * (g * (a + a')) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
      have : (q₂ + 1) * (g * (a + a')) = q₂ * (g * (a + a')) + g * (a + a') := by ring
      omega
    · have : (q₁ + 1) * (g * (a + a')) ≤ q₂ * (g * (a + a')) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
      have : (q₁ + 1) * (g * (a + a')) = q₁ * (g * (a + a')) + g * (a + a') := by ring
      omega
  exact hne (Prod.ext hi.symm hqeq.symm)

lemma exists_block_embedding {n k g a a' : ℕ}
    (hg : 2 ≤ g) (ha : 1 ≤ a + a') (hk : a + a' + 3 ≤ k)
    (hroom : g ^ a + g ^ a' + (g - 1) * (a + a') + k ≤ n + 2)
    (i q : ℕ) (hi : i < n) (hq : q < (n - 1 - i) / (g * (a + a'))) :
    ∃ emb : VTag g a a' (k - (a + a' + 3)) ↪ Fin n,
      emb VTag.center = ⟨i, hi⟩ ∧
      (∀ r c, emb (VTag.leftPart r c) = blockStarIdx i q (starLeafIdx (Sum.inl (r, c))) hq) ∧
      (∀ r c, emb (VTag.rightPart r c) = blockStarIdx i q (starLeafIdx (Sum.inr (r, c))) hq) := by
  let u := k - (a + a' + 3)
  let leavesSet : Finset (Fin n) := Finset.univ.image (fun t => blockStarIdx i q t hq)
  let usedSet : Finset (Fin n) := insert ⟨i, hi⟩ leavesSet
  let restSet : Finset (Fin n) := Finset.univ \ usedSet
  have hleaves_card : leavesSet.card = g * (a + a') := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
      simp only [blockStarIdx, Fin.ext_iff] at h
      exact Fin.ext (by omega)), Finset.card_fin]
  have hnot_in : (⟨i, hi⟩ : Fin n) ∉ leavesSet := by
    simp only [leavesSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t h
    simp only [blockStarIdx, Fin.ext_iff] at h
    omega
  have hused_card : usedSet.card = 1 + g * (a + a') := by
    rw [Finset.card_insert_of_notMem hnot_in, hleaves_card]
    omega
  have hrest_card : restSet.card = n - (1 + g * (a + a')) := by
    have h1 : restSet.card + usedSet.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Fintype.card_fin, hused_card] at h1
    omega
  have hga_pos : 1 ≤ g ^ a := Nat.one_le_pow _ _ (by omega)
  have hga'_pos : 1 ≤ g ^ a' := Nat.one_le_pow _ _ (by omega)
  have hneed_le : g ^ a + g ^ a' + u ≤ restSet.card := by
    rw [hrest_card]
    have hmul : (g - 1) * (a + a') + (a + a') = g * (a + a') := by
      have : (g - 1 + 1) * (a + a') = g * (a + a') := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    omega
  let Extra := (Fin a → Fin g) ⊕ (Fin a' → Fin g) ⊕ Fin u
  have hExtra_card : Fintype.card Extra = g ^ a + g ^ a' + u := by
    simp [Extra, Fintype.card_sum, Fintype.card_pi, Fintype.card_fin, add_assoc]
  let eExtra : Extra ≃ Fin (g ^ a + g ^ a' + u) := Fintype.equivFinOfCardEq hExtra_card
  let eRest : restSet ≃ Fin restSet.card := Fintype.equivFinOfCardEq (Fintype.card_coe restSet)
  let placeExtra : Extra → Fin n := fun z =>
    (eRest.symm ⟨(eExtra z).1, lt_of_lt_of_le (eExtra z).2 hneed_le⟩).1
  have hplace_mem : ∀ z, placeExtra z ∈ restSet := fun z => (eRest.symm _).2
  have hplace_inj : Function.Injective placeExtra := by
    intro z₁ z₂ h
    have hs : eRest.symm ⟨(eExtra z₁).1, lt_of_lt_of_le (eExtra z₁).2 hneed_le⟩ =
        eRest.symm ⟨(eExtra z₂).1, lt_of_lt_of_le (eExtra z₂).2 hneed_le⟩ := Subtype.ext h
    have hf := eRest.symm.injective hs
    exact eExtra.injective (Fin.ext (by simpa [Fin.ext_iff] using hf))
  let f : VTag g a a' u → Fin n
    | .center => ⟨i, hi⟩
    | .leftPart r c => blockStarIdx i q (starLeafIdx (Sum.inl (r, c))) hq
    | .rightPart r c => blockStarIdx i q (starLeafIdx (Sum.inr (r, c))) hq
    | .leftTrans t => placeExtra (Sum.inl t)
    | .rightTrans t => placeExtra (Sum.inr (Sum.inl t))
    | .univVert v => placeExtra (Sum.inr (Sum.inr v))
  have hf_used_leaf : ∀ sl : StarLeaf g a a',
      blockStarIdx i q (starLeafIdx sl) hq ∈ usedSet := fun sl =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨starLeafIdx sl, Finset.mem_univ _, rfl⟩)
  have hf_used_center : (⟨i, hi⟩ : Fin n) ∈ usedSet := Finset.mem_insert_self _ _
  have hdisj_ur : ∀ v₁ v₂, v₁ ∈ usedSet → v₂ ∈ restSet → v₁ ≠ v₂ := by
    intro v₁ v₂ h1 h2 heq
    subst heq
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hstar_inj : ∀ sl₁ sl₂ : StarLeaf g a a',
      blockStarIdx i q (starLeafIdx sl₁) hq = blockStarIdx i q (starLeafIdx sl₂) hq →
      sl₁ = sl₂ := by
    intro sl₁ sl₂ h
    simp only [blockStarIdx, Fin.ext_iff] at h
    exact starLeafIdx_inj (Fin.ext (by omega))
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    cases x₁ with
    | center =>
      cases x₂ with
      | center => rfl
      | leftPart r c =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | rightPart r c =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | leftTrans t =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h
      | rightTrans t =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h
      | univVert v =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h
    | leftPart r₁ c₁ =>
      cases x₂ with
      | center =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [← h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | leftPart r₂ c₂ =>
        have := hstar_inj (Sum.inl (r₁, c₁)) (Sum.inl (r₂, c₂)) h
        cases this; rfl
      | rightPart r₂ c₂ =>
        have := hstar_inj (Sum.inl (r₁, c₁)) (Sum.inr (r₂, c₂)) h
        cases this
      | leftTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r₁, c₁))) (hplace_mem _) h
      | rightTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r₁, c₁))) (hplace_mem _) h
      | univVert v =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r₁, c₁))) (hplace_mem _) h
    | rightPart r₁ c₁ =>
      cases x₂ with
      | center =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [← h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | leftPart r₂ c₂ =>
        have := hstar_inj (Sum.inr (r₁, c₁)) (Sum.inl (r₂, c₂)) h
        cases this
      | rightPart r₂ c₂ =>
        have := hstar_inj (Sum.inr (r₁, c₁)) (Sum.inr (r₂, c₂)) h
        cases this; rfl
      | leftTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r₁, c₁))) (hplace_mem _) h
      | rightTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r₁, c₁))) (hplace_mem _) h
      | univVert v =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r₁, c₁))) (hplace_mem _) h
    | leftTrans t₁ =>
      cases x₂ with
      | center =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h.symm
      | leftPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r, c))) (hplace_mem _) h.symm
      | rightPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r, c))) (hplace_mem _) h.symm
      | leftTrans t₂ =>
        have := hplace_inj h
        cases this; rfl
      | rightTrans t₂ =>
        have := hplace_inj h
        cases this
      | univVert v =>
        have := hplace_inj h
        cases this
    | rightTrans t₁ =>
      cases x₂ with
      | center =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h.symm
      | leftPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r, c))) (hplace_mem _) h.symm
      | rightPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r, c))) (hplace_mem _) h.symm
      | leftTrans t₂ =>
        have := hplace_inj h
        cases this
      | rightTrans t₂ =>
        have := hplace_inj h
        cases this; rfl
      | univVert v =>
        have := hplace_inj h
        cases this
    | univVert v₁ =>
      cases x₂ with
      | center =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h.symm
      | leftPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r, c))) (hplace_mem _) h.symm
      | rightPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r, c))) (hplace_mem _) h.symm
      | leftTrans t₂ =>
        have := hplace_inj h
        cases this
      | rightTrans t₂ =>
        have := hplace_inj h
        cases this
      | univVert v₂ =>
        have := hplace_inj h
        cases this; rfl
  exact ⟨⟨f, hf_inj⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def edgeVecOf {n g a a' u : ℕ} (emb : VTag g a a' u ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool) :
    Fin (n * (n - 1) / 2) → Bool :=
  fun e =>
    if h : ∃ v₁ v₂ : VTag g a a' u, (emb v₁).1 < (emb v₂).1 ∧
        edgeIdx (emb v₁).1 (emb v₂).1 = e.1
    then starAdj F y h.choose h.choose_spec.choose
    else false

lemma edgeVecOf_pair {n g a a' u : ℕ} (emb : VTag g a a' u ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool)
    (v₁ v₂ : VTag g a a' u) (hlt : (emb v₁).1 < (emb v₂).1) :
    edgeVecOf emb F y ⟨edgeIdx (emb v₁).1 (emb v₂).1, edgeIdx_lt hlt (emb v₂).2⟩ =
      starAdj F y v₁ v₂ := by
  have hex : ∃ w₁ w₂ : VTag g a a' u, (emb w₁).1 < (emb w₂).1 ∧
      edgeIdx (emb w₁).1 (emb w₂).1 = edgeIdx (emb v₁).1 (emb v₂).1 :=
    ⟨v₁, v₂, hlt, rfl⟩
  simp only [edgeVecOf, dif_pos hex]
  have hw := hex.choose_spec.choose_spec
  have hinj := edgeIdx_inj hw.1 hlt hw.2
  have h1 : hex.choose = v₁ := emb.injective (Fin.ext hinj.1)
  have h2 : hex.choose_spec.choose = v₂ := emb.injective (Fin.ext hinj.2)
  exact congrArg₂ (starAdj F y) h1 h2

lemma edgeVecOf_false_outside {n g a a' u : ℕ} (emb : VTag g a a' u ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool)
    (p q : Fin n) (hlt : p.1 < q.1)
    (hmiss : (∀ v, emb v ≠ p) ∨ (∀ v, emb v ≠ q)) :
    edgeVecOf emb F y ⟨edgeIdx p.1 q.1, edgeIdx_lt hlt q.2⟩ = false := by
  have hnex : ¬ ∃ w₁ w₂ : VTag g a a' u, (emb w₁).1 < (emb w₂).1 ∧
      edgeIdx (emb w₁).1 (emb w₂).1 = edgeIdx p.1 q.1 := by
    rintro ⟨w₁, w₂, hwlt, hweq⟩
    have hinj := edgeIdx_inj hwlt hlt hweq
    rcases hmiss with hm | hm
    · exact hm w₁ (Fin.ext hinj.1)
    · exact hm w₂ (Fin.ext hinj.2)
  simp only [edgeVecOf, dif_neg hnex]

lemma clique_on_edgeVecOf_iff {n k g a a' : ℕ} (hk : a + a' + 3 ≤ k)
    (emb : VTag g a a' (k - (a + a' + 3)) ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool) :
    (∃ S : Finset (Fin n), S.card = k ∧
      ∀ p ∈ S, ∀ q ∈ S, (p : ℕ) < (q : ℕ) →
        (List.ofFn (edgeVecOf emb F y)).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false = true) ↔
    ∃ pr ∈ F, (∀ r : Fin a, y (Sum.inl (r, pr.1 r)) = true) ∧
      (∀ r : Fin a', y (Sum.inr (r, pr.2 r)) = true) := by
  have hk_eq : a + a' + 3 + (k - (a + a' + 3)) = k := by omega
  rw [← tag_clique_iff F y, hk_eq]
  constructor
  · rintro ⟨S, hcard, hclq⟩
    have hsub : ∀ p ∈ S, ∃ v, emb v = p := by
      intro p hp
      by_contra hno
      push Not at hno
      have hgt1 : 1 < S.card := by omega
      rcases Finset.exists_mem_ne hgt1 p with ⟨q, hq, hne⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have htrue := hclq q hq p hp hlt
        change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx q.1 p.1) false = true at htrue
        rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt p.2)] at htrue
        rw [edgeVecOf_false_outside emb F y q p hlt (Or.inr hno)] at htrue
        contradiction
      · have htrue := hclq p hp q hq hlt
        change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx p.1 q.1) false = true at htrue
        rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt q.2)] at htrue
        rw [edgeVecOf_false_outside emb F y p q hlt (Or.inl hno)] at htrue
        contradiction
    let T : Finset (VTag g a a' (k - (a + a' + 3))) := S.attach.image (fun p => (hsub p.1 p.2).choose)
    have hmap : T.image emb = S := by
      ext p
      simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨v, ⟨q, hq, rfl⟩, rfl⟩
        rw [(hsub q hq).choose_spec]
        exact hq
      · intro hp
        exact ⟨(hsub p hp).choose, ⟨p, hp, rfl⟩, (hsub p hp).choose_spec⟩
    have hTcard : T.card = k := by
      calc T.card = (T.image emb).card := (Finset.card_image_of_injective T emb.injective).symm
        _ = S.card := by rw [hmap]
        _ = k := hcard
    refine ⟨T, hTcard, ?_⟩
    intro v₁ hv₁ v₂ hv₂ hne
    have hp₁ : emb v₁ ∈ S := hmap ▸ Finset.mem_image_of_mem emb hv₁
    have hp₂ : emb v₂ ∈ S := hmap ▸ Finset.mem_image_of_mem emb hv₂
    have hne_val : (emb v₁).1 ≠ (emb v₂).1 := fun h => hne (emb.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · have htrue := hclq (emb v₁) hp₁ (emb v₂) hp₂ hlt
      change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx (emb v₁).1 (emb v₂).1) false = true at htrue
      rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt (emb v₂).2)] at htrue
      rwa [edgeVecOf_pair emb F y v₁ v₂ hlt] at htrue
    · have htrue := hclq (emb v₂) hp₂ (emb v₁) hp₁ hlt
      change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx (emb v₂).1 (emb v₁).1) false = true at htrue
      rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt (emb v₁).2)] at htrue
      rw [edgeVecOf_pair emb F y v₂ v₁ hlt, starAdj_symm] at htrue
      exact htrue
  · rintro ⟨T, hcard, hclq⟩
    refine ⟨T.image emb, by rw [Finset.card_image_of_injective T emb.injective, hcard], ?_⟩
    intro p hp q hq hlt
    rcases Finset.mem_image.mp hp with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨v₂, hv₂, rfl⟩
    have hne : v₁ ≠ v₂ := fun h => by subst h; omega
    change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx (emb v₁).1 (emb v₂).1) false = true
    rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt (emb v₂).2), edgeVecOf_pair emb F y v₁ v₂ hlt]
    exact hclq v₁ hv₁ v₂ hv₂ hne

lemma block_leavesIn_ge {n k g a a' : ℕ}
    (hg : 2 ≤ g) (ha : 1 ≤ a + a') (hk : a + a' + 3 ≤ k)
    (hroom : g ^ a + g ^ a' + (g - 1) * (a + a') + k ≤ n + 2)
    (φ : DMFormula (n * (n - 1) / 2))
    (hφ : ∀ x : Fin (n * (n - 1) / 2) → Bool,
      φ.eval x = decide (∃ S : Finset (Fin n), S.card = k ∧
        ∀ p ∈ S, ∀ q ∈ S, (p : ℕ) < (q : ℕ) →
          (List.ofFn x).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false = true))
    (i q : ℕ) (hi : i < n) (hq : q < (n - 1 - i) / (g * (a + a'))) :
    g ^ (a + a') ≤ leavesIn (blockEdges i q hq) φ := by
  rcases exists_block_embedding hg ha hk hroom i q hi hq with ⟨emb, hcenter, hleft, hright⟩
  let B : Finset (Fin (n * (n - 1) / 2)) := blockEdges i q hq
  let Fam : Finset (Finset (TransPair g a a')) := Finset.univ.erase ∅
  let ρ : Finset (TransPair g a a') → (Fin (n * (n - 1) / 2) → Bool) :=
    fun F => edgeVecOf emb F (fun _ => false)
  let mkY : (StarLeaf g a a' → Bool) → (B → Bool) :=
    fun y e =>
      if h : ∃ sl : StarLeaf g a a', blockEdgeFin i q hq (starLeafIdx sl) = e.1
      then y h.choose
      else false
  have hmerge_eq : ∀ (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool),
      (fun e => if h : e ∈ B then mkY y ⟨e, h⟩ else ρ F e) = edgeVecOf emb F y := by
    intro F y
    funext e
    by_cases he : e ∈ B
    · rw [dif_pos he]
      simp only [B, blockEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with ⟨t, rfl⟩
      have hsl : ∃ sl : StarLeaf g a a', starLeafIdx sl = t := by
        by_cases ht : t.1 < a * g
        · refine ⟨Sum.inl (⟨t.1 / g, ?_⟩, ⟨t.1 % g, Nat.mod_lt _ (by omega)⟩), ?_⟩
          · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht (Nat.mul_comm a g))
          · simp only [starLeafIdx, Fin.ext_iff]
            have := Nat.div_add_mod t.1 g
            rw [Nat.mul_comm] at this
            omega
        · refine ⟨Sum.inr (⟨(t.1 - a * g) / g, ?_⟩, ⟨(t.1 - a * g) % g, Nat.mod_lt _ (by omega)⟩), ?_⟩
          · have hlt : t.1 - a * g < g * a' := by
              have h1 : g * (a + a') = a * g + g * a' := by ring
              omega
            exact Nat.div_lt_of_lt_mul hlt
          · simp only [starLeafIdx, Fin.ext_iff]
            have := Nat.div_add_mod (t.1 - a * g) g
            rw [Nat.mul_comm] at this
            omega
      rcases hsl with ⟨sl, rfl⟩
      have hex_sl : ∃ sl' : StarLeaf g a a',
          blockEdgeFin i q hq (starLeafIdx sl') = blockEdgeFin i q hq (starLeafIdx sl) :=
        ⟨sl, rfl⟩
      have hchoose_eq : hex_sl.choose = sl := by
        have h1 : edgeIdx i (blockStarIdx i q (starLeafIdx hex_sl.choose) hq).1 =
            edgeIdx i (blockStarIdx i q (starLeafIdx sl) hq).1 := congrArg Fin.val hex_sl.choose_spec
        have h2 := edgeIdx_inj (by simp [blockStarIdx]; omega) (by simp [blockStarIdx]; omega) h1
        have h3 : (starLeafIdx hex_sl.choose).1 = (starLeafIdx sl).1 := by
          have := h2.2
          simp only [blockStarIdx] at this
          omega
        exact starLeafIdx_inj (Fin.ext h3)
      simp only [mkY, dif_pos hex_sl, hchoose_eq]
      rcases sl with ⟨r, c⟩ | ⟨r, c⟩
      · have hlt : (emb VTag.center).1 < (emb (VTag.leftPart r c)).1 := by
          rw [hcenter, hleft]
          simp [blockStarIdx]
          omega
        have heq_fin : blockEdgeFin i q hq (starLeafIdx (Sum.inl (r, c))) =
            ⟨edgeIdx (emb VTag.center).1 (emb (VTag.leftPart r c)).1,
              edgeIdx_lt hlt (emb (VTag.leftPart r c)).2⟩ := by
          apply Fin.ext
          simp [blockEdgeFin, hcenter, hleft]
        rw [heq_fin, edgeVecOf_pair emb F y VTag.center (VTag.leftPart r c) hlt]
        rfl
      · have hlt : (emb VTag.center).1 < (emb (VTag.rightPart r c)).1 := by
          rw [hcenter, hright]
          simp [blockStarIdx]
          omega
        have heq_fin : blockEdgeFin i q hq (starLeafIdx (Sum.inr (r, c))) =
            ⟨edgeIdx (emb VTag.center).1 (emb (VTag.rightPart r c)).1,
              edgeIdx_lt hlt (emb (VTag.rightPart r c)).2⟩ := by
          apply Fin.ext
          simp [blockEdgeFin, hcenter, hright]
        rw [heq_fin, edgeVecOf_pair emb F y VTag.center (VTag.rightPart r c) hlt]
        rfl
    · rw [dif_neg he]
      simp only [ρ, edgeVecOf]
      by_cases hex : ∃ v₁ v₂ : VTag g a a' (k - (a + a' + 3)),
          (emb v₁).1 < (emb v₂).1 ∧ edgeIdx (emb v₁).1 (emb v₂).1 = e.1
      · simp only [dif_pos hex]
        have hvlt : (emb hex.choose).1 < (emb hex.choose_spec.choose).1 := hex.choose_spec.choose_spec.1
        have hveq : edgeIdx (emb hex.choose).1 (emb hex.choose_spec.choose).1 = e.1 := hex.choose_spec.choose_spec.2
        have hneq : ∀ v₁ v₂ : VTag g a a' (k - (a + a' + 3)),
            (emb v₁).1 < (emb v₂).1 → edgeIdx (emb v₁).1 (emb v₂).1 = e.1 →
            starAdj F (fun _ => false) v₁ v₂ = starAdj F y v₁ v₂ := by
          intro v₁ v₂ hlt' heq'
          cases v₁ with
          | center =>
            cases v₂ with
            | leftPart r c =>
              exfalso
              apply he
              simp only [B, blockEdges, Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨starLeafIdx (Sum.inl (r, c)), Fin.ext ?_⟩
              simp only [blockEdgeFin]
              rw [← heq', hcenter, hleft]
            | rightPart r c =>
              exfalso
              apply he
              simp only [B, blockEdges, Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨starLeafIdx (Sum.inr (r, c)), Fin.ext ?_⟩
              simp only [blockEdgeFin]
              rw [← heq', hcenter, hright]
            | _ => rfl
          | leftPart r c =>
            cases v₂ with
            | center =>
              exfalso
              rw [hcenter, hleft] at hlt'
              simp [blockStarIdx] at hlt'
              omega
            | _ => rfl
          | rightPart r c =>
            cases v₂ with
            | center =>
              exfalso
              rw [hcenter, hright] at hlt'
              simp [blockStarIdx] at hlt'
              omega
            | _ => rfl
          | _ => cases v₂ <;> rfl
        exact hneq hex.choose hex.choose_spec.choose hvlt hveq
      · simp only [dif_neg hex]
  have hsubfn_eval : ∀ (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool),
      subfn B φ (ρ F) (mkY y) = true ↔
        ∃ pr ∈ F, (∀ r : Fin a, y (Sum.inl (r, pr.1 r)) = true) ∧
          (∀ r : Fin a', y (Sum.inr (r, pr.2 r)) = true) := by
    intro F y
    simp only [subfn, hmerge_eq, hφ, decide_eq_true_eq]
    exact clique_on_edgeVecOf_iff hk emb F y
  let indY : TransPair g a a' → StarLeaf g a a' → Bool := fun pr sl =>
    match sl with
    | Sum.inl (r, c) => decide (c = pr.1 r)
    | Sum.inr (r, c) => decide (c = pr.2 r)
  have hindY_eval : ∀ (F : Finset (TransPair g a a')) (pr : TransPair g a a'),
      subfn B φ (ρ F) (mkY (indY pr)) = true ↔ pr ∈ F := by
    intro F pr
    rw [hsubfn_eval]
    constructor
    · rintro ⟨pr', hpr', h1, h2⟩
      have heq : pr' = pr := by
        apply Prod.ext
        · funext r
          simpa [indY] using h1 r
        · funext r
          simpa [indY] using h2 r
      rwa [← heq]
    · intro hpr
      exact ⟨pr, hpr, fun r => by simp [indY], fun r => by simp [indY]⟩
  have hfalse_eval : ∀ F : Finset (TransPair g a a'),
      subfn B φ (ρ F) (mkY (fun _ => false)) = false := by
    intro F
    cases h : subfn B φ (ρ F) (mkY (fun _ => false)) with
    | false => rfl
    | true =>
      exfalso
      rcases (hsubfn_eval F (fun _ => false)).mp h with ⟨pr, _, h1, h2⟩
      by_cases ha0 : 1 ≤ a
      · have := h1 ⟨0, by omega⟩
        contradiction
      · have ha'0 : 1 ≤ a' := by omega
        have := h2 ⟨0, by omega⟩
        contradiction
  have hM : 1 ≤ g ^ (a + a') := Nat.one_le_pow _ _ (by omega)
  have hFam_card : 2 ^ (g ^ (a + a')) ≤ Fam.card + 1 := by
    have hTP : Fintype.card (TransPair g a a') = g ^ (a + a') := by
      simp [TransPair, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, pow_add]
    have hU : (Finset.univ : Finset (Finset (TransPair g a a'))).card = 2 ^ (g ^ (a + a')) := by
      rw [Finset.card_univ, Fintype.card_finset, hTP]
    have hmem : (∅ : Finset (TransPair g a a')) ∈ (Finset.univ : Finset (Finset (TransPair g a a'))) :=
      Finset.mem_univ _
    have herase : Fam.card = 2 ^ (g ^ (a + a')) - 1 := by
      simp only [Fam, Finset.card_erase_of_mem hmem, hU]
    have hpos2 : 1 ≤ 2 ^ (g ^ (a + a')) := Nat.one_le_pow _ _ (by omega)
    omega
  refine nechiporuk_block_le B φ (g ^ (a + a')) hM Fam ρ hFam_card ?_ ?_
  · intro F hF
    have hne : F ≠ ∅ := (Finset.mem_erase.mp hF).1
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨pr, hpr⟩
    constructor
    · intro heq
      have ht := (hindY_eval F pr).mpr hpr
      have hf : subfn B φ (ρ F) (mkY (indY pr)) = false := congrFun heq (mkY (indY pr))
      rw [hf] at ht
      contradiction
    · intro heq
      have hf := hfalse_eval F
      have ht : subfn B φ (ρ F) (mkY (fun _ => false)) = true :=
        congrFun heq (mkY (fun _ => false))
      rw [ht] at hf
      contradiction
  · intro F₁ _ F₂ _ heq
    ext pr
    have h1 := hindY_eval F₁ pr
    have h2 := hindY_eval F₂ pr
    rw [heq] at h1
    exact h1.symm.trans h2

end BlockEmbedding

end PEqualNP.Outside.L_meta_171534_aux.K76

namespace PEqualNP.Outside.L_meta_171534_aux

theorem K76.main : (
  ∀ (n k g a a' s : ℕ), 2 ≤ g → 1 ≤ a + a' → a + a' + 3 ≤ k →
    g ^ a + g ^ a' + (g - 1) * (a + a') + k ≤ n + 2 →
    PEqualNP.MetaComplexity.HasLeafSize (n * (n - 1) / 2) (fun x : Fin (n * (n - 1) / 2) → Bool => decide (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) s →
    (∑ i ∈ Finset.range n, (n - 1 - i) / (g * (a + a'))) * g ^ (a + a') ≤ s
  ) := by
  intro n k g a a' s hg ha hk hroom ⟨φ, hleaves, hφ⟩
  let blocks : Finset (Σ i : ℕ, ℕ) :=
    (Finset.range n).sigma (fun i => Finset.range ((n - 1 - i) / (g * (a + a'))))
  let B : (Σ _ : ℕ, ℕ) → Finset (Fin (n * (n - 1) / 2)) := fun b =>
    if hq : b.2 < (n - 1 - b.1) / (g * (a + a')) then
      PEqualNP.Outside.L_meta_171534_aux.K76.blockEdges b.1 b.2 hq
    else ∅
  have hdisj : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rcases b₁ with ⟨i₁, q₁⟩
    rcases b₂ with ⟨i₂, q₂⟩
    simp only [blocks, Finset.mem_sigma, Finset.mem_range] at hb₁ hb₂
    simp only [B, dif_pos hb₁.2, dif_pos hb₂.2]
    exact PEqualNP.Outside.L_meta_171534_aux.K76.blockEdges_disjoint i₁ q₁ hb₁.2 i₂ q₂ hb₂.2 (fun h =>
      hne (by rcases h with ⟨rfl, rfl⟩; rfl))
  have hcard : blocks.card = ∑ i ∈ Finset.range n, (n - 1 - i) / (g * (a + a')) := by
    simp [blocks]
  have heach : ∀ b ∈ blocks, g ^ (a + a') ≤ PEqualNP.Outside.L_meta_171534_aux.K76.leavesIn (B b) φ := by
    intro b hb
    rcases b with ⟨i, q⟩
    simp only [blocks, Finset.mem_sigma, Finset.mem_range] at hb
    simp only [B, dif_pos hb.2]
    exact PEqualNP.Outside.L_meta_171534_aux.K76.block_leavesIn_ge hg ha hk hroom φ hφ i q hb.1 hb.2
  calc (∑ i ∈ Finset.range n, (n - 1 - i) / (g * (a + a'))) * g ^ (a + a')
      = blocks.card * g ^ (a + a') := by rw [hcard]
    _ = ∑ _b ∈ blocks, g ^ (a + a') := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ b ∈ blocks, PEqualNP.Outside.L_meta_171534_aux.K76.leavesIn (B b) φ := Finset.sum_le_sum heach
    _ ≤ φ.leaves := PEqualNP.Outside.L_meta_171534_aux.K76.sum_leavesIn_le blocks B hdisj φ
    _ ≤ s := hleaves

namespace M95

open Finset

def tr (j : ℕ) : ℕ := j * (j - 1) / 2

theorem tr_eq (j : ℕ) : tr j = j.choose 2 := (Nat.choose_two_right j).symm

theorem tr_succ (j : ℕ) : tr (j + 1) = tr j + j := by
  rw [tr_eq, tr_eq, Nat.choose_succ_succ', Nat.choose_one_right]; ring

theorem tr_mono {a b : ℕ} (h : a ≤ b) : tr a ≤ tr b := by
  rw [tr_eq, tr_eq]; exact Nat.choose_le_choose 2 h

theorem enc_lt {i j b : ℕ} (h : i < j) (hj : j < b) : tr j + i < tr b := by
  have := tr_mono (show j + 1 ≤ b by omega)
  rw [tr_succ] at this; omega

theorem enc_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (e : tr j + i = tr j' + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := enc_lt h hj; omega
  · subst hj; omega
  · have := enc_lt h' hj; omega

theorem tr_two_mul (j : ℕ) : tr j * 2 = j * (j - 1) := by
  rw [tr_eq, Nat.choose_two_right]
  exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self j))

theorem getD_ofFn {m : ℕ} (f : Fin m → Bool) (i : ℕ) (h : i < m) :
    (List.ofFn f).getD i false = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def col (v x : ℕ) : ℕ := (x - 2 * (v / 16)) % (v / 16 - 1)

def P (v : ℕ) : Finset (ℕ × ℕ) :=
  (range v ×ˢ range v).filter
    (fun q => 2 * (v / 16) ≤ q.1 ∧ q.1 < q.2 ∧ ¬ col v q.1 = col v q.2)

def eN (v : ℕ) : Finset ℕ := (P v).image (fun q => tr q.2 + q.1)

theorem eN_lt {v a : ℕ} (h : a ∈ eN v) : a < v.choose 2 := by
  simp only [eN, P, mem_image, mem_filter, mem_product, mem_range] at h
  obtain ⟨q, ⟨⟨_, hj⟩, _, hij, _⟩, rfl⟩ := h
  rw [← tr_eq]; exact enc_lt hij hj

def e (v : ℕ) : Finset (Fin (v.choose 2)) := univ.filter (fun p => (p : ℕ) ∈ eN v)

theorem mem_e {v : ℕ} {p : Fin (v.choose 2)} : p ∈ e v ↔ (p : ℕ) ∈ eN v := by
  unfold e; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem e_ge {v : ℕ} {p : Fin (v.choose 2)} (h : p ∈ e v) : (2 * (v / 16)).choose 2 ≤ p := by
  rw [mem_e] at h
  simp only [eN, P, mem_filter, mem_image, mem_product, mem_range] at h
  obtain ⟨q, ⟨_, hn, hij, _⟩, hp⟩ := h
  rw [← hp, ← tr_eq]
  have := tr_mono (show 2 * (v / 16) ≤ q.2 by omega)
  omega

theorem mem_e_iff {v i j : ℕ} (hij : i < j) (hj : j < v) (hb : tr j + i < v.choose 2) :
    (⟨tr j + i, hb⟩ : Fin (v.choose 2)) ∈ e v ↔ 2 * (v / 16) ≤ i ∧ ¬ col v i = col v j := by
  rw [mem_e]
  simp only [eN, P, mem_filter, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨q, ⟨_, hn, hq, hc⟩, hp⟩
    obtain ⟨h1, h2⟩ := enc_inj hq hij hp
    rw [← h1, ← h2]; exact ⟨hn, hc⟩
  · rintro ⟨hn, hc⟩
    exact ⟨(i, j), ⟨⟨show i < v by omega, hj⟩, hn, hij, hc⟩, rfl⟩

noncomputable def ord (v : ℕ) : Fin (e v).card ≃o { x // x ∈ e v } := (e v).orderIsoOfFin rfl

noncomputable def pr (v : ℕ) : Fin (v.choose 2) → Bool ⊕ (Fin ((2 * (v / 16)).choose 2) × Bool) :=
  fun p =>
    if h : (p : ℕ) < (2 * (v / 16)).choose 2 then Sum.inr (⟨p, h⟩, true)
    else if he : p ∈ e v then
      if hr : (((ord v).symm ⟨p, he⟩ : Fin (e v).card) : ℕ) < (2 * (v / 16)).choose 2 then
        Sum.inr (⟨_, hr⟩, false)
      else Sum.inl (decide ((((ord v).symm ⟨p, he⟩ : Fin (e v).card) : ℕ) < v.choose 2 / 2))
    else Sum.inl false

noncomputable def g (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2)) : Bool :=
  Sum.elim (fun b : Bool => b) (fun es : Fin ((2 * (v / 16)).choose 2) × Bool => y es.1 == es.2) (pr v p)

noncomputable def inner (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (r : Fin (e v).card) : Bool :=
  if hr : (r : ℕ) < (2 * (v / 16)).choose 2 then (y ⟨r, hr⟩ == false)
  else decide ((r : ℕ) < v.choose 2 / 2)

theorem g_copy (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2))
    (h : (p : ℕ) < (2 * (v / 16)).choose 2) : g v y p = y ⟨p, h⟩ := by
  simp [g, pr, h]

theorem g_out (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2))
    (h : ¬ (p : ℕ) < (2 * (v / 16)).choose 2) (he : p ∉ e v) : g v y p = false := by
  simp [g, pr, h, he]

theorem g_in (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2))
    (h : ¬ (p : ℕ) < (2 * (v / 16)).choose 2) (he : p ∈ e v) :
    g v y p = inner v y ((ord v).symm ⟨p, he⟩) := by
  simp only [g, pr, dif_neg h, dif_pos he, inner]
  split_ifs <;> rfl

theorem N_le (v : ℕ) : (2 * (v / 16)).choose 2 ≤ v.choose 2 / 2 := by
  rw [← tr_eq, ← tr_eq]
  have h1 := tr_two_mul (2 * (v / 16))
  have h2 := tr_two_mul v
  have h3 : (2 * (2 * (v / 16))) * (2 * (v / 16) - 1) ≤ v * (v - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : tr (2 * (v / 16)) * 4 ≤ tr v * 2 := by nlinarith
  omega

theorem card_e (v : ℕ) : (e v).card = (P v).card := by
  have h1 : (e v).card = (eN v).card := by
    symm
    apply card_bij (fun a ha => (⟨a, eN_lt ha⟩ : Fin (v.choose 2)))
    · intro a ha; exact mem_e.2 ha
    · intro a ha b hb h; simpa using h
    · intro p hp; exact ⟨p, mem_e.1 hp, rfl⟩
  rw [h1, eN, card_image_of_injOn]
  intro a ha b hb hab
  simp only [P, coe_filter, mem_coe, mem_filter, mem_product, mem_range, Set.mem_setOf_eq] at ha hb
  obtain ⟨h1, h2⟩ := enc_inj ha.2.2.1 hb.2.2.1 hab
  exact Prod.ext h1 h2

theorem card_P_sum (v : ℕ) : (P v).card = ∑ j ∈ range v,
    ((range v).filter (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card := by
  rw [P, card_filter, sum_product_right]
  apply sum_congr rfl
  intro j _
  rw [card_filter]

theorem row_ge (v j : ℕ) (hv : 64 ≤ v) (hj : j < v) :
    (j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1) ≤
      ((range v).filter (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card := by
  have hc : 0 < v / 16 - 1 := by omega
  · have hrow : (range v).filter (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j) =
        (Ico (2 * (v / 16)) j).filter (fun i => ¬ col v i = col v j) := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]
      constructor <;> intro h <;> omega
    rw [hrow]
    have hsplit := card_filter_add_card_filter_not
      (s := Ico (2 * (v / 16)) j) (fun i => col v i = col v j)
    rw [Nat.card_Ico] at hsplit
    have hsame : ((Ico (2 * (v / 16)) j).filter (fun i => col v i = col v j)).card ≤
        (j - 2 * (v / 16)) / (v / 16 - 1) := by
      have := card_le_card_of_injOn (fun i => (i - 2 * (v / 16)) / (v / 16 - 1))
        (s := (Ico (2 * (v / 16)) j).filter (fun i => col v i = col v j))
        (t := range ((j - 2 * (v / 16)) / (v / 16 - 1))) ?_ ?_
      · simpa using this
      · intro i hi
        simp only [coe_filter, mem_coe, mem_filter, mem_Ico, Set.mem_setOf_eq, coe_range,
          Set.mem_Iio, mem_range] at hi ⊢
        obtain ⟨⟨h1, h2⟩, h3⟩ := hi
        simp only [col] at h3
        by_contra hlt
        push_neg at hlt
        have a1 := Nat.div_add_mod (i - 2 * (v / 16)) (v / 16 - 1)
        have a2 := Nat.div_add_mod (j - 2 * (v / 16)) (v / 16 - 1)
        have a3 := Nat.mul_le_mul_left (v / 16 - 1) hlt
        omega
      · intro a ha b hb hab
        simp only [coe_filter, mem_coe, mem_filter, mem_Ico, Set.mem_setOf_eq] at ha hb
        simp only [col] at ha hb
        have a1 := Nat.div_add_mod (a - 2 * (v / 16)) (v / 16 - 1)
        have a2 := Nat.div_add_mod (b - 2 * (v / 16)) (v / 16 - 1)
        have a3 : (v / 16 - 1) * ((a - 2 * (v / 16)) / (v / 16 - 1)) =
            (v / 16 - 1) * ((b - 2 * (v / 16)) / (v / 16 - 1)) := congrArg ((v / 16 - 1) * ·) hab
        omega
    omega

theorem term_le (c t : ℕ) (hc : 0 < c) : (c - 1) * t ≤ c * (t - t / c) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hq := Nat.div_mul_le_self t (c' + 1)
  have hq2 := Nat.div_le_self t (c' + 1)
  generalize t / (c' + 1) = q at *
  obtain ⟨d, rfl⟩ : ∃ d, t = q + d := ⟨t - q, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  nlinarith [hq]

theorem sum_sub_two (n : ℕ) : ∀ v : ℕ, (∑ j ∈ range v, (j - n)) * 2 = (v - n) * (v - n - 1)
  | 0 => by simp
  | v + 1 => by
    rw [sum_range_succ, add_mul, sum_sub_two n v]
    rcases Nat.lt_or_ge v n with h | h
    · have e1 : v - n = 0 := by omega
      have e2 : v + 1 - n = 0 := by omega
      simp [e1, e2]
    · obtain ⟨a, rfl⟩ : ∃ a, v = n + a := ⟨v - n, by omega⟩
      rw [show n + a - n = a by omega, show n + a + 1 - n = a + 1 by omega]
      cases a with
      | zero => simp
      | succ a => simp only [Nat.add_sub_cancel]; ring

theorem E_ge {v : ℕ} (hv : 64 ≤ v) : v.choose 2 / 2 ≤ (e v).card := by
  rw [card_e, card_P_sum]
  have hc : 0 < v / 16 - 1 := by omega
  have h1 : ∑ j ∈ range v, ((j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1)) ≤
      ∑ j ∈ range v, ((range v).filter
        (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card :=
    sum_le_sum (fun j hj => row_ge v j hv (mem_range.1 hj))
  have h2 : (v / 16 - 1 - 1) * ∑ j ∈ range v, (j - 2 * (v / 16)) ≤
      (v / 16 - 1) * ∑ j ∈ range v, ((j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1)) := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum (fun j _ => term_le (v / 16 - 1) (j - 2 * (v / 16)) hc)
  have h3 := sum_sub_two (2 * (v / 16)) v
  generalize ∑ j ∈ range v, ((range v).filter
        (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card = R at *
  generalize ∑ j ∈ range v, ((j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1)) = S at *
  generalize ∑ j ∈ range v, (j - 2 * (v / 16)) = T at *
  obtain ⟨K, hK⟩ : ∃ K, v / 16 = K + 4 := ⟨v / 16 - 4, by omega⟩
  obtain ⟨r, ev⟩ : ∃ r, v = 16 * K + 64 + r := ⟨v - (16 * K + 64), by omega⟩
  have h4 : v.choose 2 * 2 = (16 * K + 64 + r) * (16 * K + 63 + r) := by
    rw [← tr_eq, tr_two_mul, show v - 1 = 16 * K + 63 + r by omega, ← ev]
  rw [hK, show K + 4 - 1 - 1 = K + 2 by omega, show K + 4 - 1 = K + 3 by omega] at h2
  rw [hK, show v - 2 * (K + 4) = 14 * K + 56 + r by omega,
    show 14 * K + 56 + r - 1 = 14 * K + 55 + r by omega] at h3
  generalize v.choose 2 = M at *
  have poly : (K + 3) * ((16 * K + 64 + r) * (16 * K + 63 + r)) +
      (136 * K ^ 3 + 24 * K ^ 2 * r + K * r ^ 2 + 1092 * K ^ 2 + 111 * K * r + 2248 * K + r ^ 2 +
        63 * r + 224) = 2 * (K + 2) * ((14 * K + 56 + r) * (14 * K + 55 + r)) := by ring
  have h5 : (K + 3) * (M * 2) ≤ (K + 3) * (4 * S) := by
    calc (K + 3) * (M * 2) = (K + 3) * ((16 * K + 64 + r) * (16 * K + 63 + r)) := by rw [h4]
      _ ≤ 2 * (K + 2) * ((14 * K + 56 + r) * (14 * K + 55 + r)) := Nat.le.intro poly
      _ = 4 * ((K + 2) * T) := by rw [← h3]; ring
      _ ≤ 4 * ((K + 3) * S) := Nat.mul_le_mul_left 4 h2
      _ = (K + 3) * (4 * S) := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
  omega

theorem count_eq (v : ℕ) (hv : 64 ≤ v) (y : Fin ((2 * (v / 16)).choose 2) → Bool) :
    (univ.filter (fun p => g v y p = true)).card = v.choose 2 / 2 := by
  have hNM := N_le v
  have hE := E_ge hv
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter (fun p => g v y p = true))
    (fun p : Fin (v.choose 2) => (p : ℕ) < (2 * (v / 16)).choose 2)
  rw [filter_filter, filter_filter] at hsplit
  have hA : (univ.filter (fun p : Fin (v.choose 2) =>
      g v y p = true ∧ (p : ℕ) < (2 * (v / 16)).choose 2)).card =
      (univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = true)).card := by
    refine card_bij (s := univ.filter (fun p : Fin (v.choose 2) => g v y p = true ∧ (p : ℕ) < (2 * (v / 16)).choose 2))
      (t := univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = true))
      (fun p hp => (⟨p, (mem_filter.1 hp).2.2⟩ : Fin ((2 * (v / 16)).choose 2))) ?_ ?_ ?_
    · intro p hp
      have hp' := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and]
      rw [← g_copy v y p hp'.2]; exact hp'.1
    · intro a ha b hb hab
      exact Fin.ext (by simpa using hab)
    · intro b hb
      have hb' : y b = true := (mem_filter.1 hb).2
      have hlt : (b : ℕ) < v.choose 2 := lt_of_lt_of_le b.2 (le_trans hNM (Nat.div_le_self _ _))
      refine ⟨⟨b, hlt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by rw [g_copy v y _ b.2]; exact hb', b.2⟩
  have in_e : ∀ p : Fin (v.choose 2), g v y p = true → ¬ (p : ℕ) < (2 * (v / 16)).choose 2 →
      p ∈ e v := by
    intro p hg hn
    by_contra he
    rw [g_out v y p hn he] at hg
    exact Bool.false_ne_true hg
  have hB : (univ.filter (fun p : Fin (v.choose 2) =>
      g v y p = true ∧ ¬ (p : ℕ) < (2 * (v / 16)).choose 2)).card =
      (univ.filter (fun r : Fin (e v).card => inner v y r = true)).card := by
    apply card_bij (fun p hp => (ord v).symm ⟨p, in_e p (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2⟩)
    · intro p hp
      have hp' := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and]
      rw [← g_in v y p hp'.2]; exact hp'.1
    · intro a ha b hb hab
      have := congrArg Subtype.val ((ord v).symm.injective hab)
      exact this
    · intro r hr
      have hr' : inner v y r = true := (mem_filter.1 hr).2
      have he : ((ord v r) : Fin (v.choose 2)) ∈ e v := (ord v r).2
      have hn : ¬ (((ord v r) : Fin (v.choose 2)) : ℕ) < (2 * (v / 16)).choose 2 :=
        not_lt.2 (e_ge he)
      refine ⟨(ord v r : Fin (v.choose 2)), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, hn⟩
        rw [g_in v y _ hn he]
        simpa using hr'
      · simp
  have hsplit2 := card_filter_add_card_filter_not
    (s := univ.filter (fun r : Fin (e v).card => inner v y r = true))
    (fun r : Fin (e v).card => (r : ℕ) < (2 * (v / 16)).choose 2)
  rw [filter_filter, filter_filter] at hsplit2
  have hC1 : (univ.filter (fun r : Fin (e v).card =>
      inner v y r = true ∧ (r : ℕ) < (2 * (v / 16)).choose 2)).card =
      (univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = false)).card := by
    refine card_bij (s := univ.filter (fun r : Fin (e v).card => inner v y r = true ∧ (r : ℕ) < (2 * (v / 16)).choose 2))
      (t := univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = false))
      (fun r hr => (⟨r, (mem_filter.1 hr).2.2⟩ : Fin ((2 * (v / 16)).choose 2))) ?_ ?_ ?_
    · intro r hr
      have hr' := (mem_filter.1 hr).2
      simp only [mem_filter, mem_univ, true_and]
      have := hr'.1
      simp only [inner, dif_pos hr'.2] at this
      simpa using this
    · intro a ha b hb hab
      exact Fin.ext (by simpa using hab)
    · intro b hb
      have hb' : y b = false := (mem_filter.1 hb).2
      have hlt : (b : ℕ) < (e v).card := lt_of_lt_of_le b.2 (le_trans hNM hE)
      refine ⟨⟨b, hlt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, b.2⟩
      simp only [inner, dif_pos b.2]
      simpa using hb'
  have hC2 : (univ.filter (fun r : Fin (e v).card =>
      inner v y r = true ∧ ¬ (r : ℕ) < (2 * (v / 16)).choose 2)).card =
      v.choose 2 / 2 - (2 * (v / 16)).choose 2 := by
    rw [← Nat.card_Ico]
    refine card_bij (s := univ.filter (fun r : Fin (e v).card => inner v y r = true ∧ ¬ (r : ℕ) < (2 * (v / 16)).choose 2))
      (t := Ico ((2 * (v / 16)).choose 2) (v.choose 2 / 2)) (fun r _ => (r : ℕ)) ?_ ?_ ?_
    · intro r hr
      have hr' := (mem_filter.1 hr).2
      have := hr'.1
      simp only [inner, dif_neg hr'.2, decide_eq_true_eq] at this
      simp only [mem_Ico]
      omega
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro t ht
      simp only [mem_Ico] at ht
      refine ⟨⟨t, by omega⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      have hn : ¬ t < (2 * (v / 16)).choose 2 := by omega
      refine ⟨?_, hn⟩
      simp only [inner, dif_neg hn, decide_eq_true_eq]
      exact ht.2
  have hY := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin ((2 * (v / 16)).choose 2)))) (fun b => y b = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hY
  omega

theorem clique_iff (v : ℕ) (hv : 64 ≤ v) (y : Fin ((2 * (v / 16)).choose 2) → Bool) :
    (∃ S : Finset (Fin v), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn (g v y)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      ∃ S : Finset (Fin (2 * (v / 16))), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  have hnv : 2 * (v / 16) ≤ v := by omega
  have big : ∀ i j : ℕ, (hij : i < j) → (hj : j < v) →
      (List.ofFn (g v y)).getD (j * (j - 1) / 2 + i) false =
        g v y ⟨tr j + i, by rw [← tr_eq]; exact enc_lt hij hj⟩ :=
    fun i j hij hj => getD_ofFn _ _ _
  have small : ∀ i j : ℕ, (hij : i < j) → (hj : j < 2 * (v / 16)) →
      (List.ofFn y).getD (j * (j - 1) / 2 + i) false =
        y ⟨tr j + i, by rw [← tr_eq]; exact enc_lt hij hj⟩ :=
    fun i j hij hj => getD_ofFn _ _ _
  have vcopy : ∀ i j : ℕ, (hij : i < j) → (hj : j < 2 * (v / 16)) → ∀ hb : tr j + i < v.choose 2,
      g v y ⟨tr j + i, hb⟩ = y ⟨tr j + i, by rw [← tr_eq]; exact enc_lt hij hj⟩ :=
    fun i j hij hj hb => g_copy v y _ _
  have vfalse : ∀ i j : ℕ, i < j → j < v → 2 * (v / 16) ≤ j →
      ¬ (2 * (v / 16) ≤ i ∧ ¬ col v i = col v j) → ∀ hb : tr j + i < v.choose 2,
      g v y ⟨tr j + i, hb⟩ = false := by
    intro i j hij hj hn hne hb
    apply g_out
    · show ¬ (tr j + i < (2 * (v / 16)).choose 2)
      rw [← tr_eq]; have := tr_mono hn; omega
    · rw [mem_e_iff hij hj hb]; exact hne
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hall : ∀ s ∈ S, (s : ℕ) < 2 * (v / 16) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨s0, hs0, hs0n⟩ := hcon
      have hge : ∀ t ∈ S, 2 * (v / 16) ≤ (t : ℕ) := by
        intro t ht
        by_contra htn
        push_neg at htn
        have h1 := hcl t ht s0 hs0 (by omega)
        rw [big _ _ (by omega) s0.2, vfalse _ _ (by omega) s0.2 hs0n (by omega)] at h1
        exact Bool.false_ne_true h1
      have hc : 0 < v / 16 - 1 := by omega
      obtain ⟨a, ha, b, hb, hab, hcol⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := S) (t := range (v / 16 - 1)) (f := fun x : Fin v => col v x)
        (by rw [card_range, hS]; omega)
        (fun x _ => by simp only [coe_range, Set.mem_Iio, col]; exact Nat.mod_lt _ hc)
      have hcol' : col v a = col v b := hcol
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
      · have h1 := hcl a ha b hb h
        rw [big _ _ h b.2, vfalse _ _ h b.2 (hge b hb) (fun h' => h'.2 hcol')] at h1
        exact Bool.false_ne_true h1
      · have h1 := hcl b hb a ha h
        rw [big _ _ h a.2, vfalse _ _ h a.2 (hge a ha) (fun h' => h'.2 hcol'.symm)] at h1
        exact Bool.false_ne_true h1
    refine ⟨univ.filter (fun a : Fin (2 * (v / 16)) => Fin.castLE hnv a ∈ S), ?_, ?_⟩
    · refine Eq.trans ?_ hS
      apply card_bij (fun a _ => Fin.castLE hnv a)
      · intro a ha; exact (mem_filter.1 ha).2
      · intro a _ b _ h; exact Fin.castLE_injective hnv h
      · intro s hs
        refine ⟨⟨s, hall s hs⟩, ?_, Fin.ext rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact hs
    · intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      have h1 := hcl _ ha' _ hb' hab
      simp only [Fin.coe_castLE] at h1
      rw [big _ _ hab (lt_of_lt_of_le b.2 hnv), vcopy _ _ hab b.2] at h1
      rw [small _ _ hab b.2]; exact h1
  · rintro ⟨S, hS, hcl⟩
    refine ⟨S.map (Fin.castLEEmb hnv), by rw [card_map, hS], ?_⟩
    intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hj
    simp only [Fin.castLEEmb_apply, Fin.coe_castLE] at hij ⊢
    rw [big _ _ hij (lt_of_lt_of_le b.2 hnv), vcopy _ _ hij b.2]
    have := hcl a ha b hb hij
    rw [small _ _ hij b.2] at this; exact this

theorem map95 : (∀ v : ℕ, 64 ≤ v →
  ∃ pr : Fin (v.choose 2) → Bool ⊕ (Fin ((2 * (v / 16)).choose 2) × Bool),
    ∀ y : Fin ((2 * (v / 16)).choose 2) → Bool,
      (List.ofFn (fun p : Fin (v.choose 2) => Sum.elim (fun b : Bool => b) (fun es : Fin ((2 * (v / 16)).choose 2) × Bool => y es.1 == es.2) (pr p))).count true = v.choose 2 / 2 ∧
      ((∃ S : Finset (Fin (v)), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn (fun p : Fin (v.choose 2) => Sum.elim (fun b : Bool => b) (fun es : Fin ((2 * (v / 16)).choose 2) × Bool => y es.1 == es.2) (pr p))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        ∃ S : Finset (Fin (2 * (v / 16))), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro v hv
  refine ⟨pr v, fun y => ⟨?_, ?_⟩⟩
  · show (List.ofFn (g v y)).count true = v.choose 2 / 2
    rw [List.count_ofFn]
    exact count_eq v hv y
  · exact clique_iff v hv y

theorem map95' (v k M N : ℕ) (hv : 64 ≤ v) (hk : v / 16 = k) (hM : v.choose 2 = M)
    (hN : (2 * k).choose 2 = N) :
    ∃ pr : Fin M → Bool ⊕ (Fin N × Bool),
      ∀ y : Fin N → Bool,
        (List.ofFn (fun p : Fin M => Sum.elim (fun b : Bool => b) (fun es : Fin N × Bool => y es.1 == es.2) (pr p))).count true = M / 2 ∧
        ((∃ S : Finset (Fin (v)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn (fun p : Fin M => Sum.elim (fun b : Bool => b) (fun es : Fin N × Bool => y es.1 == es.2) (pr p))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
          ∃ S : Finset (Fin (2 * k)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  subst hk
  subst hM
  subst hN
  first
    | exact map95 v hv
    | simpa using map95 v hv

end M95

namespace Plug

open PEqualNP.MetaComplexity

def ev {M : ℕ} (y : Fin M → Bool) : Bool ⊕ DMFormula M → Bool
  | Sum.inl c => c
  | Sum.inr φ => φ.eval y

def lv {M : ℕ} : Bool ⊕ DMFormula M → ℕ
  | Sum.inl _ => 0
  | Sum.inr φ => φ.leaves

def andS {M : ℕ} : Bool ⊕ DMFormula M → Bool ⊕ DMFormula M → Bool ⊕ DMFormula M
  | Sum.inl true, r => r
  | Sum.inl false, _ => Sum.inl false
  | Sum.inr a, Sum.inl true => Sum.inr a
  | Sum.inr _, Sum.inl false => Sum.inl false
  | Sum.inr a, Sum.inr b => Sum.inr (DMFormula.and a b)

def orS {M : ℕ} : Bool ⊕ DMFormula M → Bool ⊕ DMFormula M → Bool ⊕ DMFormula M
  | Sum.inl true, _ => Sum.inl true
  | Sum.inl false, r => r
  | Sum.inr _, Sum.inl true => Sum.inl true
  | Sum.inr a, Sum.inl false => Sum.inr a
  | Sum.inr a, Sum.inr b => Sum.inr (DMFormula.or a b)

def litS {M : ℕ} (b : Bool) : Bool ⊕ (Fin M × Bool) → Bool ⊕ DMFormula M
  | Sum.inl c => Sum.inl (if b then c else !c)
  | Sum.inr es => Sum.inr (DMFormula.lit es.1 (b == es.2))

def sub {N M : ℕ} (pr : Fin N → Bool ⊕ (Fin M × Bool)) : DMFormula N → Bool ⊕ DMFormula M
  | DMFormula.lit i b => litS b (pr i)
  | DMFormula.and φ ψ => andS (sub pr φ) (sub pr ψ)
  | DMFormula.or φ ψ => orS (sub pr φ) (sub pr ψ)

theorem ev_andS {M : ℕ} (y : Fin M → Bool) (l r : Bool ⊕ DMFormula M) :
    ev y (andS l r) = (ev y l && ev y r) := by
  cases l with
  | inl c =>
    cases c <;> (first | rfl | simp [andS, ev])
  | inr a =>
    cases r with
    | inl d => cases d <;> (first | rfl | simp [andS, ev])
    | inr b => first | rfl | simp [andS, ev, DMFormula.eval]

theorem ev_orS {M : ℕ} (y : Fin M → Bool) (l r : Bool ⊕ DMFormula M) :
    ev y (orS l r) = (ev y l || ev y r) := by
  cases l with
  | inl c =>
    cases c <;> (first | rfl | simp [orS, ev])
  | inr a =>
    cases r with
    | inl d => cases d <;> (first | rfl | simp [orS, ev])
    | inr b => first | rfl | simp [orS, ev, DMFormula.eval]

theorem lv_andS {M : ℕ} (l r : Bool ⊕ DMFormula M) : lv (andS l r) ≤ lv l + lv r := by
  cases l with
  | inl c =>
    cases c <;> (first | simp [andS, lv] | (simp only [andS, lv]; omega) | omega)
  | inr a =>
    cases r with
    | inl d => cases d <;> (first | simp [andS, lv] | (simp only [andS, lv]; omega) | omega)
    | inr b => first | exact Nat.le_refl _ | simp [andS, lv, DMFormula.leaves] | (simp only [andS, lv, DMFormula.leaves]; omega)

theorem lv_orS {M : ℕ} (l r : Bool ⊕ DMFormula M) : lv (orS l r) ≤ lv l + lv r := by
  cases l with
  | inl c =>
    cases c <;> (first | simp [orS, lv] | (simp only [orS, lv]; omega) | omega)
  | inr a =>
    cases r with
    | inl d => cases d <;> (first | simp [orS, lv] | (simp only [orS, lv]; omega) | omega)
    | inr b => first | exact Nat.le_refl _ | simp [orS, lv, DMFormula.leaves] | (simp only [orS, lv, DMFormula.leaves]; omega)

theorem ev_litS {M : ℕ} (y : Fin M → Bool) (b : Bool) (t : Bool ⊕ (Fin M × Bool)) :
    ev y (litS b t) = (if b then Sum.elim (fun b : Bool => b) (fun es : Fin M × Bool => y es.1 == es.2) t else !(Sum.elim (fun b : Bool => b) (fun es : Fin M × Bool => y es.1 == es.2) t)) := by
  cases t with
  | inl c => first | rfl | (cases b <;> simp [litS, ev])
  | inr es =>
    obtain ⟨e, q⟩ := es
    first
      | (show (if (b == q) then y e else !(y e)) = (if b then (y e == q) else !(y e == q))
         cases b <;> cases q <;> cases (y e) <;> rfl)
      | (cases b <;> cases q <;> cases h : y e <;> simp [litS, ev, DMFormula.eval, h])

theorem lv_litS {M : ℕ} (b : Bool) (t : Bool ⊕ (Fin M × Bool)) : lv (litS b t) ≤ 1 := by
  cases t <;> (first | exact Nat.zero_le _ | exact Nat.le_refl _ | simp [litS, lv, DMFormula.leaves])

theorem ev_sub {N M : ℕ} (pr : Fin N → Bool ⊕ (Fin M × Bool)) (y : Fin M → Bool) (φ : DMFormula N) :
    ev y (sub pr φ) = φ.eval (fun p : Fin N => Sum.elim (fun b : Bool => b) (fun es : Fin M × Bool => y es.1 == es.2) (pr p)) := by
  induction φ with
  | lit i b =>
    first
      | exact ev_litS y b (pr i)
      | (simp only [sub, DMFormula.eval]; exact ev_litS y b (pr i))
  | and φ ψ ih1 ih2 =>
    show ev y (andS (sub pr φ) (sub pr ψ)) = _
    first
      | (rw [ev_andS, ih1, ih2]; rfl)
      | rw [ev_andS, ih1, ih2]
      | simp [ev_andS, ih1, ih2, DMFormula.eval]
  | or φ ψ ih1 ih2 =>
    show ev y (orS (sub pr φ) (sub pr ψ)) = _
    first
      | (rw [ev_orS, ih1, ih2]; rfl)
      | rw [ev_orS, ih1, ih2]
      | simp [ev_orS, ih1, ih2, DMFormula.eval]

theorem lv_sub {N M : ℕ} (pr : Fin N → Bool ⊕ (Fin M × Bool)) (φ : DMFormula N) :
    lv (sub pr φ) ≤ φ.leaves := by
  induction φ with
  | lit i b => exact lv_litS b (pr i)
  | and φ ψ ih1 ih2 => exact Nat.le_trans (lv_andS (sub pr φ) (sub pr ψ)) (Nat.add_le_add ih1 ih2)
  | or φ ψ ih1 ih2 => exact Nat.le_trans (lv_orS (sub pr φ) (sub pr ψ)) (Nat.add_le_add ih1 ih2)

end Plug

namespace Glue

theorem band_iff (M : ℕ) (f : Fin M → Bool) (Q : Prop) (hc : (List.ofFn f).count true = M / 2) :
    (if (Finset.univ.filter (fun e : Fin M => f e = true)).card < (M / 2) then False else if (M / 2) < (Finset.univ.filter (fun e : Fin M => f e = true)).card then True else Q) ↔ Q := by
  have hcard : (Finset.univ.filter (fun e : Fin M => f e = true)).card = M / 2 := by
    first
      | exact (List.count_ofFn f true).symm.trans hc
      | (rw [← hc, List.count_ofFn])
      | simpa [List.count_ofFn] using hc
  have h1 : ¬ (Finset.univ.filter (fun e : Fin M => f e = true)).card < (M / 2) := by omega
  have h2 : ¬ (M / 2) < (Finset.univ.filter (fun e : Fin M => f e = true)).card := by omega
  first
    | rw [if_neg h1, if_neg h2]
    | simp only [if_neg h1, if_neg h2]
    | simp [hcard]

theorem getD_false (N m : ℕ) : (List.ofFn (fun _ : Fin N => false)).getD m false = false := by
  by_cases hm : m < N
  · exact M95.getD_ofFn _ m hm
  · first
      | exact List.getD_eq_default _ _ (by simpa using hm)
      | simp [List.getD_eq_getElem?_getD, hm]

theorem no_clique_false (n k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    ¬ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn (fun _ : Fin N => false)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  rintro ⟨S, hS, h⟩
  have h1 : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  have hne : (a : ℕ) ≠ (b : ℕ) := fun e => hab (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h3 := h a ha b hb hlt
    rw [getD_false] at h3
    exact Bool.false_ne_true h3
  · have h3 := h b hb a ha hlt
    rw [getD_false] at h3
    exact Bool.false_ne_true h3

theorem clique_true (n k : ℕ) (hk : k ≤ n) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn (fun _ : Fin (n * (n - 1) / 2) => true)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  have hex : ∃ t ⊆ (Finset.univ : Finset (Fin n)), t.card = k :=
    Finset.exists_subset_card_eq (by simpa using hk)
  obtain ⟨S, -, hS⟩ := hex
  refine ⟨S, hS, fun i _ j _ hij => ?_⟩
  have hb : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < n * (n - 1) / 2 := M95.enc_lt hij j.2
  exact M95.getD_ofFn _ _ hb

end Glue

end PEqualNP.Outside.L_meta_171534_aux

open PEqualNP.Outside.L_meta_171534_aux in
theorem PEqualNP.Outside.L_meta_171534 : ∀ (v g a a' s : ℕ), 64 ≤ v → 2 ≤ g → 1 ≤ a + a' → a + a' + 3 ≤ v / 16 →
  g ^ a + g ^ a' + (g - 1) * (a + a') + v / 16 ≤ 2 * (v / 16) + 2 →
  PEqualNP.MetaComplexity.HasLeafSize (v * (v - 1) / 2) (fun x : Fin (v * (v - 1) / 2) → Bool => decide (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < (v * (v - 1) / 2 / 2) then False else if (v * (v - 1) / 2 / 2) < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = (v / 16) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) s →
  (∑ i ∈ Finset.range (2 * (v / 16)), (2 * (v / 16) - 1 - i) / (g * (a + a'))) * g ^ (a + a') ≤ s := by
  intro v g a a' s hv hg ha hk hroom h
  obtain ⟨φ, hl, hφ⟩ := h
  obtain ⟨pr, hpr⟩ := M95.map95' v (v / 16) (v * (v - 1) / 2) (2 * (v / 16) * (2 * (v / 16) - 1) / 2)
    hv rfl (Nat.choose_two_right _) (Nat.choose_two_right _)
  have key : ∀ y : Fin (2 * (v / 16) * (2 * (v / 16) - 1) / 2) → Bool, (Plug.ev y (Plug.sub pr φ) = true ↔ (∃ S : Finset (Fin (2 * (v / 16))), S.card = (v / 16) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
    intro y
    have h0 := (Plug.ev_sub pr y φ).trans (hφ _)
    first
      | exact ((iff_of_eq (congrArg (fun b : Bool => b = true) h0)).trans (@decide_eq_true_iff _ _)).trans
          ((Glue.band_iff _ _ _ (hpr y).1).trans (hpr y).2)
      | (rw [h0, decide_eq_true_iff]; exact (Glue.band_iff _ _ _ (hpr y).1).trans (hpr y).2)
      | (rw [h0]; simp only [decide_eq_true_eq]; exact (Glue.band_iff _ _ _ (hpr y).1).trans (hpr y).2)
  cases hsub : Plug.sub pr φ with
  | inl c =>
    exfalso
    rw [hsub] at key
    exact Glue.no_clique_false (2 * (v / 16)) (v / 16) (by omega) _
      ((key (fun _ => false)).mp ((key (fun _ => true)).mpr (Glue.clique_true (2 * (v / 16)) (v / 16) (by omega))))
  | inr ψ =>
    have hlv := Plug.lv_sub pr φ
    rw [hsub] at hlv
    rw [hsub] at key
    apply K76.main (2 * (v / 16)) (v / 16) g a a' s hg ha hk hroom
    first
      | refine (show PEqualNP.MetaComplexity.HasLeafSize _ _ _ from
          Exists.intro ψ (And.intro (Nat.le_trans hlv hl) (fun y => ?_)))
      | refine ⟨ψ, Nat.le_trans hlv hl, fun y => ?_⟩
    first
      | exact Bool.eq_iff_iff.mpr ((key y).trans (@decide_eq_true_iff _ _).symm)
      | (rw [Bool.eq_iff_iff]; exact (key y).trans (@decide_eq_true_iff _ _).symm)
      | (have h2 := key y; simp only [Plug.ev] at h2; rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact h2)
