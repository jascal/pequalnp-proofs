import Mathlib
import PEqualNP.Defs

/-!
A Khrapchenko floor for the slice function of the open row L-meta-171456, against de Morgan
formulas (AND, OR, leaves are inputs or negated inputs): for v >= 64, with N = v(v-1)/2 edge bits,
every formula computing the band function (false below weight N div 2, true above it,
(v div 16)-clique at weight N div 2) has at least N^2/12 leaves.

Proof. Khrapchenko's inequality is proved here directly by induction on the formula
(section Khr): for A inside the true inputs and B inside the false inputs, with E the pairs of
A x B that differ in exactly one input, |E|^2 <= leaves * |A| * |B|. It is then applied with
A = inputs of weight l+1 and B = inputs of weight l (l = N div 2), both zero on every edge whose
two ends are congruent mod 3. A graph with no edge inside the three classes has no 4-clique, so
B is in the false inputs; A is above the layer, so it is in the true inputs. Each x in A has
l+1 neighbours in B, each y in B has at least N - N/3 - l neighbours in A.

Credit. Classical source: V. M. Khrapchenko, 1971. The two small lemmas only_diff and eq_of_diff
are copied from the public proof file of L-meta-171478 (lizthegrey), which states the same
inequality for literal partitions. The index lemmas tr_eq, tr_succ, tr_mono, enc_lt, getD_ofFn
are copied from the public proof file of L-meta-171495 (rraina). The formula and clique encodings
follow the rows L-meta-171475 (koolkao), L-meta-171476 (artemkolmykov), L-meta-171479 (synergy321).
-/

namespace PEqualNP.Outside.L_meta_171563_aux

open PEqualNP.MetaComplexity

theorem only_diff {n : ℕ} (x y : Fin n → Bool) (i : Fin n)
    (hc : (Finset.univ.filter (fun k : Fin n => x k ≠ y k)).card = 1) (hi : x i ≠ y i) :
    ∀ k, x k ≠ y k → k = i := by
  intro k hk
  have h1 := Finset.card_le_one.mp hc.le
  exact h1 k (by simp [hk]) i (by simp [hi])

theorem eq_of_diff {n : ℕ} (a b c : Fin n → Bool) (i : Fin n)
    (ha : ∀ k, a k ≠ c k → k = i) (hai : a i ≠ c i)
    (hb : ∀ k, b k ≠ c k → k = i) (hbi : b i ≠ c i) : a = b := by
  funext k
  by_cases h : k = i
  · subst h
    revert hai hbi
    cases a k <;> cases b k <;> cases c k <;> simp
  · have h1 : a k = c k := by
      by_contra hne; exact h (ha k hne)
    have h2 : b k = c k := by
      by_contra hne; exact h (hb k hne)
    rw [h1, h2]

/-! Section Khr: Khrapchenko's inequality for a formula. -/

def H {n : ℕ} (A B : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (A ×ˢ B).filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    (Finset.univ.filter (fun i : Fin n => p.1 i ≠ p.2 i)).card = 1)

theorem mem_H {n : ℕ} (A B : Finset (Fin n → Bool)) (p : (Fin n → Bool) × (Fin n → Bool)) :
    p ∈ H A B ↔ (p.1 ∈ A ∧ p.2 ∈ B) ∧
      (Finset.univ.filter (fun i : Fin n => p.1 i ≠ p.2 i)).card = 1 := by
  unfold H
  rw [Finset.mem_filter, Finset.mem_product]

theorem cs (h1 h2 L1 L2 x1 x2 : ℕ) (a1 : h1 ^ 2 ≤ L1 * x1) (a2 : h2 ^ 2 ≤ L2 * x2) :
    (h1 + h2) ^ 2 ≤ (L1 + L2) * (x1 + x2) := by
  have hpq : (h1 * h2) ^ 2 ≤ (L1 * x2) * (L2 * x1) := by
    calc (h1 * h2) ^ 2 = h1 ^ 2 * h2 ^ 2 := by ring
      _ ≤ (L1 * x1) * (L2 * x2) := Nat.mul_le_mul a1 a2
      _ = (L1 * x2) * (L2 * x1) := by ring
  have h4 : ∀ p q : ℕ, 4 * (p * q) ≤ (p + q) ^ 2 := by
    intro p q
    have h : (4 : ℤ) * ((p : ℤ) * (q : ℤ)) ≤ ((p : ℤ) + (q : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]
    exact_mod_cast h
  have hk : 2 * (h1 * h2) ≤ L1 * x2 + L2 * x1 := by
    by_contra hc
    have hc' : L1 * x2 + L2 * x1 < 2 * (h1 * h2) := Nat.lt_of_not_ge hc
    have h5 : (L1 * x2 + L2 * x1) ^ 2 < (2 * (h1 * h2)) ^ 2 :=
      Nat.pow_lt_pow_left hc' (by norm_num)
    have e : (2 * (h1 * h2)) ^ 2 = 4 * (h1 * h2) ^ 2 := by ring
    have h6 := h4 (L1 * x2) (L2 * x1)
    first
      | omega
      | linarith
      | nlinarith [h5, e, h6, hpq]
  first
    | nlinarith [a1, a2, hk]
    | (calc (h1 + h2) ^ 2 = h1 ^ 2 + 2 * (h1 * h2) + h2 ^ 2 := by ring
        _ ≤ L1 * x1 + (L1 * x2 + L2 * x1) + L2 * x2 := by omega
        _ = (L1 + L2) * (x1 + x2) := by ring)

theorem H_sub_right {n : ℕ} (A B B1 B2 : Finset (Fin n → Bool)) (hsub : B ⊆ B1 ∪ B2) :
    (H A B).card ≤ (H A B1).card + (H A B2).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨⟨ha, hb⟩, hc⟩ := (mem_H A B p).mp hp
  rcases Finset.mem_union.mp (hsub hb) with h | h
  · exact Finset.mem_union_left _ ((mem_H A B1 p).mpr ⟨⟨ha, h⟩, hc⟩)
  · exact Finset.mem_union_right _ ((mem_H A B2 p).mpr ⟨⟨ha, h⟩, hc⟩)

theorem H_sub_left {n : ℕ} (A A1 A2 B : Finset (Fin n → Bool)) (hsub : A ⊆ A1 ∪ A2) :
    (H A B).card ≤ (H A1 B).card + (H A2 B).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨⟨ha, hb⟩, hc⟩ := (mem_H A B p).mp hp
  rcases Finset.mem_union.mp (hsub ha) with h | h
  · exact Finset.mem_union_left _ ((mem_H A1 B p).mpr ⟨⟨h, hb⟩, hc⟩)
  · exact Finset.mem_union_right _ ((mem_H A2 B p).mpr ⟨⟨h, hb⟩, hc⟩)

theorem split_right {n : ℕ} (A B B1 B2 : Finset (Fin n → Bool)) (L1 L2 : ℕ)
    (hsub : B ⊆ B1 ∪ B2) (hcard : B1.card + B2.card ≤ B.card)
    (h1 : (H A B1).card ^ 2 ≤ L1 * (A.card * B1.card))
    (h2 : (H A B2).card ^ 2 ≤ L2 * (A.card * B2.card)) :
    (H A B).card ^ 2 ≤ (L1 + L2) * (A.card * B.card) := by
  calc (H A B).card ^ 2 ≤ ((H A B1).card + (H A B2).card) ^ 2 :=
        Nat.pow_le_pow_left (H_sub_right A B B1 B2 hsub) 2
    _ ≤ (L1 + L2) * (A.card * B1.card + A.card * B2.card) := cs _ _ _ _ _ _ h1 h2
    _ = (L1 + L2) * (A.card * (B1.card + B2.card)) := by ring
    _ ≤ (L1 + L2) * (A.card * B.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)

theorem split_left {n : ℕ} (A B A1 A2 : Finset (Fin n → Bool)) (L1 L2 : ℕ)
    (hsub : A ⊆ A1 ∪ A2) (hcard : A1.card + A2.card ≤ A.card)
    (h1 : (H A1 B).card ^ 2 ≤ L1 * (A1.card * B.card))
    (h2 : (H A2 B).card ^ 2 ≤ L2 * (A2.card * B.card)) :
    (H A B).card ^ 2 ≤ (L1 + L2) * (A.card * B.card) := by
  calc (H A B).card ^ 2 ≤ ((H A1 B).card + (H A2 B).card) ^ 2 :=
        Nat.pow_le_pow_left (H_sub_left A A1 A2 B hsub) 2
    _ ≤ (L1 + L2) * (A1.card * B.card + A2.card * B.card) := cs _ _ _ _ _ _ h1 h2
    _ = (L1 + L2) * ((A1.card + A2.card) * B.card) := by ring
    _ ≤ (L1 + L2) * (A.card * B.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)

theorem filter_split {α : Type} [DecidableEq α] (B : Finset α) (P : α → Prop) [DecidablePred P] :
    B ⊆ B.filter P ∪ B.filter (fun y => ¬ P y) ∧
      (B.filter P).card + (B.filter (fun y => ¬ P y)).card ≤ B.card := by
  constructor
  · intro y hy
    by_cases h : P y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
  · exact (Finset.card_filter_add_card_filter_not (s := B) P).le

theorem lit_ne (b u w : Bool) (h1 : (if b then u else !u) = true)
    (h2 : (if b then w else !w) = false) : u ≠ w := by
  revert h1 h2
  cases b <;> cases u <;> cases w <;> first | decide | simp

theorem and_true_l (a b : Bool) (h : (a && b) = true) : a = true := by
  revert h; cases a <;> cases b <;> first | decide | simp

theorem and_true_r (a b : Bool) (h : (a && b) = true) : b = true := by
  revert h; cases a <;> cases b <;> first | decide | simp

theorem and_false_r (a b : Bool) (h : (a && b) = false) (ha : ¬ a = false) : b = false := by
  revert h ha; cases a <;> cases b <;> first | decide | simp

theorem or_false_l (a b : Bool) (h : (a || b) = false) : a = false := by
  revert h; cases a <;> cases b <;> first | decide | simp

theorem or_false_r (a b : Bool) (h : (a || b) = false) : b = false := by
  revert h; cases a <;> cases b <;> first | decide | simp

theorem or_true_r (a b : Bool) (h : (a || b) = true) (ha : ¬ a = true) : b = true := by
  revert h ha; cases a <;> cases b <;> first | decide | simp

theorem eval_lit {n : ℕ} (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (DMFormula.lit i b).eval x = (if b then x i else !x i) := by
  first | rfl | simp [DMFormula.eval]

theorem eval_and {n : ℕ} (φ ψ : DMFormula n) (x : Fin n → Bool) :
    (DMFormula.and φ ψ).eval x = (φ.eval x && ψ.eval x) := by
  first | rfl | simp [DMFormula.eval]

theorem eval_or {n : ℕ} (φ ψ : DMFormula n) (x : Fin n → Bool) :
    (DMFormula.or φ ψ).eval x = (φ.eval x || ψ.eval x) := by
  first | rfl | simp [DMFormula.eval]

theorem leaves_lit {n : ℕ} (i : Fin n) (b : Bool) : (DMFormula.lit i b).leaves = 1 := by
  first | rfl | simp [DMFormula.leaves]

theorem leaves_and {n : ℕ} (φ ψ : DMFormula n) :
    (DMFormula.and φ ψ).leaves = φ.leaves + ψ.leaves := by
  first | rfl | simp [DMFormula.leaves]

theorem leaves_or {n : ℕ} (φ ψ : DMFormula n) :
    (DMFormula.or φ ψ).leaves = φ.leaves + ψ.leaves := by
  first | rfl | simp [DMFormula.leaves]

theorem khr {n : ℕ} (φ : DMFormula n) : ∀ (A B : Finset (Fin n → Bool)),
    (∀ x ∈ A, φ.eval x = true) → (∀ y ∈ B, φ.eval y = false) →
    (H A B).card ^ 2 ≤ φ.leaves * (A.card * B.card) := by
  induction φ with
  | lit i b =>
    intro A B hA hB
    have key : ∀ p ∈ H A B, (∀ k, p.1 k ≠ p.2 k → k = i) ∧ p.1 i ≠ p.2 i := by
      intro p hp
      obtain ⟨⟨ha, hb⟩, hc⟩ := (mem_H A B p).mp hp
      have e1 := hA _ ha
      have e2 := hB _ hb
      rw [eval_lit] at e1 e2
      have hne : p.1 i ≠ p.2 i := lit_ne b (p.1 i) (p.2 i) e1 e2
      exact ⟨only_diff p.1 p.2 i hc hne, hne⟩
    have hEA : (H A B).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        have hp' := (mem_H A B p).mp (Finset.mem_coe.mp hp)
        rw [Finset.mem_coe]
        exact hp'.1.1
      · intro p hp q hq hpq
        obtain ⟨h1, h2⟩ := key p (Finset.mem_coe.mp hp)
        obtain ⟨h1', h2'⟩ := key q (Finset.mem_coe.mp hq)
        have : p.2 = q.2 := by
          apply eq_of_diff p.2 q.2 p.1 i
          · intro k hk; exact h1 k (Ne.symm hk)
          · exact Ne.symm h2
          · intro k hk; rw [hpq] at hk; exact h1' k (Ne.symm hk)
          · rw [hpq]; exact Ne.symm h2'
        exact Prod.ext hpq this
    have hEB : (H A B).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp
        have hp' := (mem_H A B p).mp (Finset.mem_coe.mp hp)
        rw [Finset.mem_coe]
        exact hp'.1.2
      · intro p hp q hq hpq
        obtain ⟨h1, h2⟩ := key p (Finset.mem_coe.mp hp)
        obtain ⟨h1', h2'⟩ := key q (Finset.mem_coe.mp hq)
        have : p.1 = q.1 := by
          apply eq_of_diff p.1 q.1 p.2 i h1 h2
          · intro k hk; rw [hpq] at hk; exact h1' k hk
          · rw [hpq]; exact h2'
        exact Prod.ext this hpq
    calc (H A B).card ^ 2 = (H A B).card * (H A B).card := sq _
      _ ≤ A.card * B.card := Nat.mul_le_mul hEA hEB
      _ = (DMFormula.lit i b).leaves * (A.card * B.card) := by rw [leaves_lit, one_mul]
  | and φ ψ ihφ ihψ =>
    intro A B hA hB
    have hA1 : ∀ x ∈ A, φ.eval x = true := by
      intro x hx
      have h := hA x hx
      rw [eval_and] at h
      exact and_true_l _ _ h
    have hA2 : ∀ x ∈ A, ψ.eval x = true := by
      intro x hx
      have h := hA x hx
      rw [eval_and] at h
      exact and_true_r _ _ h
    have hB2 : ∀ y ∈ B.filter (fun y => ¬ φ.eval y = false), ψ.eval y = false := by
      intro y hy
      have h := hB y (Finset.mem_filter.mp hy).1
      rw [eval_and] at h
      exact and_false_r _ _ h (Finset.mem_filter.mp hy).2
    have hs := filter_split B (fun y => φ.eval y = false)
    have r1 := ihφ A (B.filter (fun y => φ.eval y = false)) hA1
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have r2 := ihψ A (B.filter (fun y => ¬ φ.eval y = false)) hA2 hB2
    have r := split_right A B _ _ φ.leaves ψ.leaves hs.1 hs.2 r1 r2
    rw [leaves_and]
    exact r
  | or φ ψ ihφ ihψ =>
    intro A B hA hB
    have hB1 : ∀ y ∈ B, φ.eval y = false := by
      intro y hy
      have h := hB y hy
      rw [eval_or] at h
      exact or_false_l _ _ h
    have hB2 : ∀ y ∈ B, ψ.eval y = false := by
      intro y hy
      have h := hB y hy
      rw [eval_or] at h
      exact or_false_r _ _ h
    have hA2 : ∀ x ∈ A.filter (fun x => ¬ φ.eval x = true), ψ.eval x = true := by
      intro x hx
      have h := hA x (Finset.mem_filter.mp hx).1
      rw [eval_or] at h
      exact or_true_r _ _ h (Finset.mem_filter.mp hx).2
    have hs := filter_split A (fun x => φ.eval x = true)
    have r1 := ihφ (A.filter (fun x => φ.eval x = true)) B
      (fun x hx => (Finset.mem_filter.mp hx).2) hB1
    have r2 := ihψ (A.filter (fun x => ¬ φ.eval x = true)) B hA2 hB2
    have r := split_left A B _ _ φ.leaves ψ.leaves hs.1 hs.2 r1 r2
    rw [leaves_or]
    exact r

/-! Section Deg: the degree form. -/

theorem H_card_left {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (H A B).card = ∑ x ∈ A, (B.filter (fun y : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1)).card := by
  unfold H
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  first
    | (rw [Finset.card_filter])
    | (rw [Finset.card_filter]; rfl)
    | simp [Finset.card_filter]

theorem H_card_right {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (H A B).card = ∑ y ∈ B, (A.filter (fun x : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1)).card := by
  unfold H
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  first
    | (rw [Finset.card_filter])
    | (rw [Finset.card_filter]; rfl)
    | simp [Finset.card_filter]

theorem H_ge_left {n : ℕ} (A B : Finset (Fin n → Bool)) (d : ℕ)
    (h : ∀ x ∈ A, d ≤ (B.filter (fun y : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1)).card) :
    d * A.card ≤ (H A B).card := by
  rw [H_card_left]
  calc d * A.card = ∑ _x ∈ A, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

theorem H_ge_right {n : ℕ} (A B : Finset (Fin n → Bool)) (d : ℕ)
    (h : ∀ y ∈ B, d ≤ (A.filter (fun x : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1)).card) :
    d * B.card ≤ (H A B).card := by
  rw [H_card_right]
  calc d * B.card = ∑ _y ∈ B, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

theorem arith_fin (d1 d2 a b h L : ℕ) (h1 : d1 * a ≤ h) (h2 : d2 * b ≤ h)
    (hk : h ^ 2 ≤ L * (a * b)) (ha : 0 < a) (hb : 0 < b) : d1 * d2 ≤ L := by
  have h3 : (d1 * d2) * (a * b) ≤ L * (a * b) := by
    calc (d1 * d2) * (a * b) = (d1 * a) * (d2 * b) := by ring
      _ ≤ h * h := Nat.mul_le_mul h1 h2
      _ = h ^ 2 := (sq h).symm
      _ ≤ L * (a * b) := hk
  exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos ha hb)

theorem diff_off {n : ℕ} (x : Fin n → Bool) (e : Fin n) (h : x e = true) :
    (Finset.univ.filter (fun i : Fin n => x i ≠ Function.update x e false i)).card = 1 := by
  have hs : Finset.univ.filter (fun i : Fin n => x i ≠ Function.update x e false i) = {e} := by
    ext w
    by_cases hw : w = e
    · subst hw; simp [Function.update_apply, h]
    · simp [Function.update_apply, hw]
  rw [hs, Finset.card_singleton]

theorem diff_on {n : ℕ} (y : Fin n → Bool) (e : Fin n) (h : y e = false) :
    (Finset.univ.filter (fun i : Fin n => Function.update y e true i ≠ y i)).card = 1 := by
  have hs : Finset.univ.filter (fun i : Fin n => Function.update y e true i ≠ y i) = {e} := by
    ext w
    by_cases hw : w = e
    · subst hw; simp [Function.update_apply, h]
    · simp [Function.update_apply, hw]
  rw [hs, Finset.card_singleton]

theorem card_off {n : ℕ} (x : Fin n → Bool) (e : Fin n) (he : x e = true) :
    (Finset.univ.filter (fun w : Fin n => Function.update x e false w = true)).card + 1 =
      (Finset.univ.filter (fun w : Fin n => x w = true)).card := by
  have hs : Finset.univ.filter (fun w : Fin n => Function.update x e false w = true) =
      (Finset.univ.filter (fun w : Fin n => x w = true)).erase e := by
    ext w
    by_cases hw : w = e
    · subst hw; simp [Function.update_apply]
    · simp [Function.update_apply, hw]
  rw [hs]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)

theorem card_on {n : ℕ} (y : Fin n → Bool) (e : Fin n) (he : y e = false) :
    (Finset.univ.filter (fun w : Fin n => Function.update y e true w = true)).card =
      (Finset.univ.filter (fun w : Fin n => y w = true)).card + 1 := by
  have hs : Finset.univ.filter (fun w : Fin n => Function.update y e true w = true) =
      insert e (Finset.univ.filter (fun w : Fin n => y w = true)) := by
    ext w
    by_cases hw : w = e
    · subst hw; simp [Function.update_apply]
    · simp [Function.update_apply, hw]
  have hnm : e ∉ Finset.univ.filter (fun w : Fin n => y w = true) := by
    intro hm
    have h2 := (Finset.mem_filter.mp hm).2
    rw [he] at h2
    exact Bool.false_ne_true h2
  rw [hs]
  exact Finset.card_insert_of_notMem hnm

def Lay {n : ℕ} (W : Finset (Fin n)) (m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x : Fin n → Bool =>
    (∀ e ∈ W, x e = false) ∧ (Finset.univ.filter (fun e : Fin n => x e = true)).card = m)

theorem mem_Lay {n : ℕ} (W : Finset (Fin n)) (m : ℕ) (x : Fin n → Bool) :
    x ∈ Lay W m ↔ (∀ e ∈ W, x e = false) ∧
      (Finset.univ.filter (fun e : Fin n => x e = true)).card = m := by
  unfold Lay
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem deg_left {n : ℕ} (W : Finset (Fin n)) (l : ℕ) (x : Fin n → Bool)
    (hx : x ∈ Lay W (l + 1)) :
    l + 1 ≤ ((Lay W l).filter (fun y : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1)).card := by
  obtain ⟨hz, hw⟩ := (mem_Lay W (l + 1) x).mp hx
  have hmap : ∀ e ∈ Finset.univ.filter (fun e : Fin n => x e = true),
      Function.update x e false ∈ (Lay W l).filter (fun y : Fin n → Bool =>
        (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1) := by
    intro e he
    have he' : x e = true := (Finset.mem_filter.mp he).2
    rw [Finset.mem_filter, mem_Lay]
    refine ⟨⟨?_, ?_⟩, diff_off x e he'⟩
    · intro w hwW
      rw [Function.update_apply]
      by_cases h : w = e
      · rw [if_pos h]
      · rw [if_neg h]; exact hz w hwW
    · have h0 := card_off x e he'
      omega
  have hinj : ∀ e ∈ Finset.univ.filter (fun e : Fin n => x e = true),
      ∀ e' ∈ Finset.univ.filter (fun e : Fin n => x e = true),
      Function.update x e false = Function.update x e' false → e = e' := by
    intro e he e' _ heq
    have h1 : x e = true := (Finset.mem_filter.mp he).2
    by_contra hne
    have h2 := congrFun heq e
    first
      | (rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hne] at h2
         rw [h1] at h2
         exact Bool.false_ne_true h2)
      | (simp [Function.update_apply, hne, h1] at h2)
  calc l + 1 = (Finset.univ.filter (fun e : Fin n => x e = true)).card := hw.symm
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn (fun e : Fin n => Function.update x e false) ?_ ?_
      · intro e he
        exact hmap e (Finset.mem_coe.mp he)
      · intro e he e' he' heq
        exact hinj e (Finset.mem_coe.mp he) e' (Finset.mem_coe.mp he') heq

theorem deg_right {n : ℕ} (W : Finset (Fin n)) (l : ℕ) (y : Fin n → Bool)
    (hy : y ∈ Lay W l) :
    n - W.card - l ≤ ((Lay W (l + 1)).filter (fun x : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1)).card := by
  obtain ⟨hz, hw⟩ := (mem_Lay W l y).mp hy
  have hZ : n ≤ W.card + l +
      (Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false)).card := by
    have hcov : (Finset.univ : Finset (Fin n)) ⊆ W ∪
        (Finset.univ.filter (fun e : Fin n => y e = true) ∪
          Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false)) := by
      intro e _
      by_cases h1 : e ∈ W
      · exact Finset.mem_union_left _ h1
      · apply Finset.mem_union_right
        by_cases h2 : y e = true
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        · have h2' : y e = false := by
            revert h2; cases y e <;> simp
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2'⟩)
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le W
      (Finset.univ.filter (fun e : Fin n => y e = true) ∪
        Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false))
    have h3 := Finset.card_union_le (Finset.univ.filter (fun e : Fin n => y e = true))
      (Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false))
    first
      | rw [Finset.card_fin] at h1
      | rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hmap : ∀ e ∈ Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false),
      Function.update y e true ∈ (Lay W (l + 1)).filter (fun x : Fin n → Bool =>
        (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = 1) := by
    intro e he
    obtain ⟨heW, hey⟩ := (Finset.mem_filter.mp he).2
    rw [Finset.mem_filter, mem_Lay]
    refine ⟨⟨?_, ?_⟩, diff_on y e hey⟩
    · intro w hwW
      rw [Function.update_apply]
      by_cases h : w = e
      · rw [h] at hwW
        exact absurd hwW heW
      · rw [if_neg h]; exact hz w hwW
    · rw [card_on y e hey, hw]
  have hinj : ∀ e ∈ Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false),
      ∀ e' ∈ Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false),
      Function.update y e true = Function.update y e' true → e = e' := by
    intro e he e' _ heq
    have h1 : y e = false := (Finset.mem_filter.mp he).2.2
    by_contra hne
    have h2 := congrFun heq e
    first
      | (rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hne] at h2
         rw [h1] at h2
         exact Bool.false_ne_true h2.symm)
      | (simp [Function.update_apply, hne, h1] at h2)
  calc n - W.card - l ≤ (Finset.univ.filter (fun e : Fin n => e ∉ W ∧ y e = false)).card := by
        omega
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn (fun e : Fin n => Function.update y e true) ?_ ?_
      · intro e he
        exact hmap e (Finset.mem_coe.mp he)
      · intro e he e' he' heq
        exact hinj e (Finset.mem_coe.mp he) e' (Finset.mem_coe.mp he') heq

theorem lay_nonempty {n : ℕ} (W : Finset (Fin n)) (m : ℕ) (h : m + W.card ≤ n) :
    (Lay W m).Nonempty := by
  have hcov : (Finset.univ : Finset (Fin n)) ⊆
      W ∪ Finset.univ.filter (fun e : Fin n => e ∉ W) := by
    intro e _
    by_cases h1 : e ∈ W
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le W (Finset.univ.filter (fun e : Fin n => e ∉ W))
  first
    | rw [Finset.card_fin] at h1
    | rw [Finset.card_univ, Fintype.card_fin] at h1
  have hc : m ≤ (Finset.univ.filter (fun e : Fin n => e ∉ W)).card := by omega
  obtain ⟨t, ht, hct⟩ := Finset.exists_subset_card_eq hc
  refine ⟨fun e => decide (e ∈ t), (mem_Lay W m _).mpr ⟨?_, ?_⟩⟩
  · intro e he
    have hne : e ∉ t := fun h' => (Finset.mem_filter.mp (ht h')).2 he
    exact decide_eq_false hne
  · have hs : Finset.univ.filter (fun e : Fin n => decide (e ∈ t) = true) = t := by
      ext e; simp
    show (Finset.univ.filter (fun e : Fin n => decide (e ∈ t) = true)).card = m
    rw [hs, hct]

theorem band_floor {n : ℕ} (W : Finset (Fin n)) (l : ℕ) (φ : DMFormula n)
    (hroom : l + 1 + W.card ≤ n)
    (htrue : ∀ x ∈ Lay W (l + 1), φ.eval x = true)
    (hfalse : ∀ y ∈ Lay W l, φ.eval y = false) :
    (l + 1) * (n - W.card - l) ≤ φ.leaves := by
  have hk := khr φ (Lay W (l + 1)) (Lay W l) htrue hfalse
  have h1 := H_ge_left (Lay W (l + 1)) (Lay W l) (l + 1) (fun x hx => deg_left W l x hx)
  have h2 := H_ge_right (Lay W (l + 1)) (Lay W l) (n - W.card - l)
    (fun y hy => deg_right W l y hy)
  have hA : 0 < (Lay W (l + 1)).card := Finset.card_pos.mpr (lay_nonempty W (l + 1) hroom)
  have hB : 0 < (Lay W l).card := Finset.card_pos.mpr (lay_nonempty W l (by omega))
  exact arith_fin _ _ _ _ _ _ h1 h2 hk hA hB

/-! Section Graph: the edges inside the three classes mod 3. -/

def tr (j : ℕ) : ℕ := j * (j - 1) / 2

theorem tr_eq (j : ℕ) : tr j = j.choose 2 := (Nat.choose_two_right j).symm

theorem tr_succ (j : ℕ) : tr (j + 1) = tr j + j := by
  rw [tr_eq, tr_eq, Nat.choose_succ_succ', Nat.choose_one_right]; ring

theorem tr_mono {a b : ℕ} (h : a ≤ b) : tr a ≤ tr b := by
  rw [tr_eq, tr_eq]; exact Nat.choose_le_choose 2 h

theorem enc_lt {i j b : ℕ} (h : i < j) (hj : j < b) : tr j + i < tr b := by
  have := tr_mono (show j + 1 ≤ b by omega)
  rw [tr_succ] at this; omega

theorem getD_ofFn {m : ℕ} (f : Fin m → Bool) (i : ℕ) (h : i < m) :
    (List.ofFn f).getD i false = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def encT (q : Sigma (fun _ : ℕ => ℕ)) : ℕ := q.1 * (q.1 - 1) / 2 + (3 * q.2 + q.1 % 3)

def Wn (v : ℕ) : Finset ℕ :=
  ((Finset.range v).sigma (fun j : ℕ => Finset.range (j / 3))).image encT

def Wset (v : ℕ) : Finset (Fin (v * (v - 1) / 2)) :=
  Finset.univ.filter (fun p : Fin (v * (v - 1) / 2) => (p : ℕ) ∈ Wn v)

theorem mem_Wset (v : ℕ) (p : Fin (v * (v - 1) / 2)) : p ∈ Wset v ↔ (p : ℕ) ∈ Wn v := by
  unfold Wset
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_Wn (a b v : ℕ) (hab : a < b) (hb : b < v) (hm : a % 3 = b % 3) :
    b * (b - 1) / 2 + a ∈ Wn v := by
  have ht : a / 3 < b / 3 := by omega
  have he : encT ⟨b, a / 3⟩ = b * (b - 1) / 2 + a := by
    show b * (b - 1) / 2 + (3 * (a / 3) + b % 3) = b * (b - 1) / 2 + a
    omega
  rw [← he]
  unfold Wn
  exact Finset.mem_image_of_mem encT
    (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hb, Finset.mem_range.mpr ht⟩)

theorem sum_third (v : ℕ) : 6 * (∑ j ∈ Finset.range v, j / 3) ≤ v * (v - 1) := by
  induction v with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => rfl
      | succ k =>
        first
          | (show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1); ring)
          | (simp only [Nat.add_sub_cancel]; ring)
          | (simp; ring)
    rw [h1]
    omega

theorem Wset_card (v : ℕ) : 6 * (Wset v).card ≤ v * (v - 1) := by
  have h1 : ((Wset v).image (fun p : Fin (v * (v - 1) / 2) => (p : ℕ))).card = (Wset v).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hsub : (Wset v).image (fun p : Fin (v * (v - 1) / 2) => (p : ℕ)) ⊆ Wn v := by
    intro m hm
    obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hm
    rw [← hpm]
    exact (mem_Wset v p).mp hp
  have h2 := Finset.card_le_card hsub
  have h3 : (Wn v).card ≤
      ((Finset.range v).sigma (fun j : ℕ => Finset.range (j / 3))).card := by
    unfold Wn
    exact Finset.card_image_le
  have h4 : ((Finset.range v).sigma (fun j : ℕ => Finset.range (j / 3))).card =
      ∑ j ∈ Finset.range v, j / 3 := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun j _ => Finset.card_range _)
  have h5 := sum_third v
  omega

theorem no_clique (v : ℕ) (x : Fin (v * (v - 1) / 2) → Bool)
    (hz : ∀ e ∈ Wset v, x e = false) (k : ℕ) (hk : 4 ≤ k) :
    ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  rintro ⟨S, hS, h⟩
  have core : ∀ a b : Fin v, a ∈ S → b ∈ S → (a : ℕ) < (b : ℕ) →
      (a : ℕ) % 3 = (b : ℕ) % 3 → False := by
    intro a b ha hb hlt hm
    have hidx : (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) < v * (v - 1) / 2 := enc_lt hlt b.2
    have h3 := h a ha b hb hlt
    rw [getD_ofFn x _ hidx] at h3
    have hW : (⟨(b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ), hidx⟩ : Fin (v * (v - 1) / 2)) ∈ Wset v :=
      (mem_Wset v _).mpr (mem_Wn (a : ℕ) (b : ℕ) v hlt b.2 hm)
    rw [hz _ hW] at h3
    exact Bool.false_ne_true h3
  have hc : (Finset.range 3).card < S.card := by
    rw [Finset.card_range]; omega
  obtain ⟨a, ha, b, hb, hab, hmod⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun i : Fin v => (i : ℕ) % 3)
    (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hne : (a : ℕ) ≠ (b : ℕ) := fun e => hab (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact core a b ha hb hlt hmod
  · exact core b a hb ha hlt hmod.symm

theorem band_hi (c l : ℕ) (Q : Prop) (h : l < c) :
    (if c < l then False else if l < c then True else Q) := by
  have h1 : ¬ c < l := by omega
  first
    | (rw [if_neg h1, if_pos h]; trivial)
    | simp [h1, h]

theorem band_mid (c l : ℕ) (Q : Prop) (hc : c = l) :
    (if c < l then False else if l < c then True else Q) ↔ Q := by
  have h1 : ¬ c < l := by omega
  have h2 : ¬ l < c := by omega
  first
    | rw [if_neg h1, if_neg h2]
    | simp only [if_neg h1, if_neg h2]
    | simp [h1, h2]

theorem final_arith (N w l s L : ℕ) (hl : l = N / 2) (hw : 3 * w ≤ N)
    (hfl : (l + 1) * (N - w - l) ≤ L) (hLs : L ≤ s) : N ^ 2 ≤ 12 * s := by
  have h6 : N ≤ 6 * (N - w - l) := by omega
  have h2 : N ≤ 2 * (l + 1) := by omega
  calc N ^ 2 = N * N := sq N
    _ ≤ (2 * (l + 1)) * (6 * (N - w - l)) := Nat.mul_le_mul h2 h6
    _ = 12 * ((l + 1) * (N - w - l)) := by ring
    _ ≤ 12 * s := Nat.mul_le_mul_left _ (le_trans hfl hLs)

end PEqualNP.Outside.L_meta_171563_aux

open PEqualNP.Outside.L_meta_171563_aux in
theorem PEqualNP.Outside.L_meta_171563 : ∀ (v s : ℕ), 64 ≤ v →
  PEqualNP.MetaComplexity.HasLeafSize (v * (v - 1) / 2) (fun x : Fin (v * (v - 1) / 2) → Bool => decide (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < (v * (v - 1) / 2 / 2) then False else if (v * (v - 1) / 2 / 2) < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = (v / 16) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) s →
  (v * (v - 1) / 2) ^ 2 ≤ 12 * s := by
  intro v s hv h
  obtain ⟨φ, hl, hφ⟩ := h
  have hW := Wset_card v
  have hbig : 64 * 63 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega)
  have hk4 : 4 ≤ v / 16 := by omega
  have htrue : ∀ x ∈ Lay (Wset v) (v * (v - 1) / 2 / 2 + 1), φ.eval x = true := by
    intro x hx
    obtain ⟨_, hw⟩ := (mem_Lay _ _ x).mp hx
    have hlt : v * (v - 1) / 2 / 2 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card := by
      rw [hw]; omega
    refine (hφ x).trans ?_
    exact decide_eq_true (band_hi _ _ _ hlt)
  have hfalse : ∀ y ∈ Lay (Wset v) (v * (v - 1) / 2 / 2), φ.eval y = false := by
    intro y hy
    obtain ⟨hz, hw⟩ := (mem_Lay _ _ y).mp hy
    refine (hφ y).trans ?_
    refine decide_eq_false ?_
    intro hb
    exact no_clique v y hz (v / 16) hk4 ((band_mid _ _ _ hw).mp hb)
  have hfl := band_floor (Wset v) (v * (v - 1) / 2 / 2) φ (by omega) htrue hfalse
  exact final_arith (v * (v - 1) / 2) (Wset v).card (v * (v - 1) / 2 / 2) s φ.leaves rfl
    (by omega) hfl hl
