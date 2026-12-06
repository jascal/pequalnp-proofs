import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Push
import PEqualNP.Defs

open Finset Classical

namespace PEqualNP.Outside.L_meta_171527

structure Sys (n : ℕ) where
  adj : Fin n → Fin n → Prop
  Ind : Finset (Fin n) → Prop
  P : Finset (Fin n) → Fin n → Fin n → Prop
  symm : ∀ a b, adj a b → adj b a
  irr : ∀ a, ¬ adj a a
  c4 : ∀ a b c d, a ≠ c → b ≠ d → ¬ (adj a b ∧ adj b c ∧ adj c d ∧ adj d a)
  ind : ∀ I : Finset (Fin n), (∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) → Ind I
  padj : ∀ I u v, P I u v → adj u v
  f1 : ∀ I u v, Ind I → adj u v → (P I u v ↔ ¬ P I v u)
  f2 : ∀ I u v, Ind I → adj u v → u ∈ I → P I u v
  deg : ∀ v, (univ.filter (fun u => adj v u)).card ≤ 3

variable {n : ℕ} (S : Sys n)

theorem Sys.ne {a b : Fin n} (h : S.adj a b) : a ≠ b := by
  rintro rfl; exact S.irr _ h

theorem Sys.mid {v x y w : Fin n} (hx : S.adj v x) (hw : S.adj v w) (hxy : S.adj x y)
    (hyw : S.adj y w) (hne : x ≠ w) (hy : S.adj v y) : False :=
  S.c4 v x y w (S.ne hy) hne ⟨hx, hxy, hyw, S.symm _ _ hw⟩

theorem Sys.four {v a b c d : Fin n} (ha : S.adj v a) (hb : S.adj v b) (hc : S.adj v c)
    (hd : S.adj v d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : False := by
  have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ univ.filter (fun u => S.adj v u) := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rw [mem_filter]
    rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨mem_univ _, by assumption⟩
  have hc4 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using hcd
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  have h1 := card_le_card hsub
  have h2 := S.deg v
  omega

theorem Sys.ind1 (x : Fin n) : S.Ind {x} :=
  S.ind _ (by
    intro a ha b hb
    rw [mem_singleton] at ha hb
    subst ha; subst hb; exact S.irr _)

theorem Sys.ind2 {x y : Fin n} (h : ¬ S.adj x y) : S.Ind {x, y} :=
  S.ind _ (by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact S.irr _
    · exact h
    · exact fun h' => h (S.symm _ _ h')
    · exact S.irr _)

theorem Sys.ind3 {x y z : Fin n} (hxy : ¬ S.adj x y) (hxz : ¬ S.adj x z) (hyz : ¬ S.adj y z) :
    S.Ind {x, y, z} :=
  S.ind _ (by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact S.irr _
    · exact hxy
    · exact hxz
    · exact fun h' => hxy (S.symm _ _ h')
    · exact S.irr _
    · exact hyz
    · exact fun h' => hxz (S.symm _ _ h')
    · exact fun h' => hyz (S.symm _ _ h')
    · exact S.irr _)

def Sys.PC (v u : Fin n) : Prop :=
  S.adj v u ∧ ∃ q, q ≠ u ∧ S.adj v q ∧ ∀ I, S.Ind I → S.P I q v → S.P I u v

def Sys.SumT (v a b z : Fin n) : Prop :=
  S.adj v a ∧ S.adj v b ∧ S.adj v z ∧ S.adj a b ∧ z ≠ a ∧ z ≠ b ∧
    ∀ I, S.Ind I → (S.P I a v → S.P I z v) ∧ (S.P I b v → S.P I z v) ∧ ¬ (S.P I a v ∧ S.P I b v)

def Sys.SM (v u : Fin n) : Prop := ∃ b z, S.SumT v u b z

def Sys.SyncT (v p q : Fin n) : Prop :=
  S.adj v p ∧ S.adj v q ∧ p ≠ q ∧ ∀ I, S.Ind I → (S.P I p v ↔ S.P I q v)

def Sys.Rel (v : Fin n) : Prop :=
  ∃ c : Fin n → ℚ, (∃ u, S.adj v u ∧ c u ≠ 0) ∧
    ∀ I, S.Ind I → ∑ u, (if S.P I u v then c u else 0) = 0

theorem Sys.SumT.swap {v a b z : Fin n} (h : S.SumT v a b z) : S.SumT v b a z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h1, h3, S.symm _ _ h4, h6, h5, fun I hI =>
    ⟨(h7 I hI).2.1, (h7 I hI).1, fun hh => (h7 I hI).2.2 ⟨hh.2, hh.1⟩⟩⟩

theorem Sys.L1 {v u : Fin n} (h1 : S.PC v u) (h2 : S.PC u v) : False := by
  obtain ⟨hvu, q, hqu, hvq, hq⟩ := h1
  obtain ⟨huv, r, hrv, hur, hr⟩ := h2
  have hqr : ¬ S.adj q r := fun h =>
    S.c4 v q r u (Ne.symm hrv) hqu ⟨hvq, h, S.symm _ _ hur, huv⟩
  have hI := S.ind2 hqr
  have a1 : S.P {q, r} u v := hq _ hI (S.f2 _ q v hI (S.symm _ _ hvq) (by simp))
  have a2 : S.P {q, r} v u := hr _ hI (S.f2 _ r u hI (S.symm _ _ hur) (by simp))
  exact ((S.f1 _ u v hI huv).1 a1) a2

theorem Sys.L2 {v a b z b' z' : Fin n} (h1 : S.SumT v a b z) (h2 : S.SumT a v b' z') : False := by
  obtain ⟨hva, hvb, -, hab, -, -, hV⟩ := h1
  obtain ⟨hav, hab', -, hvb', -, -, hA⟩ := h2
  have e : b' = b := by
    by_contra hne
    exact S.c4 v b a b' (S.ne hva) (Ne.symm hne) ⟨hvb, S.symm _ _ hab, hab', S.symm _ _ hvb'⟩
  subst e
  have hI := S.ind1 b'
  have p1 : S.P {b'} b' v := S.f2 _ b' v hI (S.symm _ _ hvb) (by simp)
  have p2 : S.P {b'} b' a := S.f2 _ b' a hI (S.symm _ _ hab) (by simp)
  have n1 : ¬ S.P {b'} a v := fun h => (hV _ hI).2.2 ⟨h, p1⟩
  have n2 : ¬ S.P {b'} v a := fun h => (hA _ hI).2.2 ⟨h, p2⟩
  exact n1 ((S.f1 _ a v hI hav).2 n2)

theorem Sys.L4 {v u1 u2 : Fin n} (h1 : S.SM u1 v) (h2 : S.SM u2 v) : u1 = u2 := by
  by_contra hne
  obtain ⟨m1, z1, h1⟩ := h1
  obtain ⟨m2, z2, h2⟩ := h2
  have a1 : S.adj v u1 := S.symm _ _ h1.1
  have a2 : S.adj v u2 := S.symm _ _ h2.1
  have b1 : S.adj v m1 := h1.2.2.2.1
  have b2 : S.adj v m2 := h2.2.2.2.1
  have c1 : S.adj u1 m1 := h1.2.1
  have c2 : S.adj u2 m2 := h2.2.1
  by_cases e1 : m1 = u2
  · subst e1
    have e2 : m2 = u1 := by
      by_contra h
      exact S.mid (S.symm _ _ c1) c2 h1.1 b2 (Ne.symm h) h2.1
    subst e2
    exact S.L2 h1.swap h2.swap
  · by_cases e2 : m2 = u1
    · subst e2
      exact S.mid a2 b1 c2 c1 (Ne.symm e1) a1
    · by_cases e3 : m2 = m1
      · subst e3
        exact S.mid a1 a2 c1 (S.symm _ _ c2) hne b2
      · exact S.four a1 a2 b1 b2 hne (S.ne c1) (Ne.symm e2) (Ne.symm e1) (S.ne c2) (Ne.symm e3)

theorem Sys.sum_no_in {v a b z u : Fin n} (hv : S.SumT v a b z) (hu : S.SM u v) : False := by
  obtain ⟨m, z', h⟩ := hu
  have hvu : S.adj v u := S.symm _ _ h.1
  obtain ⟨hva, hvb, hvz, hab, hza, hzb, -⟩ := id hv
  by_cases ea : u = a
  · subst ea; exact S.L2 hv h
  by_cases eb : u = b
  · subst eb; exact S.L2 hv.swap h
  by_cases ez : u = z
  · subst ez
    have hzm : S.adj u m := h.2.1
    have hvm : S.adj v m := h.2.2.2.1
    by_cases ma : m = a
    · subst ma; exact S.mid hvz hvb hzm hab hzb hva
    by_cases mb : m = b
    · subst mb; exact S.mid hvz hva hzm (S.symm _ _ hab) hza hvb
    exact S.four hva hvb hvz hvm (S.ne hab) (Ne.symm hza) (Ne.symm ma) (Ne.symm hzb) (Ne.symm mb)
      (S.ne hzm)
  exact S.four hva hvb hvz hvu (S.ne hab) (Ne.symm hza) (Ne.symm ea) (Ne.symm hzb) (Ne.symm eb)
    (Ne.symm ez)

noncomputable def Sys.pcI (v u : Fin n) : ℚ := if S.PC v u then 1 else 0
noncomputable def Sys.aI (v u : Fin n) : ℚ := if S.adj v u then 1 else 0
noncomputable def Sys.smI (v u : Fin n) : ℚ := if S.SM v u then 1 else 0

noncomputable def Sys.A (v : Fin n) : ℚ :=
  (∑ u, S.pcI v u) - (1 / 2) * (∑ u, S.aI v u) + (1 / 4) * (∑ u, S.smI v u)
    - (1 / 4) * (∑ u, S.smI u v)

theorem Sys.pcI_nonneg (v u : Fin n) : 0 ≤ S.pcI v u := by
  unfold Sys.pcI; split_ifs <;> norm_num

theorem Sys.smI_nonneg (v u : Fin n) : 0 ≤ S.smI v u := by
  unfold Sys.smI; split_ifs <;> norm_num

theorem Sys.key (v u : Fin n) : S.pcI v u + S.pcI u v ≤ S.aI v u := by
  unfold Sys.pcI Sys.aI
  by_cases h1 : S.PC v u
  · by_cases h2 : S.PC u v
    · exact (S.L1 h1 h2).elim
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1.1]; norm_num
  · by_cases h2 : S.PC u v
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (S.symm _ _ h2.1)]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2]; split_ifs <;> norm_num

theorem Sys.sumA_le : ∑ v, S.A v ≤ 0 := by
  have e1 : ∑ v, ∑ u, S.smI u v = ∑ v, ∑ u, S.smI v u := by rw [Finset.sum_comm]
  have e2 : ∑ v, ∑ u, S.pcI u v = ∑ v, ∑ u, S.pcI v u := by rw [Finset.sum_comm]
  have h3 : ∑ v, ∑ u, (S.pcI v u + S.pcI u v) ≤ ∑ v, ∑ u, S.aI v u :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => S.key v u
  unfold Sys.A
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h3 ⊢
  linarith

theorem Sys.deg_le (v : Fin n) : ∑ u, S.aI v u ≤ 3 := by
  unfold Sys.aI
  rw [Finset.sum_boole]
  exact_mod_cast S.deg v

theorem Sys.si_le_one (v : Fin n) : ∑ u, S.smI u v ≤ 1 := by
  unfold Sys.smI
  rw [Finset.sum_boole]
  have h : (univ.filter (fun u => S.SM u v)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact S.L4 ha.2 hb.2
  exact_mod_cast h

theorem two_le_sum (F : Fin n → ℚ) (hF : ∀ u, 0 ≤ F u) (p q : Fin n) (hpq : p ≠ q) :
    F p + F q ≤ ∑ u, F u := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, q} : Finset (Fin n)))
    (fun u _ _ => hF u)
  rwa [Finset.sum_pair hpq] at h

theorem one_le_sum (F : Fin n → ℚ) (hF : ∀ u, 0 ≤ F u) (p : Fin n) : F p ≤ ∑ u, F u :=
  Finset.single_le_sum (fun u _ => hF u) (mem_univ p)

theorem Sys.A_sync {v p q : Fin n} (h : S.SyncT v p q) : 0 < S.A v := by
  obtain ⟨hp, hq, hpq, hs⟩ := h
  have c1 : S.PC v p := ⟨hp, q, Ne.symm hpq, hq, fun I hI hh => (hs I hI).2 hh⟩
  have c2 : S.PC v q := ⟨hq, p, hpq, hp, fun I hI hh => (hs I hI).1 hh⟩
  have t1 := two_le_sum (fun u => S.pcI v u) (S.pcI_nonneg v) p q hpq
  have v1 : S.pcI v p = 1 := by unfold Sys.pcI; rw [ite_eq_left c1]
  have v2 : S.pcI v q = 1 := by unfold Sys.pcI; rw [ite_eq_left c2]
  simp only [v1, v2] at t1
  have t2 := S.deg_le v
  have t3 : 0 ≤ ∑ u, S.smI v u := Finset.sum_nonneg fun u _ => S.smI_nonneg v u
  have t4 := S.si_le_one v
  unfold Sys.A
  linarith

theorem Sys.A_sum {v a b z : Fin n} (h : S.SumT v a b z) : 0 ≤ S.A v := by
  obtain ⟨hva, hvb, hvz, hab, hza, hzb, hs⟩ := id h
  have c1 : S.PC v z := ⟨hvz, a, Ne.symm hza, hva, fun I hI hh => (hs I hI).1 hh⟩
  have t1 := one_le_sum (fun u => S.pcI v u) (S.pcI_nonneg v) z
  have v1 : S.pcI v z = 1 := by unfold Sys.pcI; rw [ite_eq_left c1]
  simp only [v1] at t1
  have t2 := S.deg_le v
  have t3 := two_le_sum (fun u => S.smI v u) (S.smI_nonneg v) a b (S.ne hab)
  have v2 : S.smI v a = 1 := by unfold Sys.smI; rw [ite_eq_left ⟨b, z, h⟩]
  have v3 : S.smI v b = 1 := by unfold Sys.smI; rw [ite_eq_left ⟨a, z, h.swap⟩]
  simp only [v2, v3] at t3
  have t4 : ∑ u, S.smI u v = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    unfold Sys.smI
    rw [ite_eq_right (fun hu => S.sum_no_in h hu)]
  unfold Sys.A
  rw [t4]
  linarith

theorem Sys.A_iso {v : Fin n} (h : ∀ u, ¬ S.adj v u) : S.A v = 0 := by
  have e1 : ∑ u, S.pcI v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold Sys.pcI
    rw [ite_eq_right (fun hh => h u hh.1)]
  have e2 : ∑ u, S.aI v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold Sys.aI
    rw [ite_eq_right (h u)]
  have e3 : ∑ u, S.smI v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold Sys.smI
    rw [ite_eq_right (fun hh => by obtain ⟨b, z, hh⟩ := hh; exact h u hh.1)]
  have e4 : ∑ u, S.smI u v = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold Sys.smI
    rw [ite_eq_right (fun hh => by obtain ⟨b, z, hh⟩ := hh; exact h u (S.symm _ _ hh.1))]
  unfold Sys.A
  rw [e1, e2, e3, e4]; norm_num

theorem Sys.ending
    (hT : ∀ v, (∃ u, S.adj v u) → (∃ p q, S.SyncT v p q) ∨ (∃ a b z, S.SumT v a b z))
    (v0 u0 : Fin n) (h0 : S.adj v0 u0) : False := by
  have hnn : ∀ v, 0 ≤ S.A v := by
    intro v
    by_cases hv : ∃ u, S.adj v u
    · rcases hT v hv with ⟨p, q, h⟩ | ⟨a, b, z, h⟩
      · exact le_of_lt (S.A_sync h)
      · exact S.A_sum h
    · rw [S.A_iso (fun u hu => hv ⟨u, hu⟩)]
  have hsync : ∀ w p q, S.SyncT w p q → False := by
    intro w p q h
    have h1 := S.A_sync h
    have h2 : S.A w ≤ ∑ v, S.A v := Finset.single_le_sum (fun v _ => hnn v) (mem_univ w)
    have h3 := S.sumA_le
    linarith
  rcases hT v0 ⟨u0, h0⟩ with ⟨p, q, h⟩ | ⟨a, b, z, h⟩
  · exact hsync _ _ _ h
  · rcases hT a ⟨v0, S.symm _ _ h.1⟩ with ⟨p, q, h'⟩ | ⟨a', b', z', h'⟩
    · exact hsync _ _ _ h'
    · exact S.sum_no_in h' ⟨b, z, h⟩


theorem Sys.sumzero_case {v a b z : Fin n} (c : Fin n → ℚ) (hva : S.adj v a) (hvb : S.adj v b)
    (hvz : S.adj v z) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hrel : ∀ I, S.Ind I → (if S.P I a v then c a else 0) + (if S.P I b v then c b else 0)
      + (if S.P I z v then c z else 0) = 0)
    (h0 : c a + c b + c z = 0) (hne : c a ≠ 0 ∨ c b ≠ 0 ∨ c z ≠ 0) : ∃ p q, S.SyncT v p q := by
  by_cases hz : c z = 0
  · have ha : c a ≠ 0 := by
      intro h
      rcases hne with h' | h' | h'
      · exact h' h
      · exact h' (by linarith)
      · exact h' hz
    have hb : c b ≠ 0 := by
      intro h
      exact ha (by linarith)
    refine ⟨a, b, hva, hvb, hab, fun I hI => ?_⟩
    have h := hrel I hI
    by_cases pa : S.P I a v <;> by_cases pb : S.P I b v <;> by_cases pz : S.P I z v <;>
      simp only [pa, pb, pz, ↓reduceIte] at h <;>
      first
        | exact iff_of_true pa pb
        | exact iff_of_false pa pb
        | (exfalso; apply ha; linarith)
  · by_cases hb : c b = 0
    · have ha : c a ≠ 0 := by
        intro h
        exact hz (by linarith)
      refine ⟨a, z, hva, hvz, haz, fun I hI => ?_⟩
      have h := hrel I hI
      by_cases pa : S.P I a v <;> by_cases pb : S.P I b v <;> by_cases pz : S.P I z v <;>
        simp only [pa, pb, pz, ↓reduceIte] at h <;>
        first
          | exact iff_of_true pa pz
          | exact iff_of_false pa pz
          | (exfalso; apply ha; linarith)
    · by_cases ha : c a = 0
      · refine ⟨b, z, hvb, hvz, hbz, fun I hI => ?_⟩
        have h := hrel I hI
        by_cases pa : S.P I a v <;> by_cases pb : S.P I b v <;> by_cases pz : S.P I z v <;>
          simp only [pa, pb, pz, ↓reduceIte] at h <;>
          first
            | exact iff_of_true pb pz
            | exact iff_of_false pb pz
            | (exfalso; apply hb; linarith)
      · refine ⟨a, b, hva, hvb, hab, fun I hI => ?_⟩
        have h := hrel I hI
        by_cases pa : S.P I a v <;> by_cases pb : S.P I b v <;> by_cases pz : S.P I z v <;>
          simp only [pa, pb, pz, ↓reduceIte] at h <;>
          first
            | exact iff_of_true pa pb
            | exact iff_of_false pa pb
            | (exfalso; apply ha; linarith)
            | (exfalso; apply hb; linarith)

theorem Sys.tri_case {v a b z : Fin n} (c : Fin n → ℚ) (hva : S.adj v a) (hvb : S.adj v b)
    (hvz : S.adj v z) (hab : S.adj a b) (haz : ¬ S.adj a z) (hbz : ¬ S.adj b z)
    (nza : z ≠ a) (nzb : z ≠ b)
    (hrel : ∀ I, S.Ind I → (if S.P I a v then c a else 0) + (if S.P I b v then c b else 0)
      + (if S.P I z v then c z else 0) = 0)
    (hne : c a ≠ 0 ∨ c b ≠ 0 ∨ c z ≠ 0) :
    (∃ p q, S.SyncT v p q) ∨ (∃ a b z, S.SumT v a b z) := by
  have I1 := S.ind2 haz
  have I2 := S.ind2 hbz
  have E1 := hrel _ I1
  have E2 := hrel _ I2
  have pa1 : S.P {a, z} a v := S.f2 _ a v I1 (S.symm _ _ hva) (by simp)
  have pz1 : S.P {a, z} z v := S.f2 _ z v I1 (S.symm _ _ hvz) (by simp)
  have pb2 : S.P {b, z} b v := S.f2 _ b v I2 (S.symm _ _ hvb) (by simp)
  have pz2 : S.P {b, z} z v := S.f2 _ z v I2 (S.symm _ _ hvz) (by simp)
  simp only [pa1, pz1, ↓reduceIte] at E1
  simp only [pb2, pz2, ↓reduceIte] at E2
  by_cases g1 : S.P {a, z} b v <;> by_cases g2 : S.P {b, z} a v <;>
    simp only [g1, g2, ↓reduceIte] at E1 E2
  · left
    exact S.sumzero_case c hva hvb hvz (S.ne hab) (Ne.symm nza) (Ne.symm nzb) hrel E1 hne
  · left
    exact S.sumzero_case c hva hvb hvz (S.ne hab) (Ne.symm nza) (Ne.symm nzb) hrel E1 hne
  · left
    exact S.sumzero_case c hva hvb hvz (S.ne hab) (Ne.symm nza) (Ne.symm nzb) hrel E2 hne
  · right
    have hz : c z ≠ 0 := by
      intro h
      rcases hne with h' | h' | h'
      · exact h' (by linarith)
      · exact h' (by linarith)
      · exact h' h
    refine ⟨a, b, z, hva, hvb, hvz, hab, nza, nzb, fun I hI => ?_⟩
    have h := hrel I hI
    by_cases pa : S.P I a v <;> by_cases pb : S.P I b v <;> by_cases pz : S.P I z v <;>
      simp only [pa, pb, pz, ↓reduceIte] at h <;>
      first
        | (exfalso; apply hz; linarith)
        | tauto

theorem Sys.types {v : Fin n} (hr : S.Rel v) :
    (∃ p q, S.SyncT v p q) ∨ (∃ a b z, S.SumT v a b z) := by
  obtain ⟨c, ⟨u0, hu0, hc0⟩, hc⟩ := hr
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin n), N = univ.filter (fun u => S.adj v u) := ⟨_, rfl⟩
  have hmem : ∀ u, u ∈ N ↔ S.adj v u := by
    intro u; rw [hN, mem_filter]; simp
  have hsum : ∀ I, S.Ind I → ∑ u ∈ N, (if S.P I u v then c u else 0) = 0 := by
    intro I hI
    refine Eq.trans ?_ (hc I hI)
    apply Finset.sum_subset (subset_univ _)
    intro u _ hu
    rw [ite_eq_right]
    intro hP
    exact hu ((hmem u).2 (S.symm _ _ (S.padj _ _ _ hP)))
  have hcard : N.card ≤ 3 := by rw [hN]; exact S.deg v
  have hu0N : u0 ∈ N := (hmem u0).2 hu0
  have hpos : 0 < N.card := Finset.card_pos.2 ⟨u0, hu0N⟩
  obtain h | h | h : N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h
    have hvp : S.adj v p := (hmem p).1 (by rw [hp]; simp)
    have e := hsum {p} (S.ind1 p)
    rw [hp, Finset.sum_singleton, ite_eq_left (S.f2 _ p v (S.ind1 p) (S.symm _ _ hvp) (by simp))] at e
    have e0 : u0 = p := by rw [hp] at hu0N; simpa using hu0N
    subst e0
    exact (hc0 e).elim
  · obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.1 h
    have hvp : S.adj v p := (hmem p).1 (by rw [hp]; simp)
    have hvq : S.adj v q := (hmem q).1 (by rw [hp]; simp)
    have hrel : ∀ I, S.Ind I →
        (if S.P I p v then c p else 0) + (if S.P I q v then c q else 0) = 0 := by
      intro I hI
      have e := hsum I hI
      rwa [hp, Finset.sum_pair hpq] at e
    have E1 := hrel _ (S.ind1 p)
    have E2 := hrel _ (S.ind1 q)
    have p1 : S.P {p} p v := S.f2 _ p v (S.ind1 p) (S.symm _ _ hvp) (by simp)
    have p2 : S.P {q} q v := S.f2 _ q v (S.ind1 q) (S.symm _ _ hvq) (by simp)
    simp only [p1, ↓reduceIte] at E1
    simp only [p2, ↓reduceIte] at E2
    have hu : u0 = p ∨ u0 = q := by rw [hp] at hu0N; simpa using hu0N
    have hzz : (c p = 0 ∧ c q = 0) → False := by
      rintro ⟨x, y⟩
      rcases hu with rfl | rfl
      · exact hc0 x
      · exact hc0 y
    have hcp : c p ≠ 0 ∧ c p + c q = 0 := by
      by_cases g1 : S.P {p} q v <;> by_cases g2 : S.P {q} p v <;>
        simp only [g1, g2, ↓reduceIte] at E1 E2 <;>
        exact ⟨fun h0 => hzz ⟨h0, by linarith⟩, by linarith⟩
    left
    refine ⟨p, q, hvp, hvq, hpq, fun I hI => ?_⟩
    have e := hrel I hI
    by_cases pa : S.P I p v <;> by_cases pb : S.P I q v <;>
      simp only [pa, pb, ↓reduceIte] at e <;>
      first
        | exact iff_of_true pa pb
        | exact iff_of_false pa pb
        | (exfalso; apply hcp.1; linarith [hcp.2])
  · obtain ⟨p, q, r, hpq, hpr, hqr, hp⟩ := Finset.card_eq_three.1 h
    have hvp : S.adj v p := (hmem p).1 (by rw [hp]; simp)
    have hvq : S.adj v q := (hmem q).1 (by rw [hp]; simp)
    have hvr : S.adj v r := (hmem r).1 (by rw [hp]; simp)
    have hrel : ∀ I, S.Ind I → (if S.P I p v then c p else 0) + (if S.P I q v then c q else 0)
        + (if S.P I r v then c r else 0) = 0 := by
      intro I hI
      have e := hsum I hI
      rw [hp, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at e
      linarith
    have hne : c p ≠ 0 ∨ c q ≠ 0 ∨ c r ≠ 0 := by
      have hu : u0 = p ∨ u0 = q ∨ u0 = r := by rw [hp] at hu0N; simpa using hu0N
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hc0
      · exact Or.inr (Or.inl hc0)
      · exact Or.inr (Or.inr hc0)
    by_cases apq : S.adj p q
    · by_cases apr : S.adj p r
      · exact (S.mid hvq hvr (S.symm _ _ apq) apr hqr hvp).elim
      · by_cases aqr : S.adj q r
        · exact (S.mid hvp hvr apq aqr hpr hvq).elim
        · exact S.tri_case c hvp hvq hvr apq apr aqr (Ne.symm hpr) (Ne.symm hqr) hrel hne
    · by_cases apr : S.adj p r
      · by_cases aqr : S.adj q r
        · exact (S.mid hvp hvq apr (S.symm _ _ aqr) hpq hvr).elim
        · exact S.tri_case c hvp hvr hvq apr apq (fun h => aqr (S.symm _ _ h)) (Ne.symm hpq) hqr
            (fun I hI => by have := hrel I hI; linarith) (by tauto)
      · by_cases aqr : S.adj q r
        · exact S.tri_case c hvq hvr hvp aqr (fun h => apq (S.symm _ _ h))
            (fun h => apr (S.symm _ _ h)) hpq hpr
            (fun I hI => by have := hrel I hI; linarith) (by tauto)
        · have I0 := S.ind3 apq apr aqr
          have E := hrel _ I0
          have q1 : S.P {p, q, r} p v := S.f2 _ p v I0 (S.symm _ _ hvp) (by simp)
          have q2 : S.P {p, q, r} q v := S.f2 _ q v I0 (S.symm _ _ hvq) (by simp)
          have q3 : S.P {p, q, r} r v := S.f2 _ r v I0 (S.symm _ _ hvr) (by simp)
          simp only [q1, q2, q3, ↓reduceIte] at E
          left
          exact S.sumzero_case c hvp hvq hvr hpq hpr hqr hrel E hne

theorem Sys.final (hR : ∀ v, (∃ u, S.adj v u) → S.Rel v) (v0 u0 : Fin n) (h0 : S.adj v0 u0) :
    False :=
  S.ending (fun v hv => S.types (hR v hv)) v0 u0 h0


section Graph

open PEqualNP.MetaComplexity.SingleLevel

abbrev Tau (n : ℕ) := Fin n × Fin n → Finset (Fin n) → Fin n

def Adm (E : Edges n) (τ : Tau n) : Prop :=
  ∀ e ∈ E, ∀ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
    (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I

def Pts (E : Edges n) (τ : Tau n) : Set (Fin n × Fin n → ℚ) :=
  {w : Fin n × Fin n → ℚ | ∃ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) ∧
    w = fun e => if e ∈ E ∧ τ e I = e.2 then 1 else 0}

def wv (E : Edges n) (τ : Tau n) (I : Finset (Fin n)) : Fin n × Fin n → ℚ :=
  fun e => if e ∈ E ∧ τ e I = e.2 then 1 else 0

def nb (E : Edges n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (v, u) ∈ E ∨ (u, v) ∈ E)

def Cl (E : Edges n) (v x : Fin n) : Prop := x = v ∨ (v, x) ∈ E ∨ (x, v) ∈ E

noncomputable def Ered (E : Edges n) (v : Fin n) : Edges n :=
  E.filter (fun e => decide (¬ Cl E v e.1 ∧ ¬ Cl E v e.2))

theorem mem_Ered {E : Edges n} {v : Fin n} {e : Fin n × Fin n} :
    e ∈ Ered E v ↔ e ∈ E ∧ ¬ Cl E v e.1 ∧ ¬ Cl E v e.2 := by
  unfold Ered
  rw [List.mem_filter, decide_eq_true_iff]

noncomputable def ins (E : Edges n) (v : Fin n) (J : Finset (Fin n)) : Finset (Fin n) :=
  insert v (J.filter (fun x => ¬ Cl E v x))

theorem mem_ins {E : Edges n} {v : Fin n} {J : Finset (Fin n)} {x : Fin n} :
    x ∈ ins E v J ↔ x = v ∨ (x ∈ J ∧ ¬ Cl E v x) := by
  unfold ins
  rw [Finset.mem_insert, Finset.mem_filter]

noncomputable def τred (E : Edges n) (τ : Tau n) (v : Fin n) : Tau n := fun e J => τ e (ins E v J)

theorem wf_not_both {E : Edges n} (hW : WF E) {u v : Fin n} (h1 : (u, v) ∈ E)
    (h2 : (v, u) ∈ E) : False := by
  have hne : u ≠ v := hW.1 _ h1
  have : Std.Symm (fun e f : Fin n × Fin n => ¬ SameEdge e f) := ⟨by
    intro e f h h'
    apply h
    rcases h' with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b.symm, a.symm⟩⟩
  have h3 := hW.2.forall h1 h2 (by intro h; exact hne (congrArg Prod.fst h))
  exact h3 (Or.inr ⟨rfl, rfl⟩)

theorem ins_ind {E : Edges n} {v : Fin n} {J : Finset (Fin n)} (hW : WF E)
    (hJ : ∀ f ∈ Ered E v, ¬ (f.1 ∈ J ∧ f.2 ∈ J)) :
    ∀ f ∈ E, ¬ (f.1 ∈ ins E v J ∧ f.2 ∈ ins E v J) := by
  intro f hf ⟨h1, h2⟩
  rw [mem_ins] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hW.1 f hf (h1.trans h2.symm)
  · exact h2.2 (Or.inr (Or.inl (by rw [← h1]; exact hf)))
  · exact h1.2 (Or.inr (Or.inr (by rw [← h2]; exact hf)))
  · exact hJ f (mem_Ered.2 ⟨hf, h1.2, h2.2⟩) ⟨h1.1, h2.1⟩

theorem adm_red {E : Edges n} {τ : Tau n} {v : Fin n} (hW : WF E) (hτ : Adm E τ) :
    Adm (Ered E v) (τred E τ v) := by
  intro e he J hJ
  have hI := ins_ind hW hJ
  have h := hτ e (mem_Ered.1 he).1 (ins E v J) hI
  refine ⟨h.1, fun hin => h.2 ?_⟩
  have hin' : τ e (ins E v J) ∈ J := hin
  rw [mem_ins]
  refine Or.inr ⟨hin', ?_⟩
  rcases h.1 with g | g <;> rw [g]
  · exact (mem_Ered.1 he).2.1
  · exact (mem_Ered.1 he).2.2

theorem wf_red {E : Edges n} {v : Fin n} (hW : WF E) : WF (Ered E v) :=
  ⟨fun e he => hW.1 e (mem_Ered.1 he).1, hW.2.sublist (by unfold Ered; exact List.filter_sublist)⟩

theorem vc_step (E : Edges n) (v : Fin n) : vc E ≤ vc (Ered E v) + (nb E v).card := by
  have hne : {k | ∃ T : Finset (Fin n), IsCover (Ered E v) T ∧ T.card = k}.Nonempty :=
    ⟨_, Finset.univ, fun e _ => Or.inl (Finset.mem_univ _), rfl⟩
  obtain ⟨T, hT, hTc⟩ := Nat.sInf_mem hne
  have hcov : IsCover E (T ∪ nb E v) := by
    intro e he
    by_cases hin : e ∈ Ered E v
    · rcases hT e hin with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · have hno : ¬ (¬ Cl E v e.1 ∧ ¬ Cl E v e.2) := fun hh => hin (mem_Ered.2 ⟨he, hh⟩)
      by_cases h1 : e.1 = v
      · right
        apply Finset.mem_union_right
        unfold nb
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inl (by rw [← h1]; exact he)⟩
      by_cases h2 : e.2 = v
      · left
        apply Finset.mem_union_right
        unfold nb
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr (by rw [← h2]; exact he)⟩
      by_cases h3 : (v, e.1) ∈ E ∨ (e.1, v) ∈ E
      · left
        apply Finset.mem_union_right
        unfold nb
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h3⟩
      by_cases h4 : (v, e.2) ∈ E ∨ (e.2, v) ∈ E
      · right
        apply Finset.mem_union_right
        unfold nb
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h4⟩
      exact (hno ⟨fun h => h.elim h1 h3, fun h => h.elim h2 h4⟩).elim
  have hle : vc E ≤ (T ∪ nb E v).card := Nat.sInf_le ⟨_, hcov, rfl⟩
  have hu := Finset.card_union_le T (nb E v)
  have hv : vc (Ered E v) = T.card := hTc.symm
  omega

noncomputable def Qmap (E : Edges n) (v : Fin n) :
    (Fin n × Fin n → ℚ) →ₗ[ℚ] (↥(nb E v) → ℚ) where
  toFun f := fun u => if (u.1, v) ∈ E then f (u.1, v) else - f (v, u.1)
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

noncomputable def Rmap (E : Edges n) (v : Fin n) :
    (Fin n × Fin n → ℚ) →ₗ[ℚ] (Fin n × Fin n → ℚ) where
  toFun f := fun e => if e ∈ Ered E v then f e else 0
  map_add' f g := by
    funext e
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r f := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem Rmap_wv (E : Edges n) (τ : Tau n) (v : Fin n) (J : Finset (Fin n)) :
    Rmap E v (wv E τ (ins E v J)) =
      (fun e => if e ∈ Ered E v ∧ τred E τ v e J = e.2 then (1 : ℚ) else 0) := by
  funext e
  show (if e ∈ Ered E v then (if e ∈ E ∧ τ e (ins E v J) = e.2 then (1 : ℚ) else 0) else 0)
    = (if e ∈ Ered E v ∧ τ e (ins E v J) = e.2 then 1 else 0)
  by_cases h : e ∈ Ered E v
  · simp [h, (mem_Ered.1 h).1]
  · simp [h]

theorem la_step (E : Edges n) (hW : WF E) (τ : Tau n) (hτ : Adm E τ) (v : Fin n) (S : Sys n)
    (hadj : ∀ a b, S.adj a b ↔ ((a, b) ∈ E ∨ (b, a) ∈ E))
    (hInd : ∀ I, S.Ind I ↔ (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)))
    (hP : ∀ I u w, S.P I u w ↔
      (((u, w) ∈ E ∧ τ (u, w) I = w) ∨ ((w, u) ∈ E ∧ τ (w, u) I = w)))
    (hnr : ¬ S.Rel v) :
    Module.finrank ℚ (vectorSpan ℚ (Pts (Ered E v) (τred E τ v))) + (nb E v).card
      ≤ Module.finrank ℚ (vectorSpan ℚ (Pts E τ)) := by
  have hI0 : ∀ f ∈ E, ¬ (f.1 ∈ ({v} : Finset (Fin n)) ∧ f.2 ∈ ({v} : Finset (Fin n))) := by
    intro f hf ⟨h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2
    exact hW.1 f hf (h1.trans h2.symm)
  have hmemW : ∀ I J, (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (∀ f ∈ E, ¬ (f.1 ∈ J ∧ f.2 ∈ J)) →
      wv E τ I - wv E τ J ∈ vectorSpan ℚ (Pts E τ) := by
    intro I J hI hJ
    have h := vsub_mem_vectorSpan ℚ (show wv E τ I ∈ Pts E τ from ⟨I, hI, rfl⟩)
      (show wv E τ J ∈ Pts E τ from ⟨J, hJ, rfl⟩)
    rwa [vsub_eq_sub] at h
  have hQ : ∀ I, (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → ∀ u : ↥(nb E v),
      Qmap E v (wv E τ I - wv E τ {v}) u = if S.P I u v then 1 else 0 := by
    intro I hI u
    have hu : (v, (u : Fin n)) ∈ E ∨ ((u : Fin n), v) ∈ E := (Finset.mem_filter.1 u.2).2
    show (if ((u : Fin n), v) ∈ E then (wv E τ I - wv E τ {v}) ((u : Fin n), v)
      else - (wv E τ I - wv E τ {v}) (v, (u : Fin n))) = _
    by_cases h : ((u : Fin n), v) ∈ E
    · rw [ite_eq_left h, Pi.sub_apply]
      have t0 : wv E τ {v} ((u : Fin n), v) = 0 :=
        ite_eq_right (fun hh => (hτ _ h {v} hI0).2 (by rw [hh.2]; exact Finset.mem_singleton_self v))
      by_cases g : τ ((u : Fin n), v) I = v
      · have t1 : wv E τ I ((u : Fin n), v) = 1 := ite_eq_left ⟨h, g⟩
        rw [t0, t1, ite_eq_left ((hP I u v).2 (Or.inl ⟨h, g⟩))]
        norm_num
      · have t1 : wv E τ I ((u : Fin n), v) = 0 := ite_eq_right (fun hh => g hh.2)
        have np : ¬ S.P I u v := by
          rw [hP]
          rintro (⟨_, e⟩ | ⟨h', _⟩)
          · exact g e
          · exact wf_not_both hW h h'
        rw [t0, t1, ite_eq_right np]
        norm_num
    · have h' : (v, (u : Fin n)) ∈ E := hu.resolve_right h
      rw [ite_eq_right h, Pi.sub_apply]
      have a0 := hτ _ h' {v} hI0
      have t0 : wv E τ {v} (v, (u : Fin n)) = 1 := by
        apply ite_eq_left
        refine ⟨h', ?_⟩
        rcases a0.1 with e | e
        · exact absurd (by rw [e]; exact Finset.mem_singleton_self v) a0.2
        · exact e
      have hne : v ≠ (u : Fin n) := hW.1 _ h'
      have tI := (hτ _ h' I hI).1
      by_cases g : τ (v, (u : Fin n)) I = v
      · have t1 : wv E τ I (v, (u : Fin n)) = 0 := ite_eq_right (fun hh => hne (g.symm.trans hh.2))
        rw [t0, t1, ite_eq_left ((hP I u v).2 (Or.inr ⟨h', g⟩))]
        norm_num
      · have g' : τ (v, (u : Fin n)) I = (u : Fin n) := tI.resolve_left g
        have t1 : wv E τ I (v, (u : Fin n)) = 1 := ite_eq_left ⟨h', g'⟩
        have np : ¬ S.P I u v := by
          rw [hP]
          rintro (⟨hx, _⟩ | ⟨_, e⟩)
          · exact h hx
          · exact g e
        rw [t0, t1, ite_eq_right np]
        norm_num
  have hker : ∀ I, (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → v ∈ I →
      Qmap E v (wv E τ I - wv E τ {v}) = 0 := by
    intro I hI hv
    funext u
    rw [hQ I hI u]
    have hu : (v, (u : Fin n)) ∈ E ∨ ((u : Fin n), v) ∈ E := (Finset.mem_filter.1 u.2).2
    have hSI : S.Ind I := (hInd I).2 hI
    have p1 : S.P I v u := S.f2 I v u hSI ((hadj _ _).2 hu) hv
    have np : ¬ S.P I u v :=
      fun hh => (S.f1 I u v hSI (S.symm _ _ ((hadj _ _).2 hu))).1 hh p1
    rw [ite_eq_right np]
    rfl
  have htop : (vectorSpan ℚ (Pts E τ)).map (Qmap E v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hnr
    obtain ⟨c, hc⟩ : ∃ c : Fin n → ℚ, c = fun x =>
      f (fun j : ↥(nb E v) => if (j : Fin n) = x then 1 else 0) := ⟨_, rfl⟩
    have hfy : ∀ g : ↥(nb E v) → ℚ, f g = ∑ u : ↥(nb E v), g u * c u := by
      intro g
      rw [LinearMap.pi_apply_eq_sum_univ f g]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul, hc]
      congr 2
      funext j
      by_cases h : i = j
      · subst h; simp
      · have h2 : (j : Fin n) ≠ (i : Fin n) := fun h' => h (Subtype.ext h'.symm)
        simp [h, h2]
    refine ⟨c, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hf0
      apply LinearMap.ext
      intro g
      rw [hfy g, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro u _
      rw [hall u ((hadj _ _).2 (Finset.mem_filter.1 u.2).2), mul_zero]
    · intro I hSI
      have hI := (hInd I).1 hSI
      have hx : Qmap E v (wv E τ I - wv E τ {v}) ∈ (vectorSpan ℚ (Pts E τ)).map (Qmap E v) :=
        Submodule.mem_map_of_mem (hmemW I {v} hI hI0)
      have h0 := hfk hx
      rw [LinearMap.mem_ker, hfy] at h0
      have h1 : ∑ u : ↥(nb E v), (if S.P I u v then c u else 0) = 0 := by
        refine Eq.trans ?_ h0
        apply Finset.sum_congr rfl
        intro u _
        rw [hQ I hI u]
        split_ifs <;> simp
      rw [Finset.sum_coe_sort (nb E v) (fun u => if S.P I u v then c u else 0)] at h1
      refine Eq.trans ?_ h1
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      rw [ite_eq_right]
      intro hPp
      apply hu
      unfold nb
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hadj _ _).1 (S.symm _ _ (S.padj _ _ _ hPp))⟩
  have hr : Module.finrank ℚ ↥((vectorSpan ℚ (Pts E τ)).map (Qmap E v)) = (nb E v).card := by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have rn := LinearMap.finrank_range_add_finrank_ker
    ((Qmap E v).domRestrict (vectorSpan ℚ (Pts E τ)))
  rw [LinearMap.range_domRestrict, hr] at rn
  have hle : vectorSpan ℚ (Pts (Ered E v) (τred E τ v)) ≤
      (LinearMap.ker ((Qmap E v).domRestrict (vectorSpan ℚ (Pts E τ)))).map
        ((Rmap E v).comp (vectorSpan ℚ (Pts E τ)).subtype) := by
    rw [vectorSpan_def]
    apply Submodule.span_le.2
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.1 hx
    obtain ⟨J, hJ, rfl⟩ := ha
    obtain ⟨J', hJ', rfl⟩ := hb
    have hI := ins_ind (v := v) hW hJ
    have hI' := ins_ind (v := v) hW hJ'
    have hvI : v ∈ ins E v J := mem_ins.2 (Or.inl rfl)
    have hvI' : v ∈ ins E v J' := mem_ins.2 (Or.inl rfl)
    refine ⟨⟨wv E τ (ins E v J) - wv E τ (ins E v J'), hmemW _ _ hI hI'⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      show Qmap E v (wv E τ (ins E v J) - wv E τ (ins E v J')) = 0
      have e : wv E τ (ins E v J) - wv E τ (ins E v J') =
          (wv E τ (ins E v J) - wv E τ {v}) - (wv E τ (ins E v J') - wv E τ {v}) :=
        (sub_sub_sub_cancel_right _ _ _).symm
      rw [e, map_sub, hker _ hI hvI, hker _ hI' hvI', sub_zero]
    · show Rmap E v (wv E τ (ins E v J) - wv E τ (ins E v J')) = _
      rw [map_sub, Rmap_wv, Rmap_wv, vsub_eq_sub]
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le ((Rmap E v).comp (vectorSpan ℚ (Pts E τ)).subtype)
    (LinearMap.ker ((Qmap E v).domRestrict (vectorSpan ℚ (Pts E τ))))
  omega

def mkSys (E : Edges n) (hW : WF E)
    (hC : ∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧
      ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E)))
    (hD : ∀ a : Fin n, (Finset.univ.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 3)
    (τ : Tau n) (hτ : Adm E τ) : Sys n where
  adj a b := (a, b) ∈ E ∨ (b, a) ∈ E
  Ind I := ∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)
  P I u w := ((u, w) ∈ E ∧ τ (u, w) I = w) ∨ ((w, u) ∈ E ∧ τ (w, u) I = w)
  symm a b h := h.symm
  irr a h := by rcases h with h | h <;> exact hW.1 _ h rfl
  c4 := hC
  ind I h f hf hh := h f.1 hh.1 f.2 hh.2 (Or.inl hf)
  padj I u w h := h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  f1 := by
    intro I u v hI hadj
    rcases hadj with h | h
    · have hn : (v, u) ∉ E := fun h' => wf_not_both hW h h'
      have ht := (hτ _ h I hI).1
      have huv : u ≠ v := hW.1 _ h
      constructor
      · rintro (⟨_, e⟩ | ⟨h', _⟩) (⟨h'', _⟩ | ⟨_, e'⟩)
        · exact hn h''
        · exact huv (e'.symm.trans e)
        · exact hn h'
        · exact hn h'
      · intro hno
        rcases ht with e | e
        · exact (hno (Or.inr ⟨h, e⟩)).elim
        · exact Or.inl ⟨h, e⟩
    · have hn : (u, v) ∉ E := fun h' => wf_not_both hW h' h
      have ht := (hτ _ h I hI).1
      have hvu : v ≠ u := hW.1 _ h
      constructor
      · rintro (⟨h', _⟩ | ⟨_, e⟩) (⟨_, e'⟩ | ⟨h'', _⟩)
        · exact hn h'
        · exact hn h'
        · exact hvu (e.symm.trans e')
        · exact hn h''
      · intro hno
        rcases ht with e | e
        · exact Or.inr ⟨h, e⟩
        · exact (hno (Or.inl ⟨h, e⟩)).elim
  f2 := by
    intro I u v hI hadj hu
    rcases hadj with h | h
    · have ht := hτ _ h I hI
      rcases ht.1 with e | e
      · exact (ht.2 (by rw [e]; exact hu)).elim
      · exact Or.inl ⟨h, e⟩
    · have ht := hτ _ h I hI
      rcases ht.1 with e | e
      · exact Or.inr ⟨h, e⟩
      · exact (ht.2 (by rw [e]; exact hu)).elim
  deg := by
    intro v
    convert hD v

theorem main : ∀ (k : ℕ) (n : ℕ) (E : Edges n), E.length = k → WF E →
    (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧
      ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E))) →
    (∀ a : Fin n, (Finset.univ.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 3) →
    ∀ τ : Tau n, Adm E τ → vc E ≤ Module.finrank ℚ (vectorSpan ℚ (Pts E τ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n E hk hW hC hD τ hτ
    by_cases hE : ∃ v u : Fin n, (v, u) ∈ E ∨ (u, v) ∈ E
    · obtain ⟨S, hS⟩ : ∃ S : Sys n, S = mkSys E hW hC hD τ hτ := ⟨_, rfl⟩
      have hadj : ∀ a b, S.adj a b ↔ ((a, b) ∈ E ∨ (b, a) ∈ E) := by
        intro a b; rw [hS]; exact Iff.rfl
      have hInd : ∀ I, S.Ind I ↔ (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) := by
        intro I; rw [hS]; exact Iff.rfl
      have hP : ∀ I u w, S.P I u w ↔
          (((u, w) ∈ E ∧ τ (u, w) I = w) ∨ ((w, u) ∈ E ∧ τ (w, u) I = w)) := by
        intro I u w; rw [hS]; exact Iff.rfl
      by_cases hall : ∀ v, (∃ u, S.adj v u) → S.Rel v
      · obtain ⟨v, u, h⟩ := hE
        exact (S.final hall v u ((hadj v u).2 h)).elim
      · push Not at hall
        obtain ⟨v, ⟨u, hvu⟩, hnr⟩ := hall
        have hvu' := (hadj v u).1 hvu
        have hlt : (Ered E v).length < k := by
          rw [← hk]
          unfold Ered
          apply List.length_filter_lt_length_iff_exists.2
          rcases hvu' with h | h
          · exact ⟨(v, u), h, fun hh => (of_decide_eq_true hh).1 (Or.inl rfl)⟩
          · exact ⟨(u, v), h, fun hh => (of_decide_eq_true hh).2 (Or.inl rfl)⟩
        have hC' : ∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ Ered E v ∨ (b, a) ∈ Ered E v) ∧
            ((b, c) ∈ Ered E v ∨ (c, b) ∈ Ered E v) ∧ ((c, d) ∈ Ered E v ∨ (d, c) ∈ Ered E v) ∧
            ((d, a) ∈ Ered E v ∨ (a, d) ∈ Ered E v)) := by
          intro a b c d h1 h2 ⟨x1, x2, x3, x4⟩
          have sub : ∀ p q : Fin n × Fin n, (p ∈ Ered E v ∨ q ∈ Ered E v) → (p ∈ E ∨ q ∈ E) :=
            fun p q h => h.imp (fun h => (mem_Ered.1 h).1) (fun h => (mem_Ered.1 h).1)
          exact hC a b c d h1 h2 ⟨sub _ _ x1, sub _ _ x2, sub _ _ x3, sub _ _ x4⟩
        have hD' : ∀ a : Fin n, (Finset.univ.filter
            (fun u => (a, u) ∈ Ered E v ∨ (u, a) ∈ Ered E v)).card ≤ 3 := by
          intro a
          refine le_trans (Finset.card_le_card ?_) (hD a)
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, hu.2.imp (fun h => (mem_Ered.1 h).1) (fun h => (mem_Ered.1 h).1)⟩
        have IH := ih _ hlt n (Ered E v) rfl (wf_red hW) hC' hD' (τred E τ v) (adm_red hW hτ)
        have h1 := vc_step E v
        have h2 := la_step E hW τ hτ v S hadj hInd hP hnr
        omega
    · have h0 : vc E ≤ 0 :=
        Nat.sInf_le ⟨∅, fun e he => (hE ⟨e.1, e.2, Or.inl he⟩).elim, rfl⟩
      omega

end Graph

end PEqualNP.Outside.L_meta_171527

theorem PEqualNP.Outside.L_meta_171527 : ∀ (n : ℕ) (E : PEqualNP.MetaComplexity.SingleLevel.Edges n), PEqualNP.MetaComplexity.SingleLevel.WF E → (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E))) → (∀ a : Fin n, (Finset.univ.filter (fun u : Fin n => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 3) → ∀ τ : Fin n × Fin n → Finset (Fin n) → Fin n, (∀ e ∈ E, ∀ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I) → PEqualNP.MetaComplexity.SingleLevel.vc E ≤ Module.finrank ℚ (vectorSpan ℚ {w : Fin n × Fin n → ℚ | ∃ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) ∧ w = fun e => if e ∈ E ∧ τ e I = e.2 then 1 else 0}) := fun n E hW hC hD τ hτ =>
  PEqualNP.Outside.L_meta_171527.main _ n E rfl hW hC hD τ hτ
