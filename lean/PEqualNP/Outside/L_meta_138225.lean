import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138225
open PEqualNP.AndCount

def mk (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => mk f n ||| (if f n then 2^n else 0)

theorem testBit_mk (f : Nat → Bool) (n k : Nat) : (mk f n).testBit k = (decide (k < n) && f k) := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    simp only [mk, Nat.testBit_or, ih]
    by_cases hk : k = n
    · subst hk; by_cases hf : f k <;> simp [hf, Nat.testBit_two_pow_self]
    · have h0 : (if f n then 2^n else 0).testBit k = false := by
        split
        · exact Nat.testBit_two_pow_of_ne (Ne.symm hk)
        · simp
      rw [h0]
      by_cases h1 : k < n
      · have h2 : k < n+1 := by omega
        simp [h1, h2]
      · have h2 : ¬ k < n+1 := by omega
        simp [h1, h2]

theorem bitsA (x y off n : Nat) :
    ((((x >>> off) &&& y) % 2^n != 0) = true) ↔
      ∃ v, v < n ∧ x.testBit (off+v) = true ∧ y.testBit v = true := by
  constructor
  · intro h
    have h0 : ((x >>> off) &&& y) % 2^n ≠ 0 := by simpa using h
    obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero h0
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨v, hv.1, hv.2.1, hv.2.2⟩
  · rintro ⟨v, hv, h1, h2⟩
    have h3 : (((x >>> off) &&& y) % 2^n).testBit v = true := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]; simp [hv, h1, h2]
    have h0 : ((x >>> off) &&& y) % 2^n ≠ 0 := by
      intro h; rw [h] at h3; simp at h3
    simpa using h0

def sideM (p G U i sd : Nat) : Bool :=
  (((p >>> (16*i+8*sd)) &&& U) % 2^8 != 0) || (((p >>> (48+6*i+3*sd)) &&& G) % 2^i != 0)

def gatesM (p G U : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => gatesM p G U i ||| (if sideM p G U i 0 && sideM p G U i 1 then 2^i else 0)

def GM (p U : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => gatesM p (GM p U d) U 3

def evM (p U : Nat) : Bool :=
  (((p >>> 69) &&& U) % 2^8 != 0) || (((p >>> 66) &&& GM p U 3) % 2^3 != 0)

theorem gatesM_testBit (p G U n i : Nat) :
    (gatesM p G U n).testBit i = (decide (i < n) && (sideM p G U i 0 && sideM p G U i 1)) := by
  induction n with
  | zero => simp [gatesM]
  | succ n ih =>
    simp only [gatesM, Nat.testBit_or, ih]
    by_cases hk : i = n
    · subst hk
      by_cases hf : (sideM p G U i 0 && sideM p G U i 1) = true
      · simp [hf, Nat.testBit_two_pow_self]
      · simp [hf]
    · have h0 : (if (sideM p G U n 0 && sideM p G U n 1) = true then 2^n else 0).testBit i = false := by
        split
        · exact Nat.testBit_two_pow_of_ne (Ne.symm hk)
        · simp
      rw [h0]
      by_cases h1 : i < n
      · have h2 : i < n+1 := by omega
        simp [h1, h2]
      · have h2 : ¬ i < n+1 := by omega
        simp [h1, h2]

theorem sideM_iff (p G U i sd : Nat) : sideM p G U i sd = true ↔
    (∃ v, v < 8 ∧ p.testBit (16*i+8*sd+v) = true ∧ U.testBit v = true) ∨
    (∃ j, j < i ∧ p.testBit (48+6*i+3*sd+j) = true ∧ G.testBit j = true) := by
  unfold sideM
  rw [Bool.or_eq_true, bitsA, bitsA]

theorem sideM_congr (p G G' U i sd : Nat) (h : ∀ j, j < i → G.testBit j = G'.testBit j) :
    sideM p G U i sd = sideM p G' U i sd := by
  rw [Bool.eq_iff_iff, sideM_iff, sideM_iff]
  constructor
  · rintro (h1 | ⟨j, hj, h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, h1, by rw [← h j hj]; exact h2⟩
  · rintro (h1 | ⟨j, hj, h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, h1, by rw [h j hj]; exact h2⟩

theorem GM_succ_testBit (p U d i : Nat) : (GM p U (d+1)).testBit i =
    (decide (i < 3) && (sideM p (GM p U d) U i 0 && sideM p (GM p U d) U i 1)) := by
  show (gatesM p (GM p U d) U 3).testBit i = _
  rw [gatesM_testBit]

theorem GM_stable (p U : Nat) : ∀ d i, i < d → (GM p U (d+1)).testBit i = (GM p U d).testBit i := by
  intro d
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi
    rw [GM_succ_testBit, GM_succ_testBit]
    rw [sideM_congr p (GM p U (d+1)) (GM p U d) U i 0 (fun j hj => ih j (by omega)),
        sideM_congr p (GM p U (d+1)) (GM p U d) U i 1 (fun j hj => ih j (by omega))]

theorem GM_stable_le (p U : Nat) (d i : Nat) (hi : i < d) : ∀ e, d ≤ e →
    (GM p U e).testBit i = (GM p U d).testBit i := by
  intro e he
  induction e with
  | zero => have : d = 0 := by omega
            subst this; rfl
  | succ e ih =>
    by_cases h : d = e+1
    · subst h; rfl
    · have h1 : d ≤ e := by omega
      rw [GM_stable p U e i (by omega), ih h1]

theorem gv_eq (p U i : Nat) (hi : i < 3) : (GM p U 3).testBit i =
    (sideM p (GM p U 3) U i 0 && sideM p (GM p U 3) U i 1) := by
  have h1 : (GM p U (3+1)).testBit i = (GM p U 3).testBit i := GM_stable p U 3 i hi
  rw [← h1, GM_succ_testBit]
  simp [hi]

theorem evM_iff (p U : Nat) : evM p U = true ↔
    (∃ v, v < 8 ∧ p.testBit (69+v) = true ∧ U.testBit v = true) ∨
    (∃ j, j < 3 ∧ p.testBit (66+j) = true ∧ (GM p U 3).testBit j = true) := by
  unfold evM
  rw [Bool.or_eq_true, bitsA, bitsA]

def idx (i sd t : Nat) : Nat := if t < 8 then 16*i+8*sd+t else 48+6*i+3*sd+(t-8)

theorem idx_lt (i sd t : Nat) (hi : i < 3) (hsd : sd < 2) (ht : t < 8+i) : idx i sd t < 77 := by
  unfold idx; split <;> omega

def eqp (p i : Nat) : Nat → Bool
  | 0 => true
  | t+1 => eqp p i t && (p.testBit (idx i 0 t) == p.testBit (idx i 1 t))

theorem eqp_iff (p i t : Nat) :
    eqp p i t = true ↔ ∀ s, s < t → p.testBit (idx i 0 s) = p.testBit (idx i 1 s) := by
  induction t with
  | zero => simp [eqp]
  | succ t ih =>
    simp only [eqp, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ s hs
      by_cases e : s = t
      · subst e; exact h2
      · exact h1 s (by omega)
    · intro h; exact ⟨fun s hs => h s (by omega), h _ (Nat.lt_succ_self _)⟩

def qdec (p k : Nat) : Bool :=
  if k < 77 then p.testBit k
  else if k < 845 then (GM p ((k - 77) / 3) 3).testBit ((k - 77) % 3)
  else eqp p ((k - 845) / 16) ((k - 845) % 16)

def qOf (p : Nat) : Nat := mk (qdec p) 893

def Gx (U i : Nat) : Nat := 77 + U*3 + i
def Px (i t : Nat) : Nat := 845 + 16*i + t

theorem q_low (p k : Nat) (hk : k < 77) : (qOf p).testBit k = p.testBit k := by
  unfold qOf
  rw [testBit_mk]
  have h1 : k < 893 := by omega
  simp [qdec, hk, h1]

theorem q_G (p U i : Nat) (hU : U < 256) (hi : i < 3) :
    (qOf p).testBit (Gx U i) = (GM p U 3).testBit i := by
  unfold qOf Gx
  rw [testBit_mk]
  have h1 : 77 + U*3 + i < 893 := by omega
  have h2 : ¬ (77 + U*3 + i < 77) := by omega
  have h2' : 77 + U*3 + i < 845 := by omega
  have h3 : (77 + U*3 + i - 77) / 3 = U := by omega
  have h4 : (77 + U*3 + i - 77) % 3 = i := by omega
  simp only [qdec, h1, h2, h2', h3, h4, decide_true, Bool.true_and, ite_true, ite_false]

theorem q_P (p i t : Nat) (hi : i < 3) (ht : t < 16) : (qOf p).testBit (Px i t) = eqp p i t := by
  unfold qOf Px
  rw [testBit_mk]
  have h1 : 845 + 16*i + t < 893 := by omega
  have h2 : ¬ (845 + 16*i + t < 77) := by omega
  have h2' : ¬ (845 + 16*i + t < 845) := by omega
  have h3 : (845 + 16*i + t - 845) / 16 = i := by omega
  have h4 : (845 + 16*i + t - 845) % 16 = t := by omega
  simp only [qdec, h1, h2, h2', h3, h4, decide_true, Bool.true_and, ite_false]

def holds (q : Nat) (c : Nat × Nat) : Prop :=
  ∃ k, (c.1.testBit k = true ∧ q.testBit k = true) ∨ (c.2.testBit k = true ∧ q.testBit k = false)

theorem holds_pos (q : Nat) (c : Nat × Nat) (k : Nat) (h1 : c.1.testBit k = true) (h2 : q.testBit k = true) :
    holds q c := ⟨k, Or.inl ⟨h1, h2⟩⟩
theorem holds_neg (q : Nat) (c : Nat × Nat) (k : Nat) (h1 : c.2.testBit k = true) (h2 : q.testBit k = false) :
    holds q c := ⟨k, Or.inr ⟨h1, h2⟩⟩

def taut : Nat × Nat := (1, 1)

theorem holds_taut (q : Nat) : holds q taut := by
  cases h : q.testBit 0
  · exact holds_neg q taut 0 (by decide) h
  · exact holds_pos q taut 0 (by decide) h

theorem not_holds_empty (q : Nat) : ¬ holds q (0, 0) := by
  rintro ⟨k, h | h⟩ <;> simp at h

theorem pow2_of (a : Nat) (h0 : a ≠ 0) (h1 : a &&& (a-1) = 0) : a = 2^a.log2 := by
  have hle := Nat.log2_self_le h0
  have hlt := Nat.lt_log2_self (n := a)
  by_contra hne
  have hgt : 2^a.log2 < a := lt_of_le_of_ne hle (Ne.symm hne)
  have t1 : a.testBit a.log2 = true := Nat.testBit_log2 h0
  have t2 : (a-1).testBit a.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h3 : (a-1) / 2^a.log2 = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at hlt; omega)
    simp [h3]
  have h4 : (a &&& (a-1)).testBit a.log2 = true := by rw [Nat.testBit_and, t1, t2]; rfl
  rw [h1] at h4; simp at h4

theorem testBit_xor_pow (x k j : Nat) (h : k ≠ j) : (x ^^^ 2^k).testBit j = x.testBit j := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne h]; simp

def res (c0 c1 : Nat × Nat) (a : Nat) : Nat × Nat :=
  cond (and (Nat.beq (Nat.land a (Nat.sub a 1)) 0) (and (Nat.beq (Nat.land c0.2 a) 0) (Nat.beq (Nat.land c1.1 a) 0)))
    (Nat.xor (Nat.lor c0.1 c1.1) a, Nat.xor (Nat.lor c0.2 c1.2) a) taut

theorem res_sound (q : Nat) (c0 c1 : Nat × Nat) (a : Nat) (ha : a ≠ 0) (h0 : holds q c0) (h1 : holds q c1) :
    holds q (res c0 c1 a) := by
  unfold res
  rw [Bool.cond_eq_ite]
  split
  next hc =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hp, hc0, hc1⟩ := hc
    have hp : a &&& (a - 1) = 0 := Nat.eq_of_beq_eq_true hp
    have hc0 : c0.2 &&& a = 0 := Nat.eq_of_beq_eq_true hc0
    have hc1 : c1.1 &&& a = 0 := Nat.eq_of_beq_eq_true hc1
    have hk := pow2_of a ha hp
    generalize a.log2 = k at hk
    subst hk
    have hc0' : c0.2.testBit k = false := by
      have := congrArg (fun z => z.testBit k) hc0
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
    have hc1' : c1.1.testBit k = false := by
      have := congrArg (fun z => z.testBit k) hc1
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
    cases hq : q.testBit k
    · obtain ⟨j, hj | hj⟩ := h0
      · have hne : k ≠ j := by
          intro e; subst e; rw [hq] at hj; simp at hj
        exact holds_pos q _ j (by show ((c0.1 ||| c1.1) ^^^ 2^k).testBit j = true
                                  rw [testBit_xor_pow _ _ _ hne, Nat.testBit_or, hj.1]; rfl) hj.2
      · have hne : k ≠ j := by
          intro e; subst e; rw [hc0'] at hj; simp at hj
        exact holds_neg q _ j (by show ((c0.2 ||| c1.2) ^^^ 2^k).testBit j = true
                                  rw [testBit_xor_pow _ _ _ hne, Nat.testBit_or, hj.1]; rfl) hj.2
    · obtain ⟨j, hj | hj⟩ := h1
      · have hne : k ≠ j := by
          intro e; subst e; rw [hc1'] at hj; simp at hj
        exact holds_pos q _ j (by show ((c0.1 ||| c1.1) ^^^ 2^k).testBit j = true
                                  rw [testBit_xor_pow _ _ _ hne, Nat.testBit_or, hj.1, Bool.or_true]) hj.2
      · have hne : k ≠ j := by
          intro e; subst e; rw [hq] at hj; simp at hj
        exact holds_neg q _ j (by show ((c0.2 ||| c1.2) ^^^ 2^k).testBit j = true
                                  rw [testBit_xor_pow _ _ _ hne, Nat.testBit_or, hj.1, Bool.or_true]) hj.2
  next => exact holds_taut q

def resolve (c h : Nat × Nat) : Nat × Nat :=
  cond (Nat.beq (Nat.land h.1 c.2) 0)
    (cond (Nat.beq (Nat.land h.2 c.1) 0) taut (res c h (Nat.land h.2 c.1)))
    (res h c (Nat.land h.1 c.2))

theorem resolve_sound (q : Nat) (c h : Nat × Nat) (h0 : holds q c) (h1 : holds q h) :
    holds q (resolve c h) := by
  unfold resolve
  rw [Bool.cond_eq_ite]
  split
  next =>
    rw [Bool.cond_eq_ite]
    split
    next => exact holds_taut q
    next hc =>
      refine res_sound q c h _ ?_ h0 h1
      intro e; apply hc; rw [e]; rfl
  next hc =>
    refine res_sound q h c _ ?_ h1 h0
    intro e; apply hc; rw [e]; rfl

inductive Tr where
  | nil : Tr
  | node : Tr → Nat → Nat → Tr → Tr

noncomputable def Tr.get (t : Tr) : Nat → Nat × Nat :=
  Tr.rec (motive := fun _ => Nat → Nat × Nat) (fun _ => taut)
    (fun _ a b _ ihl ihr n => cond (Nat.ble n 1) (a, b)
      (cond (Nat.beq (Nat.land n 1) 0) (ihl (Nat.shiftRight n 1)) (ihr (Nat.shiftRight n 1)))) t

noncomputable def Tr.set (t : Tr) : Nat → Nat → Nat → Tr :=
  Tr.rec (motive := fun _ => Nat → Nat → Nat → Tr) (fun _ _ _ => Tr.nil)
    (fun l a b r ihl ihr n x y => cond (Nat.ble n 1) (Tr.node l x y r)
      (cond (Nat.beq (Nat.land n 1) 0) (Tr.node (ihl (Nat.shiftRight n 1) x y) a b r)
        (Tr.node l a b (ihr (Nat.shiftRight n 1) x y)))) t

noncomputable def Tr.full (d : Nat) : Tr := Nat.rec Tr.nil (fun _ ih => Tr.node ih 1 1 ih) d

def allT (q : Nat) : Tr → Prop
  | .nil => True
  | .node l a b r => allT q l ∧ holds q (a, b) ∧ allT q r

theorem get_holds (q : Nat) : ∀ (t : Tr) (n : Nat), allT q t → holds q (Tr.get t n) := by
  intro t
  induction t with
  | nil => intro n _; exact holds_taut q
  | node l a b r ihl ihr =>
    intro n h
    show holds q (cond (Nat.ble n 1) (a, b)
      (cond (Nat.beq (Nat.land n 1) 0) (Tr.get l (Nat.shiftRight n 1)) (Tr.get r (Nat.shiftRight n 1))))
    cases Nat.ble n 1
    · cases Nat.beq (Nat.land n 1) 0
      · exact ihr _ h.2.2
      · exact ihl _ h.1
    · exact h.2.1

theorem set_allT (q : Nat) (x y : Nat) (hc : holds q (x, y)) :
    ∀ (t : Tr) (n : Nat), allT q t → allT q (Tr.set t n x y) := by
  intro t
  induction t with
  | nil => intro n _; exact trivial
  | node l a b r ihl ihr =>
    intro n h
    show allT q (cond (Nat.ble n 1) (Tr.node l x y r)
      (cond (Nat.beq (Nat.land n 1) 0) (Tr.node (Tr.set l (Nat.shiftRight n 1) x y) a b r)
        (Tr.node l a b (Tr.set r (Nat.shiftRight n 1) x y))))
    cases Nat.ble n 1
    · cases Nat.beq (Nat.land n 1) 0
      · exact ⟨h.1, h.2.1, ihr _ h.2.2⟩
      · exact ⟨ihl _ h.1, h.2.1, h.2.2⟩
    · exact ⟨h.1, hc, h.2.2⟩

theorem full_allT (q : Nat) : ∀ d, allT q (Tr.full d) := by
  intro d
  induction d with
  | zero => exact trivial
  | succ d ih => exact ⟨ih, holds_taut q, ih⟩

theorem testBit_shl_add (x off v : Nat) : (x <<< off).testBit (off+v) = x.testBit v := by
  simp [Nat.testBit_shiftLeft]

def rmask (U i sd r : Nat) : Nat :=
  if r < 8 then 2^(16*i+8*sd+r) else 2^(48+6*i+3*sd+(r-8)) ||| 2^(Gx U (r-8))
def rokb (U i r : Nat) : Bool := if r < 8 then U.testBit r else decide (r - 8 < i)

def aGL (U i r0 r1 : Nat) : Nat × Nat :=
  if i < 3 ∧ rokb U i r0 = true ∧ rokb U i r1 = true then (2^(Gx U i), rmask U i 0 r0 ||| rmask U i 1 r1) else taut
def aGU (U i sd x : Nat) : Nat × Nat :=
  if i < 3 then
    (((U % 2^8) <<< (16*i+8*sd)) ||| (((2^i-1) ^^^ (x % 2^i)) <<< (48+6*i+3*sd)) ||| ((x % 2^i) <<< (Gx U 0)),
      2^(Gx U i)) else taut
def aLX (i t : Nat) : Nat × Nat :=
  if i < 3 ∧ t < 8+i then (2^(idx i 0 t), 2^(idx i 1 t) ||| 2^(Px i t)) else taut
def aLE0 (i t : Nat) : Nat × Nat :=
  if i < 3 ∧ t < 8+i then (2^(Px i (t+1)) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t), 2^(Px i t)) else taut
def aLE1 (i t : Nat) : Nat × Nat :=
  if i < 3 ∧ t < 8+i then (2^(Px i (t+1)), 2^(Px i t) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)) else taut
def aP0 (i : Nat) : Nat × Nat :=
  if i < 3 then (2^(Px i 0), 0) else taut
def aRV (ms U x : Nat) : Nat × Nat :=
  if ms.testBit U = true ∧ x < 8 ∧ U.testBit x = true then (0, 2^(69+x)) else taut
def aRG (ms U x : Nat) : Nat × Nat :=
  if ms.testBit U = true ∧ x < 3 then (0, 2^(66+x) ||| 2^(Gx U x)) else taut
def aAC (ms U u x : Nat) : Nat × Nat :=
  if ms.testBit U = true ∧ U.testBit u = false then
    ((((U ||| 2^u) % 2^8) <<< 69) ||| (((2^3-1) ^^^ (x % 2^3)) <<< 66) |||
      ((x % 2^3) <<< (Gx (U ||| 2^u) 0)), 0)
  else taut

def tb (m n : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 1

theorem tb_eq (m n : Nat) : tb m n = m.testBit n := by
  unfold tb Nat.testBit
  show Nat.beq (1 &&& (m >>> n)) 1 = (1 &&& (m >>> n) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> n) with h | h <;> rw [h] <;> rfl

theorem blt_dec (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

def fG (U i : Nat) : Nat := Nat.add (Nat.add 77 (Nat.mul U 3)) i
def fP (i t : Nat) : Nat := Nat.add (Nat.add 845 (Nat.mul 16 i)) t
theorem fG_eq (U i : Nat) : fG U i = Gx U i := rfl
theorem fP_eq (i t : Nat) : fP i t = Px i t := rfl

def fidx (i sd t : Nat) : Nat :=
  cond (Nat.blt t 8) (Nat.add (Nat.add (Nat.mul 16 i) (Nat.mul 8 sd)) t)
    (Nat.add (Nat.add (Nat.add 48 (Nat.mul 6 i)) (Nat.mul 3 sd)) (Nat.sub t 8))
theorem fidx_eq (i sd t : Nat) : fidx i sd t = idx i sd t := by
  unfold fidx idx; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]

def frmask (U i sd r : Nat) : Nat :=
  cond (Nat.blt r 8) (Nat.pow 2 (Nat.add (Nat.add (Nat.mul 16 i) (Nat.mul 8 sd)) r))
    (Nat.lor (Nat.pow 2 (Nat.add (Nat.add (Nat.add 48 (Nat.mul 6 i)) (Nat.mul 3 sd)) (Nat.sub r 8)))
      (Nat.pow 2 (fG U (Nat.sub r 8))))
theorem frmask_eq (U i sd r : Nat) : frmask U i sd r = rmask U i sd r := by
  unfold frmask rmask; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
def frok (U i r : Nat) : Bool := cond (Nat.blt r 8) (tb U r) (Nat.blt (Nat.sub r 8) i)
theorem frok_eq (U i r : Nat) : frok U i r = rokb U i r := by
  unfold frok rokb; rw [Bool.cond_eq_ite]
  refine if_congr ?_ (tb_eq _ _) (blt_dec _ _)
  simp [Nat.blt_eq]

def fGL (U i r0 r1 : Nat) : Nat × Nat :=
  cond (and (Nat.blt i 3) (and (frok U i r0) (frok U i r1)))
    (Nat.pow 2 (fG U i), Nat.lor (frmask U i 0 r0) (frmask U i 1 r1)) taut
def fGU (U i sd x : Nat) : Nat × Nat :=
  cond (Nat.blt i 3)
    (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.mod U 256) (Nat.add (Nat.mul 16 i) (Nat.mul 8 sd)))
        (Nat.shiftLeft (Nat.xor (Nat.sub (Nat.pow 2 i) 1) (Nat.mod x (Nat.pow 2 i)))
          (Nat.add (Nat.add 48 (Nat.mul 6 i)) (Nat.mul 3 sd))))
        (Nat.shiftLeft (Nat.mod x (Nat.pow 2 i)) (fG U 0)),
      Nat.pow 2 (fG U i)) taut
def fLX (i t : Nat) : Nat × Nat :=
  cond (and (Nat.blt i 3) (Nat.blt t (Nat.add 8 i)))
    (Nat.pow 2 (fidx i 0 t), Nat.lor (Nat.pow 2 (fidx i 1 t)) (Nat.pow 2 (fP i t))) taut
def fLE0 (i t : Nat) : Nat × Nat :=
  cond (and (Nat.blt i 3) (Nat.blt t (Nat.add 8 i)))
    (Nat.lor (Nat.lor (Nat.pow 2 (fP i (Nat.add t 1))) (Nat.pow 2 (fidx i 0 t))) (Nat.pow 2 (fidx i 1 t)),
      Nat.pow 2 (fP i t)) taut
def fLE1 (i t : Nat) : Nat × Nat :=
  cond (and (Nat.blt i 3) (Nat.blt t (Nat.add 8 i)))
    (Nat.pow 2 (fP i (Nat.add t 1)),
      Nat.lor (Nat.lor (Nat.pow 2 (fP i t)) (Nat.pow 2 (fidx i 0 t))) (Nat.pow 2 (fidx i 1 t))) taut
def fP0 (i : Nat) : Nat × Nat := cond (Nat.blt i 3) (Nat.pow 2 (fP i 0), 0) taut
def fRV (ms U x : Nat) : Nat × Nat :=
  cond (and (tb ms U) (and (Nat.blt x 8) (tb U x))) (0, Nat.pow 2 (Nat.add 69 x)) taut
def fRG (ms U x : Nat) : Nat × Nat :=
  cond (and (tb ms U) (Nat.blt x 3)) (0, Nat.lor (Nat.pow 2 (Nat.add 66 x)) (Nat.pow 2 (fG U x))) taut
def fAC (ms U u x : Nat) : Nat × Nat :=
  cond (and (tb ms U) (not (tb U u)))
    (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.mod (Nat.lor U (Nat.pow 2 u)) 256) 69)
        (Nat.shiftLeft (Nat.xor (Nat.sub (Nat.pow 2 3) 1) (Nat.mod x (Nat.pow 2 3))) 66))
        (Nat.shiftLeft (Nat.mod x (Nat.pow 2 3)) (fG (Nat.lor U (Nat.pow 2 u)) 0)), 0) taut

theorem fGL_eq (U i r0 r1 : Nat) : fGL U i r0 r1 = aGL U i r0 r1 := by
  unfold fGL aGL; rw [Bool.cond_eq_ite]
  simp only [frmask_eq, frok_eq]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
theorem fGU_eq (U i sd x : Nat) : fGU U i sd x = aGU U i sd x := by
  unfold fGU aGU; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
theorem fLX_eq (i t : Nat) : fLX i t = aLX i t := by
  unfold fLX aLX; rw [Bool.cond_eq_ite]
  simp only [fidx_eq]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
theorem fLE0_eq (i t : Nat) : fLE0 i t = aLE0 i t := by
  unfold fLE0 aLE0; rw [Bool.cond_eq_ite]
  simp only [fidx_eq]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
theorem fLE1_eq (i t : Nat) : fLE1 i t = aLE1 i t := by
  unfold fLE1 aLE1; rw [Bool.cond_eq_ite]
  simp only [fidx_eq]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
theorem fP0_eq (i : Nat) : fP0 i = aP0 i := by
  unfold fP0 aP0; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq]
theorem fRV_eq (ms U x : Nat) : fRV ms U x = aRV ms U x := by
  unfold fRV aRV; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq, tb_eq]
theorem fRG_eq (ms U x : Nat) : fRG ms U x = aRG ms U x := by
  unfold fRG aRG; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [Nat.blt_eq, tb_eq]
theorem fAC_eq (ms U u x : Nat) : fAC ms U u x = aAC ms U u x := by
  unfold fAC aAC; rw [Bool.cond_eq_ite]
  refine if_congr ?_ rfl rfl
  simp [tb_eq]

def xGL (code : Nat) : Nat × Nat :=
  fGL (Nat.land (Nat.shiftRight code 3) 255) (Nat.land (Nat.shiftRight code 11) 3)
    (Nat.land (Nat.shiftRight code 13) 15) (Nat.land (Nat.shiftRight code 17) 15)
def xGU (code : Nat) : Nat × Nat :=
  fGU (Nat.land (Nat.shiftRight code 3) 255) (Nat.land (Nat.shiftRight code 11) 3)
    (Nat.land (Nat.shiftRight code 13) 1) (Nat.land (Nat.shiftRight code 14) 15)
def xLX (code : Nat) : Nat × Nat :=
  fLX (Nat.land (Nat.shiftRight code 11) 3) (Nat.land (Nat.shiftRight code 13) 15)
def xLE0 (code : Nat) : Nat × Nat :=
  fLE0 (Nat.land (Nat.shiftRight code 11) 3) (Nat.land (Nat.shiftRight code 13) 15)
def xLE1 (code : Nat) : Nat × Nat :=
  fLE1 (Nat.land (Nat.shiftRight code 11) 3) (Nat.land (Nat.shiftRight code 13) 15)
def xRV (ms code : Nat) : Nat × Nat :=
  cond (Nat.blt (Nat.land (Nat.shiftRight code 14) 15) 8)
    (fRV ms (Nat.land (Nat.shiftRight code 3) 255) (Nat.land (Nat.shiftRight code 14) 15))
    (fP0 (Nat.sub (Nat.land (Nat.shiftRight code 14) 15) 8))
def xRG (ms code : Nat) : Nat × Nat :=
  fRG ms (Nat.land (Nat.shiftRight code 3) 255) (Nat.land (Nat.shiftRight code 14) 15)
def xAC (ms code : Nat) : Nat × Nat :=
  fAC ms (Nat.land (Nat.shiftRight code 3) 255) (Nat.land (Nat.shiftRight code 11) 7)
    (Nat.land (Nat.shiftRight code 14) 15)

def ax (ms code : Nat) : Nat × Nat :=
  cond (tb code 2)
    (cond (tb code 1) (cond (tb code 0) (xAC ms code) (xRG ms code))
      (cond (tb code 0) (xRV ms code) (xLE1 code)))
    (cond (tb code 1) (cond (tb code 0) (xLE0 code) (xLX code))
      (cond (tb code 0) (xGU code) (xGL code)))

section sound
variable (p ms : Nat)

theorem reason_sound (U i sd r : Nat) (hU : U < 256) (hi : i < 3) (hsd : sd < 2) (hok : rokb U i r = true) :
    sideM p (GM p U 3) U i sd = true ∨
      ∃ k, (rmask U i sd r).testBit k = true ∧ (qOf p).testBit k = false := by
  unfold rokb at hok
  unfold rmask
  split at hok
  next hr =>
    rw [ite_eq_left hr]
    cases hb : p.testBit (16*i+8*sd+r)
    · exact Or.inr ⟨_, Nat.testBit_two_pow_self, by rw [q_low p _ (by omega)]; exact hb⟩
    · exact Or.inl ((sideM_iff p _ U i sd).2 (Or.inl ⟨r, hr, hb, hok⟩))
  next hr =>
    rw [ite_eq_right hr]
    have hj : r - 8 < i := by simpa using hok
    cases hb : p.testBit (48+6*i+3*sd+(r-8))
    · exact Or.inr ⟨48+6*i+3*sd+(r-8), by rw [Nat.testBit_or, Nat.testBit_two_pow_self]; rfl,
        by rw [q_low p _ (by omega)]; exact hb⟩
    · cases hg : (GM p U 3).testBit (r-8)
      · exact Or.inr ⟨Gx U (r-8), by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true],
          by rw [q_G p U _ hU (by omega)]; exact hg⟩
      · exact Or.inl ((sideM_iff p _ U i sd).2 (Or.inr ⟨r-8, hj, hb, hg⟩))

theorem aGL_sound (U i r0 r1 : Nat) (hU : U < 256) : holds (qOf p) (aGL U i r0 r1) := by
  unfold aGL
  split
  next h =>
    obtain ⟨hi, h0, h1⟩ := h
    rcases reason_sound p U i 0 r0 hU hi (by omega) h0 with s0 | ⟨k, hk1, hk2⟩
    · rcases reason_sound p U i 1 r1 hU hi (by omega) h1 with s1 | ⟨k, hk1, hk2⟩
      · refine holds_pos _ _ (Gx U i) Nat.testBit_two_pow_self ?_
        rw [q_G p U i hU hi, gv_eq p U i hi, s0, s1]; rfl
      · exact holds_neg _ _ k (by show (rmask U i 0 r0 ||| rmask U i 1 r1).testBit k = true
                                  rw [Nat.testBit_or, hk1, Bool.or_true]) hk2
    · exact holds_neg _ _ k (by show (rmask U i 0 r0 ||| rmask U i 1 r1).testBit k = true
                                rw [Nat.testBit_or, hk1]; rfl) hk2
  next => exact holds_taut _

theorem aGU_sound (U i sd x : Nat) (hU : U < 256) (hsd : sd < 2) : holds (qOf p) (aGU U i sd x) := by
  unfold aGU
  split
  next hi =>
    cases hg : (GM p U 3).testBit i
    · exact holds_neg _ _ (Gx U i) Nat.testBit_two_pow_self (by rw [q_G p U i hU hi]; exact hg)
    · rw [gv_eq p U i hi, Bool.and_eq_true] at hg
      have hs : sideM p (GM p U 3) U i sd = true := by
        have : sd = 0 ∨ sd = 1 := by omega
        rcases this with rfl | rfl
        · exact hg.1
        · exact hg.2
      rw [sideM_iff] at hs
      rcases hs with ⟨v, hv, hb, hUv⟩ | ⟨j, hj, hb, hg'⟩
      · refine holds_pos _ _ (16*i+8*sd+v) ?_ (by rw [q_low p _ (by omega)]; exact hb)
        show (((U % 2^8) <<< (16*i+8*sd)) ||| (((2^i-1) ^^^ (x % 2^i)) <<< (48+6*i+3*sd)) |||
          ((x % 2^i) <<< (Gx U 0))).testBit (16*i+8*sd+v) = true
        rw [Nat.testBit_or, Nat.testBit_or, testBit_shl_add, Nat.testBit_mod_two_pow]
        simp [hv, hUv]
      · cases hc : (x % 2^i).testBit j
        · refine holds_pos _ _ (48+6*i+3*sd+j) ?_ (by rw [q_low p _ (by omega)]; exact hb)
          show (((U % 2^8) <<< (16*i+8*sd)) ||| (((2^i-1) ^^^ (x % 2^i)) <<< (48+6*i+3*sd)) |||
            ((x % 2^i) <<< (Gx U 0))).testBit (48+6*i+3*sd+j) = true
          rw [Nat.testBit_or, Nat.testBit_or, testBit_shl_add (((2^i-1) ^^^ (x % 2^i))), Nat.testBit_xor,
            Nat.testBit_two_pow_sub_one, hc]
          simp [hj]
        · have e : Gx U j = Gx U 0 + j := by unfold Gx; omega
          refine holds_pos _ _ (Gx U j) ?_ (by rw [q_G p U j hU (by omega)]; exact hg')
          show (((U % 2^8) <<< (16*i+8*sd)) ||| (((2^i-1) ^^^ (x % 2^i)) <<< (48+6*i+3*sd)) |||
            ((x % 2^i) <<< (Gx U 0))).testBit (Gx U j) = true
          rw [e, Nat.testBit_or, testBit_shl_add (x % 2^i), hc, Bool.or_true]
  next => exact holds_taut _

theorem aP0_sound (i : Nat) : holds (qOf p) (aP0 i) := by
  unfold aP0
  split
  next hi => exact holds_pos _ _ (Px i 0) Nat.testBit_two_pow_self (by rw [q_P p i 0 hi (by omega)]; rfl)
  next => exact holds_taut _

theorem eqp_succ (i t : Nat) : eqp p i (t+1) = (eqp p i t && (p.testBit (idx i 0 t) == p.testBit (idx i 1 t))) := rfl

theorem aLE0_sound (i t : Nat) : holds (qOf p) (aLE0 i t) := by
  unfold aLE0
  split
  next h =>
    obtain ⟨hi, ht⟩ := h
    cases he : eqp p i t
    · exact holds_neg _ _ (Px i t) Nat.testBit_two_pow_self (by rw [q_P p i t hi (by omega)]; exact he)
    · cases hx : p.testBit (idx i 0 t)
      · cases hy : p.testBit (idx i 1 t)
        · refine holds_pos _ _ (Px i (t+1)) ?_ (by rw [q_P p i (t+1) hi (by omega), eqp_succ, he, hx, hy]; rfl)
          show (2^(Px i (t+1)) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)).testBit (Px i (t+1)) = true
          rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]; rfl
        · refine holds_pos _ _ (idx i 1 t) ?_ (by rw [q_low p _ (idx_lt i 1 t hi (by omega) ht)]; exact hy)
          show (2^(Px i (t+1)) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)).testBit (idx i 1 t) = true
          rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
      · refine holds_pos _ _ (idx i 0 t) ?_ (by rw [q_low p _ (idx_lt i 0 t hi (by omega) ht)]; exact hx)
        show (2^(Px i (t+1)) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)).testBit (idx i 0 t) = true
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]; rfl
  next => exact holds_taut _

theorem aLE1_sound (i t : Nat) : holds (qOf p) (aLE1 i t) := by
  unfold aLE1
  split
  next h =>
    obtain ⟨hi, ht⟩ := h
    cases he : eqp p i t
    · refine holds_neg _ _ (Px i t) ?_ (by rw [q_P p i t hi (by omega)]; exact he)
      show (2^(Px i t) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)).testBit (Px i t) = true
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]; rfl
    · cases hx : p.testBit (idx i 0 t)
      · refine holds_neg _ _ (idx i 0 t) ?_ (by rw [q_low p _ (idx_lt i 0 t hi (by omega) ht)]; exact hx)
        show (2^(Px i t) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)).testBit (idx i 0 t) = true
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]; rfl
      · cases hy : p.testBit (idx i 1 t)
        · refine holds_neg _ _ (idx i 1 t) ?_ (by rw [q_low p _ (idx_lt i 1 t hi (by omega) ht)]; exact hy)
          show (2^(Px i t) ||| 2^(idx i 0 t) ||| 2^(idx i 1 t)).testBit (idx i 1 t) = true
          rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
        · exact holds_pos _ _ (Px i (t+1)) Nat.testBit_two_pow_self
            (by rw [q_P p i (t+1) hi (by omega), eqp_succ, he, hx, hy]; rfl)
  next => exact holds_taut _

variable (Hsym : ∀ i, i < 3 → ∀ t, t < 8+i →
  (∀ s, s < t → p.testBit (idx i 0 s) = p.testBit (idx i 1 s)) →
  p.testBit (idx i 1 t) = true → p.testBit (idx i 0 t) = true)

include Hsym in
theorem aLX_sound (i t : Nat) : holds (qOf p) (aLX i t) := by
  unfold aLX
  split
  next h =>
    obtain ⟨hi, ht⟩ := h
    cases hy : p.testBit (idx i 1 t)
    · refine holds_neg _ _ (idx i 1 t) ?_ (by rw [q_low p _ (idx_lt i 1 t hi (by omega) ht)]; exact hy)
      show (2^(idx i 1 t) ||| 2^(Px i t)).testBit (idx i 1 t) = true
      rw [Nat.testBit_or, Nat.testBit_two_pow_self]; rfl
    · cases he : eqp p i t
      · refine holds_neg _ _ (Px i t) ?_ (by rw [q_P p i t hi (by omega)]; exact he)
        show (2^(idx i 1 t) ||| 2^(Px i t)).testBit (Px i t) = true
        rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
      · exact holds_pos _ _ (idx i 0 t) Nat.testBit_two_pow_self
          (by rw [q_low p _ (idx_lt i 0 t hi (by omega) ht)]
              exact Hsym i hi t ht ((eqp_iff p i t).1 he) hy)
  next => exact holds_taut _

variable (Hrej : ∀ U, U < 256 → ms.testBit U = true → evM p U = false)
variable (Hacc : ∀ U u, U < 256 → u < 8 → ms.testBit U = true → U.testBit u = false →
  evM p (U ||| 2^u) = true)

include Hrej in
theorem aRV_sound (U x : Nat) (hU : U < 256) : holds (qOf p) (aRV ms U x) := by
  unfold aRV
  split
  next h =>
    obtain ⟨hms, hx, hUx⟩ := h
    have hf := Hrej U hU hms
    cases hb : p.testBit (69+x)
    · exact holds_neg _ _ (69+x) Nat.testBit_two_pow_self (by rw [q_low p _ (by omega)]; exact hb)
    · have : evM p U = true := (evM_iff p U).2 (Or.inl ⟨x, hx, hb, hUx⟩)
      rw [hf] at this; cases this
  next => exact holds_taut _

include Hrej in
theorem aRG_sound (U x : Nat) (hU : U < 256) : holds (qOf p) (aRG ms U x) := by
  unfold aRG
  split
  next h =>
    obtain ⟨hms, hx⟩ := h
    have hf := Hrej U hU hms
    cases hb : p.testBit (66+x)
    · exact holds_neg _ _ (66+x)
        (by show (2^(66+x) ||| 2^(Gx U x)).testBit _ = true
            rw [Nat.testBit_or, Nat.testBit_two_pow_self]; rfl)
        (by rw [q_low p _ (by omega)]; exact hb)
    · cases hg : (GM p U 3).testBit x
      · exact holds_neg _ _ (Gx U x)
          (by show (2^(66+x) ||| 2^(Gx U x)).testBit _ = true
              rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true])
          (by rw [q_G p U x hU hx]; exact hg)
      · have : evM p U = true := (evM_iff p U).2 (Or.inr ⟨x, hx, hb, hg⟩)
        rw [hf] at this; cases this
  next => exact holds_taut _

include Hacc in
theorem aAC_sound (U u x : Nat) (hU : U < 256) (hu : u < 8) : holds (qOf p) (aAC ms U u x) := by
  unfold aAC
  split
  next h =>
    obtain ⟨hms, hUu⟩ := h
    have ht := Hacc U u hU hu hms hUu
    have hU' : U ||| 2^u < 256 := by
      have h1 : U < 2^8 := hU
      have h2 : 2^u < 2^8 := Nat.pow_lt_pow_right (by omega) hu
      exact Nat.or_lt_two_pow h1 h2
    rw [evM_iff] at ht
    rcases ht with ⟨v, hv, hb, hUv⟩ | ⟨j, hj, hb, hg⟩
    · refine holds_pos _ _ (69+v) ?_ (by rw [q_low p _ (by omega)]; exact hb)
      show ((((U ||| 2^u) % 2^8) <<< 69) ||| (((2^3-1) ^^^ (x % 2^3)) <<< 66) |||
        ((x % 2^3) <<< (Gx (U ||| 2^u) 0))).testBit (69+v) = true
      rw [Nat.testBit_or, Nat.testBit_or, testBit_shl_add, Nat.testBit_mod_two_pow]
      simp [hv, hUv]
    · cases hc : (x % 2^3).testBit j
      · refine holds_pos _ _ (66+j) ?_ (by rw [q_low p _ (by omega)]; exact hb)
        show ((((U ||| 2^u) % 2^8) <<< 69) ||| (((2^3-1) ^^^ (x % 2^3)) <<< 66) |||
          ((x % 2^3) <<< (Gx (U ||| 2^u) 0))).testBit (66+j) = true
        rw [Nat.testBit_or, Nat.testBit_or, testBit_shl_add (((2^3-1) ^^^ (x % 2^3))), Nat.testBit_xor,
          Nat.testBit_two_pow_sub_one, hc]
        simp [hj]
      · have e : Gx (U ||| 2^u) j = Gx (U ||| 2^u) 0 + j := by unfold Gx; omega
        refine holds_pos _ _ (Gx (U ||| 2^u) j) ?_ (by rw [q_G p _ j hU' hj]; exact hg)
        show ((((U ||| 2^u) % 2^8) <<< 69) ||| (((2^3-1) ^^^ (x % 2^3)) <<< 66) |||
          ((x % 2^3) <<< (Gx (U ||| 2^u) 0))).testBit (Gx (U ||| 2^u) j) = true
        rw [e, Nat.testBit_or, testBit_shl_add (x % 2^3), hc, Bool.or_true]
  next => exact holds_taut _

include Hsym Hrej Hacc in
theorem ax_sound (code : Nat) : holds (qOf p) (ax ms code) := by
  have hU : Nat.land (Nat.shiftRight code 3) 255 < 256 := Nat.lt_succ_of_le Nat.and_le_right
  have hsd : Nat.land (Nat.shiftRight code 13) 1 < 2 := Nat.lt_succ_of_le Nat.and_le_right
  have hu : Nat.land (Nat.shiftRight code 11) 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  unfold ax
  cases tb code 2 <;> cases tb code 1 <;> cases tb code 0 <;> simp only [Bool.cond_true, Bool.cond_false]
  · unfold xGL; rw [fGL_eq]; exact aGL_sound p _ _ _ _ hU
  · unfold xGU; rw [fGU_eq]; exact aGU_sound p _ _ _ _ hU hsd
  · unfold xLX; rw [fLX_eq]; exact aLX_sound p Hsym _ _
  · unfold xLE0; rw [fLE0_eq]; exact aLE0_sound p _ _
  · unfold xLE1; rw [fLE1_eq]; exact aLE1_sound p _ _
  · unfold xRV
    cases Nat.blt (Nat.land (Nat.shiftRight code 14) 15) 8
    · simp only [Bool.cond_false]; rw [fP0_eq]; exact aP0_sound p _
    · simp only [Bool.cond_true]; rw [fRV_eq]; exact aRV_sound p ms Hrej _ _ hU
  · unfold xRG; rw [fRG_eq]; exact aRG_sound p ms Hrej _ _ hU
  · unfold xAC; rw [fAC_eq]; exact aAC_sound p ms Hacc _ _ _ hU hu

end sound

structure St where
  db : Tr
  nid : Nat
  cp : Nat
  cn : Nat
  fresh : Bool
  done : Bool

noncomputable def hint (ms : Nat) (db : Tr) (tok : Nat) : Nat × Nat :=
  cond (tb tok 0) (ax ms (Nat.shiftRight tok 1)) (Tr.get db (Nat.shiftRight tok 1))

noncomputable def stepEnd (db : Tr) (nid cp cn : Nat) (done : Bool) : St :=
  cond (Nat.beq (Tr.get (Tr.set db nid cp cn) nid).1 cp)
    (cond (Nat.beq (Nat.lor cp cn) 0)
      (St.mk (Tr.set db nid cp cn) (Nat.succ nid) 1 1 true true)
      (St.mk (Tr.set db nid cp cn) (Nat.succ nid) 1 1 true done))
    (St.mk db nid 1 1 true done)

noncomputable def stepTok (ms : Nat) (db : Tr) (nid cp cn : Nat) (fresh done : Bool) (tok : Nat) : St :=
  cond fresh
    (Prod.rec (motive := fun _ => St) (fun a b => St.mk db nid a b false done) (hint ms db tok))
    (Prod.rec (motive := fun _ => St) (fun a b => St.mk db nid a b false done)
      (resolve (cp, cn) (hint ms db tok)))

noncomputable def step (ms : Nat) (st : St) (tok : Nat) : St :=
  St.rec (motive := fun _ => St) (fun db nid cp cn fresh done =>
    cond (Nat.beq tok 0) (stepEnd db nid cp cn done) (stepTok ms db nid cp cn fresh done tok)) st

def Inv (q : Nat) (st : St) : Prop :=
  allT q st.db ∧ holds q (st.cp, st.cn) ∧ (st.done = true → False)

theorem step_inv (q ms : Nat) (hax : ∀ code, holds q (ax ms code)) (st : St) (tok : Nat)
    (h : Inv q st) : Inv q (step ms st tok) := by
  obtain ⟨db, nid, cp, cn, fresh, done⟩ := st
  obtain ⟨h1, h2, h3⟩ := h
  have hh : holds q (hint ms db tok) := by
    unfold hint
    cases tb tok 0
    · exact get_holds q db _ h1
    · exact hax _
  show Inv q (cond (Nat.beq tok 0) (stepEnd db nid cp cn done) (stepTok ms db nid cp cn fresh done tok))
  cases Nat.beq tok 0
  · show Inv q (stepTok ms db nid cp cn fresh done tok)
    unfold stepTok
    cases fresh
    · have hr := resolve_sound q (cp, cn) _ h2 hh
      generalize resolve (cp, cn) (hint ms db tok) = c at hr
      obtain ⟨a, b⟩ := c
      exact ⟨h1, hr, h3⟩
    · generalize hint ms db tok = c at hh
      obtain ⟨a, b⟩ := c
      exact ⟨h1, hh, h3⟩
  · show Inv q (stepEnd db nid cp cn done)
    unfold stepEnd
    cases Nat.beq (Tr.get (Tr.set db nid cp cn) nid).1 cp
    · exact ⟨h1, holds_taut q, h3⟩
    · cases he : Nat.beq (Nat.lor cp cn) 0
      · exact ⟨set_allT q cp cn h2 db nid h1, holds_taut q, h3⟩
      · exfalso
        have he' : cp ||| cn = 0 := Nat.eq_of_beq_eq_true he
        obtain ⟨k, hk | hk⟩ := h2
        · have h4 : (cp ||| cn).testBit k = true := by rw [Nat.testBit_or, hk.1]; rfl
          rw [he'] at h4; simp at h4
        · have h4 : (cp ||| cn).testBit k = true := by rw [Nat.testBit_or, hk.1, Bool.or_true]
          rw [he'] at h4; simp at h4

noncomputable def eat (ms cnt x : Nat) (st : St) : St :=
  Nat.rec (motive := fun _ => Nat → St → St) (fun _ st => st)
    (fun _ ih x st => ih (Nat.shiftRight x 24) (step ms st (Nat.land x 16777215))) cnt x st

theorem eat_inv (q ms : Nat) (hax : ∀ code, holds q (ax ms code)) :
    ∀ (n x : Nat) (st : St), Inv q st → Inv q (eat ms n x st) := by
  intro n
  induction n with
  | zero => intro x st h; exact h
  | succ n ih => intro x st h; exact ih _ _ (step_inv q ms hax st _ h)

noncomputable def check (ms cnt : Nat) (prog : List Nat) : Bool :=
  (prog.foldl (fun st x => eat ms cnt x st) (St.mk (Tr.full 14) 1 1 1 true false)).done

theorem foldl_inv (q ms cnt : Nat) (hax : ∀ code, holds q (ax ms code)) :
    ∀ (prog : List Nat) (st : St), Inv q st → Inv q (prog.foldl (fun st x => eat ms cnt x st) st) := by
  intro prog
  induction prog with
  | nil => intro st h; exact h
  | cons x xs ih => intro st h; exact ih _ (eat_inv q ms hax cnt x st h)

theorem core (p ms : Nat)
    (Hsym : ∀ i, i < 3 → ∀ t, t < 8+i →
      (∀ s, s < t → p.testBit (idx i 0 s) = p.testBit (idx i 1 s)) →
      p.testBit (idx i 1 t) = true → p.testBit (idx i 0 t) = true)
    (Hrej : ∀ U, U < 256 → ms.testBit U = true → evM p U = false)
    (Hacc : ∀ U u, U < 256 → u < 8 → ms.testBit U = true → U.testBit u = false →
      evM p (U ||| 2^u) = true)
    (cnt : Nat) (prog : List Nat) (h : check ms cnt prog = true) : False := by
  have hinv := foldl_inv (qOf p) ms cnt (ax_sound p ms Hsym Hrej Hacc) prog (St.mk (Tr.full 14) 1 1 1 true false)
    ⟨full_allT _ 14, holds_taut _, by intro h; cases h⟩
  exact hinv.2.2 h

section link
variable (C : AndCountCircuit 8) (fl : Nat → Bool)

def SV (i sd v : Nat) : Bool :=
  if h : i < C.size ∧ v < 8 then
    (if sd = 0 then decide ((⟨v, h.2⟩ : Fin 8) ∈ C.leftVars ⟨i, h.1⟩)
     else decide ((⟨v, h.2⟩ : Fin 8) ∈ C.rightVars ⟨i, h.1⟩))
  else false

def SG (i sd j : Nat) : Bool :=
  if h : i < C.size ∧ j < C.size then
    (if sd = 0 then decide ((⟨j, h.2⟩ : Fin C.size) ∈ C.leftGates ⟨i, h.1⟩)
     else decide ((⟨j, h.2⟩ : Fin C.size) ∈ C.rightGates ⟨i, h.1⟩))
  else false

def OGb (j : Nat) : Bool := if h : j < C.size then decide ((⟨j, h⟩ : Fin C.size) ∈ C.outGates) else false
def OVb (v : Nat) : Bool := if h : v < 8 then decide ((⟨v, h⟩ : Fin 8) ∈ C.outVars) else false

def fx (i sd : Nat) : Nat := if fl i = true then 1 - sd else sd

def pdec (k : Nat) : Bool :=
  if k < 48 then SV C (k / 16) (fx fl (k / 16) (k % 16 / 8)) (k % 8)
  else if k < 66 then SG C ((k - 48) / 6) (fx fl ((k - 48) / 6) ((k - 48) % 6 / 3)) ((k - 48) % 3)
  else if k < 69 then OGb C (k - 66) else OVb C (k - 69)

def pOf : Nat := mk (pdec C fl) 77

theorem p_bv (i sd v : Nat) (hi : i < 3) (hsd : sd < 2) (hv : v < 8) :
    (pOf C fl).testBit (16*i+8*sd+v) = SV C i (fx fl i sd) v := by
  unfold pOf
  rw [testBit_mk]
  have h1 : 16*i+8*sd+v < 77 := by omega
  have h2 : 16*i+8*sd+v < 48 := by omega
  have h3 : (16*i+8*sd+v) / 16 = i := by omega
  have h4 : (16*i+8*sd+v) % 16 / 8 = sd := by omega
  have h5 : (16*i+8*sd+v) % 8 = v := by omega
  simp only [pdec, h1, h2, h3, h4, h5, decide_true, Bool.true_and, ite_true]

theorem p_bg (i sd j : Nat) (hi : i < 3) (hsd : sd < 2) (hj : j < 3) :
    (pOf C fl).testBit (48+6*i+3*sd+j) = SG C i (fx fl i sd) j := by
  unfold pOf
  rw [testBit_mk]
  have h1 : 48+6*i+3*sd+j < 77 := by omega
  have h2 : ¬ (48+6*i+3*sd+j < 48) := by omega
  have h2' : 48+6*i+3*sd+j < 66 := by omega
  have h3 : (48+6*i+3*sd+j - 48) / 6 = i := by omega
  have h4 : (48+6*i+3*sd+j - 48) % 6 / 3 = sd := by omega
  have h5 : (48+6*i+3*sd+j - 48) % 3 = j := by omega
  simp only [pdec, h1, h2, h2', h3, h4, h5, decide_true, Bool.true_and, ite_true, ite_false]

theorem p_og (j : Nat) (hj : j < 3) : (pOf C fl).testBit (66+j) = OGb C j := by
  unfold pOf
  rw [testBit_mk]
  have h1 : 66+j < 77 := by omega
  have h2 : ¬ (66+j < 48) := by omega
  have h3 : ¬ (66+j < 66) := by omega
  have h4 : 66+j < 69 := by omega
  have h5 : 66+j - 66 = j := by omega
  simp only [pdec, h1, h2, h3, h4, h5, decide_true, Bool.true_and, ite_true, ite_false]

theorem p_ov (v : Nat) (hv : v < 8) : (pOf C fl).testBit (69+v) = OVb C v := by
  unfold pOf
  rw [testBit_mk]
  have h1 : 69+v < 77 := by omega
  have h2 : ¬ (69+v < 48) := by omega
  have h3 : ¬ (69+v < 66) := by omega
  have h4 : ¬ (69+v < 69) := by omega
  have h5 : 69+v - 69 = v := by omega
  simp only [pdec, h1, h2, h3, h4, h5, decide_true, Bool.true_and, ite_false]

def toSet (U : Nat) : Finset (Fin 8) := Finset.univ.filter (fun v => U.testBit v.val = true)

theorem mem_toSet (U : Nat) (v : Fin 8) : v ∈ toSet U ↔ U.testBit v.val = true := by
  simp [toSet]

def sideC (U : Finset (Fin 8)) (val : Fin C.size → Bool) (i : Fin C.size) (sd : Nat) : Bool :=
  if sd = 0 then AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i val
  else AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i val

theorem sideC_iff (U : Nat) (val : Fin C.size → Bool) (i : Fin C.size) (sd : Nat) :
    sideC C (toSet U) val i sd = true ↔
      (∃ v, v < 8 ∧ SV C i.val sd v = true ∧ U.testBit v = true) ∨
      (∃ j, j < i.val ∧ SG C i.val sd j = true ∧ ∃ hj : j < C.size, val ⟨j, hj⟩ = true) := by
  unfold sideC AndCountCircuit.sideTrue
  by_cases hsd : sd = 0
  · simp only [hsd, ite_true, decide_eq_true_eq]
    constructor
    · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hji, hval⟩)
      · exact Or.inl ⟨v.val, v.isLt, by simp [SV, hv], (mem_toSet U v).1 hvU⟩
      · exact Or.inr ⟨j.val, hji, by simp [SG, hj], j.isLt, hval⟩
    · rintro (⟨v, hv, h1, h2⟩ | ⟨j, hj, h1, hj', h2⟩)
      · refine Or.inl ⟨⟨v, hv⟩, ?_, (mem_toSet U ⟨v, hv⟩).2 h2⟩
        simpa [SV, hv] using h1
      · refine Or.inr ⟨⟨j, hj'⟩, ?_, hj, h2⟩
        simpa [SG, hj'] using h1
  · simp only [hsd, ite_false, decide_eq_true_eq]
    constructor
    · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hji, hval⟩)
      · exact Or.inl ⟨v.val, v.isLt, by simp [SV, hv, hsd], (mem_toSet U v).1 hvU⟩
      · exact Or.inr ⟨j.val, hji, by simp [SG, hj, hsd], j.isLt, hval⟩
    · rintro (⟨v, hv, h1, h2⟩ | ⟨j, hj, h1, hj', h2⟩)
      · refine Or.inl ⟨⟨v, hv⟩, ?_, (mem_toSet U ⟨v, hv⟩).2 h2⟩
        simpa [SV, hv, hsd] using h1
      · refine Or.inr ⟨⟨j, hj'⟩, ?_, hj, h2⟩
        simpa [SG, hj', hsd] using h1

theorem side_link (hsz : C.size ≤ 3) (U G : Nat) (val : Fin C.size → Bool)
    (hG : ∀ j : Fin C.size, G.testBit j.val = val j) (i : Fin C.size) (sd : Nat) (hsd : sd < 2) :
    sideM (pOf C fl) G U i.val sd = sideC C (toSet U) val i (fx fl i.val sd) := by
  have hi : i.val < 3 := lt_of_lt_of_le i.isLt hsz
  rw [Bool.eq_iff_iff, sideM_iff, sideC_iff]
  constructor
  · rintro (⟨v, hv, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · rw [p_bv C fl i.val sd v hi hsd hv] at h1
      exact Or.inl ⟨v, hv, h1, h2⟩
    · rw [p_bg C fl i.val sd j hi hsd (by omega)] at h1
      have hj' : j < C.size := lt_trans hj i.isLt
      exact Or.inr ⟨j, hj, h1, hj', by rw [← hG ⟨j, hj'⟩]; exact h2⟩
  · rintro (⟨v, hv, h1, h2⟩ | ⟨j, hj, h1, hj', h2⟩)
    · rw [← p_bv C fl i.val sd v hi hsd hv] at h1
      exact Or.inl ⟨v, hv, h1, h2⟩
    · rw [← p_bg C fl i.val sd j hi hsd (by omega)] at h1
      exact Or.inr ⟨j, hj, h1, by rw [hG ⟨j, hj'⟩]; exact h2⟩

theorem gate_link (hsz : C.size ≤ 3) (U : Nat) : ∀ (d : Nat) (i : Fin C.size),
    (GM (pOf C fl) U d).testBit i.val = C.gateValFuel (toSet U) d i := by
  intro d
  induction d with
  | zero => intro i; simp [GM]; rfl
  | succ d ih =>
    intro i
    have hi : i.val < 3 := lt_of_lt_of_le i.isLt hsz
    rw [GM_succ_testBit,
      side_link C fl hsz U (GM (pOf C fl) U d) (C.gateValFuel (toSet U) d) ih i 0 (by omega),
      side_link C fl hsz U (GM (pOf C fl) U d) (C.gateValFuel (toSet U) d) ih i 1 (by omega)]
    show _ = (AndCountCircuit.sideTrue (toSet U) (C.leftVars i) (C.leftGates i) i (C.gateValFuel (toSet U) d) &&
      AndCountCircuit.sideTrue (toSet U) (C.rightVars i) (C.rightGates i) i (C.gateValFuel (toSet U) d))
    unfold fx sideC
    cases fl i.val
    · simp [hi]
    · simp [hi, Bool.and_comm]

theorem eval_link (hsz : C.size ≤ 3) (U : Nat) : C.eval (toSet U) = evM (pOf C fl) U := by
  rw [Bool.eq_iff_iff, evM_iff]
  unfold AndCountCircuit.eval AndCountCircuit.gateVal
  simp only [decide_eq_true_eq]
  have hg : ∀ j : Fin C.size, (GM (pOf C fl) U 3).testBit j.val = C.gateValFuel (toSet U) C.size j := by
    intro j
    rw [GM_stable_le (pOf C fl) U C.size j.val j.isLt 3 hsz]
    exact gate_link C fl hsz U C.size j
  constructor
  · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hval⟩)
    · refine Or.inl ⟨v.val, v.isLt, ?_, (mem_toSet U v).1 hvU⟩
      rw [p_ov C fl v.val v.isLt]; simp [OVb, hv]
    · refine Or.inr ⟨j.val, lt_of_lt_of_le j.isLt hsz, ?_, ?_⟩
      · rw [p_og C fl j.val (lt_of_lt_of_le j.isLt hsz)]; simp [OGb, hj]
      · rw [hg j]; exact hval
  · rintro (⟨v, hv, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · rw [p_ov C fl v hv] at h1
      refine Or.inl ⟨⟨v, hv⟩, ?_, (mem_toSet U ⟨v, hv⟩).2 h2⟩
      simpa [OVb, hv] using h1
    · rw [p_og C fl j hj] at h1
      have hj' : j < C.size := by
        by_contra hc
        simp [OGb, hc] at h1
      refine Or.inr ⟨⟨j, hj'⟩, ?_, ?_⟩
      · simpa [OGb, hj'] using h1
      · rw [← hg ⟨j, hj'⟩]; exact h2

def Zb (i s t : Nat) : Bool := if t < 8 then SV C i s t else SG C i s (t - 8)

theorem p_idx (i sd t : Nat) (hi : i < 3) (hsd : sd < 2) (ht : t < 8+i) :
    (pOf C fl).testBit (idx i sd t) = Zb C i (fx fl i sd) t := by
  unfold idx Zb
  split
  next h => exact p_bv C fl i sd t hi hsd h
  next h => exact p_bg C fl i sd (t-8) hi hsd (by omega)

end link

theorem insert_toSet (U u : Nat) (hu : u < 8) : insert (⟨u, hu⟩ : Fin 8) (toSet U) = toSet (U ||| 2^u) := by
  ext v
  rw [Finset.mem_insert, mem_toSet, mem_toSet, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, Fin.ext_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm

def lexok (X Y : Nat → Bool) (n : Nat) : Prop :=
  ∀ t, t < n → (∀ s, s < t → X s = Y s) → Y t = true → X t = true

open Classical in
theorem lex_total (X Y : Nat → Bool) (n : Nat) : lexok X Y n ∨ lexok Y X n := by
  by_cases h : ∃ t, t < n ∧ X t ≠ Y t
  · have ht := Nat.find_spec h
    have hmin : ∀ s, s < Nat.find h → X s = Y s := by
      intro s hs
      by_contra hne
      exact Nat.find_min h hs ⟨lt_trans hs ht.1, hne⟩
    cases hx : X (Nat.find h)
    · right
      intro t' _ hpre hXt'
      rcases Nat.lt_trichotomy t' (Nat.find h) with hlt | heq | hgt
      · rw [← hmin t' hlt]; exact hXt'
      · rw [heq, hx] at hXt'; cases hXt'
      · exact absurd (hpre _ hgt) (Ne.symm ht.2)
    · left
      intro t' _ hpre hYt'
      rcases Nat.lt_trichotomy t' (Nat.find h) with hlt | heq | hgt
      · rw [hmin t' hlt]; exact hYt'
      · rw [heq]; exact hx
      · exact absurd (hpre _ hgt) ht.2
  · left
    intro t ht _ hY
    have e : X t = Y t := by
      by_contra hne
      exact h ⟨t, ht, hne⟩
    rw [e]; exact hY

open Classical in

noncomputable def flC (C : AndCountCircuit 8) (i : Nat) : Bool :=
  decide (¬ lexok (Zb C i 0) (Zb C i 1) (8+i))

theorem sym_link (C : AndCountCircuit 8) : ∀ i, i < 3 → ∀ t, t < 8+i →
    (∀ s, s < t → (pOf C (flC C)).testBit (idx i 0 s) = (pOf C (flC C)).testBit (idx i 1 s)) →
    (pOf C (flC C)).testBit (idx i 1 t) = true → (pOf C (flC C)).testBit (idx i 0 t) = true := by
  intro i hi t ht hpre hy
  rw [p_idx C _ i 0 t hi (by omega) ht]
  rw [p_idx C _ i 1 t hi (by omega) ht] at hy
  have hpre' : ∀ s, s < t → Zb C i (fx (flC C) i 0) s = Zb C i (fx (flC C) i 1) s := by
    intro s hs
    rw [← p_idx C _ i 0 s hi (by omega) (by omega), ← p_idx C _ i 1 s hi (by omega) (by omega)]
    exact hpre s hs
  by_cases hf : flC C i = true
  · have h0 : fx (flC C) i 0 = 1 := by simp [fx, hf]
    have h1 : fx (flC C) i 1 = 0 := by simp [fx, hf]
    rw [h0] at hpre' ⊢
    rw [h1] at hpre' hy
    have hnot : ¬ lexok (Zb C i 0) (Zb C i 1) (8+i) := by simpa [flC] using hf
    have hl : lexok (Zb C i 1) (Zb C i 0) (8+i) := (lex_total _ _ _).resolve_left hnot
    exact hl t ht hpre' hy
  · have h0 : fx (flC C) i 0 = 0 := by simp [fx, hf]
    have h1 : fx (flC C) i 1 = 1 := by simp [fx, hf]
    rw [h0] at hpre' ⊢
    rw [h1] at hpre' hy
    have hl : lexok (Zb C i 0) (Zb C i 1) (8+i) := by
      by_contra hnot
      exact hf (by simpa [flC] using hnot)
    exact hl t ht hpre' hy

def adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance adjDec : DecidableRel adj := fun a b => by unfold adj; infer_instance

def ms : Nat := 133804471191183738849299312234270947387916288

def prog : List Nat := [
  0x2826b02c26f0000000080eb0100eb02031b02826b02426f0000000080eb0100eb02031b02826b01426f0000000080eb0100eb0180eb02826b03b26f00000000031b0080eb0100eb02826b03826f00000000031b0080eb0100eb02826b03026f00000000031b0080eb0100eb02826b02826f00000000031b0080eb0100eb02826b02026f00000000031b0080eb0100eb02826b01026f0000000080eb0100eb0180eb03891b0270ef0000000080eb0100eb0180eb03049b03e0ef0000000080eb0100eb0180eb03049b0360ef0000000080eb0100eb0180eb03049b02e0ef0000000080eb0100eb0180eb03049b0260ef0000000080eb0100eb0180eb03049b0160ef0000000080eb0100eb0180eb03049b00e0ef0000000080eb0100eb0180eb02826b0350ef0000000080eb0100eb0180eb02826b02d0ef0000000080eb0100eb0180eb02826b0250ef0000000080eb0100eb0180eb02826b01d0ef0000000080eb0100eb0180eb02826b0150ef0000000080eb0100eb0180eb02826b00d0ef0000000080eb0100eb0180eb02031b0340ef0000000080eb0100eb0180eb02031b02c0ef0000000080eb0100eb0180eb02031b0240ef0000000080eb0100eb0180eb02031b0140ef00000000031b0080eb0100eb0180eb0380ef00000000031b0080eb0100eb0180eb0300ef00000000031b0080eb0100eb0180eb0280ef00000000031b0080eb0100eb0180eb0200ef00000000031b0080eb0100eb0180eb0180ef00000000031b0080eb0100eb0180eb0100ef00000000031b0080eb0100eb0180eb0080ef00000000031b0080eb0100eb0180eb0000ef,
  0x2031b02826b03049b02632f0000000080eb0180eb02031b02826b02332f0000000080eb0100eb02031b02826b03232f00000000031b0080eb02031b02826b03032f00000000031b02031b02826b03891b03f31f00000000031b02031b02826b03891b03731f00000000031b02031b02826b03891b02f31f00000000031b02031b02826b03891b02731f00000000031b02031b02826b03891b01f31f00000000031b02031b02826b03891b01731f00000000031b02031b02826b03891b00f31f00000000031b02031b02826b03049b03e31f00000000031b02031b02826b03049b03631f00000000031b02031b02826b03049b02e31f00000000031b02031b02826b03049b02631f00000000031b0180eb02031b02826b03b31f00000000031b0180eb02031b02826b03331f00000000031b0180eb02031b02826b02b31f00000000031b0180eb02031b02826b02331f00000000031b0180eb02031b02826b01b31f00000000031b0180eb02031b02826b01331f00000000031b0100eb02031b02826b03231f00000000031b0100eb02031b02826b02a31f00000000031b0100eb02031b02826b02231f00000000031b0080eb02031b02826b03931f00000000031b0080eb02031b02826b03131f00000000031b0080eb02031b02826b02931f00000000031b0080eb02031b02826b02131f0000000080eb0100eb02826b03891b02f26f0000000080eb0100eb02826b03891b02726f0000000080eb0100eb02826b03049b02626f0000000080eb0100eb02031b02826b03c26f0000000080eb0100eb02031b02826b03426f0000000080eb0100eb02031b,
  0x100eb0180eb02031b03049b0244cf0000000080eb0100eb0180eb03049b0314cf0000000080eb0100eb0180eb03049b0194cf00000000031b0100eb0180eb03049b0304cf00000000031b0180eb03049b03891b03749f00000000031b0180eb03049b03891b02f49f00000000031b0180eb03049b03891b02749f00000000031b0180eb03049b03891b01749f00000000031b0180eb02826b03049b03d49f00000000031b0180eb02826b03049b03549f00000000031b0180eb02826b03049b02d49f00000000031b0180eb02826b03049b02549f00000000031b0180eb02826b03049b01549f00000000031b0180eb02031b03049b03c49f00000000031b0180eb02031b03049b03449f00000000031b0180eb02031b03049b02c49f00000000031b0180eb02031b03049b02449f00000000031b0180eb02031b03049b01c49f00000000031b0180eb02031b03049b01449f00000000031b0180eb02031b03049b00c49f00000000031b0100eb0180eb03049b03a49f00000000031b0100eb0180eb03049b03249f00000000031b0100eb0180eb03049b02a49f00000000031b0100eb0180eb03049b02249f00000000031b0100eb0180eb03049b01a49f00000000031b0100eb0180eb03049b01249f00000000031b0100eb0180eb03049b00a49f00000000031b0080eb0180eb03049b03149f00000000031b0080eb0180eb03049b02949f00000000031b0080eb0180eb03049b02149f00000000031b0080eb0180eb03049b01149f0000000080eb02031b02826b03891b02f32f0000000080eb02031b02826b03891b02732f0000000080eb,
  0x1633300000000d0050c50e10090070050070000000860e108a0e100600700a00500000002200522291100000000e0050ce0e100000001a00519a4910000000060050460e10000000000fe00231100000000c0050cc4910000000000f20009110000000050050450e10000000110051113110000000000f800131100000000c0050cc0e10000000184910d8491004c930000000040050440e100000001c91111c91105c92100493300000005000b00200700000005000b00200500000004800b00100900000004800b00100700000004800b00100500000004000b00000900000004000b00000700000004000b0000050000000080eb0180eb02031b03891b02392f0000000080eb0100eb02031b03891b02a92f0000000080eb0100eb02031b03891b02292f00000000031b0080eb02031b03891b03092f00000000031b02031b03049b03891b02691f00000000031b02031b02826b03891b03d91f00000000031b02031b02826b03891b03591f00000000031b0180eb02031b03891b03b91f00000000031b0180eb02031b03891b03391f00000000031b0180eb02031b03891b02b91f00000000031b0180eb02031b03891b02391f00000000031b0180eb02031b03891b01b91f00000000031b0100eb02031b03891b03291f00000000031b0100eb02031b03891b02291f00000000031b0080eb02031b03891b02991f00000000031b0080eb02031b03891b02191f0000000100eb0180eb02826b03049b02d4cf0000000100eb0180eb02826b03049b0254cf0000000100eb0180eb02826b03049b0154cf0000000100eb0180eb02031b03049b02c4cf,
  0x10131111131111d91100014e009b13001b13004b132219111c091100000014031110031100014c00007800007e00091d004b131c09110000001403111003111c291101eb13016b13004b132029111c09110000001023110001140001440001482423111153112153111003110045930000aa01e59300d5930000001023110001140001461003110045930000aa00e59300000014231110231100011400031d20231100006200639300000000831d00832d11532121531110031100459300d5930000ae01e59300000009626108e0e108a0e10860e10001400000ed2050e10a20e10080ed0a60e10022e30000200000000440e10480e104c0e100013e00000009626100013a00826d0a626100013c0002e305426100026d0a226100002a0024e300000000002200a2e30000001452612052610542610002e300d2e300003e01a2e300000000009801049d0100ed0000a00ca0e10ce0e10c24910da49101a4d300000000013200009801031d00011401049d0100ed0000a000d4e300003000013401e4d30c60e10ca0e10ce0e10da49101a4e30000000000300104cd0100ed0860e108a0e108e0e109a4c101a4e30000000000980104cd01049d0000a018249118e49119a49118a4c101a4d30000000000f20004910000000c40e10c80e10cc0e10c04910000f30000000184910d84910984c10044d300000001031d0001140104cd01049d0000c20164d318249118e49119a49118a4c10124d300000008d0e10cd0e10050f30000000894c10c94c10050f30000000852610c50e10050f300000001031d0001140100ed0160f300011e000100102311142311,
  0x1994910d949101e4d300e4d300d4d30001680994c100000000011600011e0c60e10ca0e100011a00600700a0070000002194910001300194911994910d949100016400d4d30994c10084cd00009400009c0100ed01031d01049d0104cd01091d00011400016600010000011600011e00016800016a00e4d30e64c10ca0e10ce0e10da49100a4d30000000084cd0000940104cd01049d00009c18e49119a49118a4c11a64c100a4d30000000084cd0000940104cd00009c2664c124a4c124e4c125a4c100a4d30000000c24911824910001520000000000a00000980100ed01031d0104cd01091d00011400013200013801e4d308a0e108e0e109a4c101a4d310231100014a00015200831d00832d00891d00892d00015800016000016200015a2213112219111003111403111c0911004593004b13000154009b1300d5931119210000001019111c19112019111413112013111c091110091100db13140311004b130000001c291114231110231100011400015c00015e00007c00031d00091d1003111403111c0911004b130000001c2911142311102311000114016b1300014c20231100000000007e01eb13000000001b131119211d19212119111513212113111c091110091100db13140311004b1300000011d91121d91110091100459300015400d593000000016b130000e40000000000ae01e59300000000014a1c291114231110231100011400014824291124231100015000031d2213112023112013112113110000780000a8016593016b13001b1311d91121d91100d5931009110045930000001003111403110045930000aa01e59300d593,
  0x17a0000000000220092e301a2e300000014231110231100011400017a10191120191124231100017600014600eb13004593150311000b1311c91100000009626108e0e108a0e10860e10000ed0a20e100017e0000202210e10022e30a60e10000000000940104cd09a4c10100ed08e0e108a0e10860e100013600002c00010e00a4e30a60e100000009626108e0e108a0e10860e10000ed0a20e10040e30000200040050122e30022e30442610a60e10a626120526120926121526120d0e10012e30000002194910001300044d300017400016c0000f40194911994910d94910080ed00826d00831d0084cd00891d0994c100d4d30000a00000980001320001380100ed01026d01031d0104cd01091d0001141023111423111c291101e4d30860e108a0e108e0e109626109a4c100017800017a0000fa00010e0001360044e30001420001040040050000ed2090e120d0e10a20e10442612152610012e30000240122e30000001019111c191120191114131120131100017600459311031111431111c911000b1300015c00db130000000044d300d4d300009801031d0001140001380001320000f42210e12213112219110001040044e300013600010e0000fa1019111c191114131100017600459311031111431111c911000b1300015c00db1300000000015400d5930000000194911994910d94910000fe0001000001720001700084cd0994c100d4d30000a00000980001380100ed01e4d300011600011e0000000194911994910d949100013200016a00d4d30994c10000000000fe0001000000940100ed00016e00011600011e00009c019491,
  0x880e10840e10162e301e2e32222610002e30942610000000952610092e30012e30002e30a12610942610000000c24911824910001660001880000000001040840e10880e10040070080050000002460e10000ed2620e100002a0024e300000000010e0850e10890e10050070090050000002194910001300194911994910d94910044d300016c0000f400017400017c00009400009c0100ed01026d01031d01049d0104cd01091d0001140c249118249100019000d4d30994c100019200e4d324a4c10001882664c124e4c125a4c10000fa0001980000000001962460e100010e0850e10890e10050070090050000000001940044e30001040000ed00002a0024e32620e100010e2050e12090e100500700900500000000002c00a4e30000000a64c10860e108a0e108e0e109a4c10001820001040044e300002c00a4e30000002194910001300044d300017400017c00009401091d1c291101049d1824910c249101031d1423111023110001140104cd01032d01026d0100ed00009c00016c0000f40194911994910d94910994d101e4d30860e108a0e108e0e109626109a4c10001820001040044b30044e300009000013600002c00018000a4e30000fa0a60e10a62610450e10490e104d0e10552610001860042e300018800014600e4b315031115431106632105232105132100018a00018c00018e000b1311c9110041e30000160091e301a1e300000000007a00eb1300000000091d226911000078006b1300000010231100011410191120191100018400017600007a004593000b1311c9110000001c2911142311102311000114242911242311,
  0x44d30040f30044e3000353000b1300009400009c00016800000c00005a00a35300007a0100ed01026d0104cd01091d04a0e108a0e10ca0e124a0e124a26118a4c100ab130001b601e0f301e4d325e9110001cc0001d20000000001d00c50e10c90e10cd0e10d94c10094e30000000001ce18d4c11894c11994c10094e30852610450e100d0f300000000d49300d4d30001740894c108d4c10850e10094e30000000000f800191100000000001a01031d0001c60001302423112663112563112523110001c800239300a39326231100439314c2e115031115431100039300000000006200006400031d00439314c2e11503111543110003930000000001302423112663112563112523110c04910001b200239300006200006400031d10031114031100439300000000001a01026d00010e0050052460e124a0e12660e104526100013c2562610000000000ed20e0e100009a0164d30000001119211d192100d99300000011d9111dd91100d9930000000001ba0c90e10cd0e10d94c10c1491009c930000fa05d92100019c0001200000000000f80014910000000104cd0100ed2220e12224c10840e10880e108c0e100012c0004e300000000002c01e4e300000000831d12231112631112291110231111231111631111e9111003111403111c0911004b1300007a00ab130000000c04910001302663110001b00000002423110001ac00000000011422231112231101659300000025231125631126231110031114031100439300006400a3930000002624c11a24c11994c10164e30014e30000002622611622612152610162e30012e300000008c0e1,
  0x6200239300000000831d0000260104cd01049d01031d01026d00002c0000fe0001000001e800016e00011600009c0001f400e4e325231125631126631124e4910001f200049d26249100006200239300000018e49119a49118a4c11a649100a4d300000000013000831d00009c0000e30000fe0001000001e800016e00011626631124e49125a4910001da0001c600a4d30000f414a26124a2610001a00040051452610040070001ee0080070002e30001121543110042e30000000001680001e40001ea0000fe0001000001300001d80001ce00849d18d4c11894c100002600009c0094e30100ed01026d01049d0850e10450e100011600016e0001e824e49125a4912664910001de00a4d314a26124a2610001ec0040f30444e10484e104c4e10001ee0002e305432105426100032d20a26120526100000a0160f30050f300000000002201e2e300d2e300000000000c00d0f301e0f30000000000fe0001000001320001380000a000009801e4d30100ed0001e800000000011e0001160000000001741994c100d4930000000001d60d94c10000000001300044d318049118c4911984911884c10004d300000000013000012e0040f300000000849d00002601026d00009c00016800a4d324a2611452611492610001dc00d4930d94c10001d600000018d4c11994c10094e300000024231126631125631125231100831d00031d2623110000620023930000000001740001d60001ce18d4c11894c11814910094d30000000c50e10c90e10cd0e10094e30000001143111103110001300000f40000ed00026d00091d0001a000010414826111c911,
  0x18d4c11894c11994c10094e31452610001ee00020e0000ed0002100002120cc0e10c44e10c84e10001f60000000001300000f40000ed0001040001a000026d0000fe0042e31543111482611442610002e318c4910045930001d40000000000aa00a59300000000831d00002601049d24e49101031d2523112663112563110001f80001c60001300001da01091d25e91125a4910000620000780000a800a39300239300ab1300a59326291100020c18c4910cc49100459311091111c911114311000b1300000000831d0000260100ed00020800020a0c44e10c84e10001f60000000045930043931984d11503110005930000001109111143110003930000000000fe0001000000f800131100831d0000260100ed00016e0001160104cd01049d00002c0001ba0001fe00e4e318e49119a49118a4c11a649100020400049d1a249100009a0024d30000000000fe00002601032d01049d0001000100ed00016e00011600002c00e4e318e49119a4910104cd18a4c100a4e310632101026d14626101092d1c692100018e0001300001fa0001fc0002000004d30c04911804910044d30844e100020200001400002000009a0061e300e2e30002e30024d322226109426100000000031d00091d1003111403111c0911004b1300000000013018c4910cc49108c4e10044d30000000000f800131100831d00002601049d01031d0001ba25231125631126631124e4910001f80001300001c60001fa0001fc0004d318c4910cc49108c4e10044d30000000c84e11884e10884e10044d30000000001300d84911984910044d30984e100000024e49100049d262491,
  0x164e30164d300022400a35300435300022c25a4c100022e0002340002280002220002261894c100000000049d00005800a3530043530000620023930000860000500000140000e30000fe0001000001162460e100013c00a33300a1e30002e30043330001e30942610509212622611622612629210167230002320492612092610001260000000002260002300090e30cd49120d4910054d30000002052610452611452611059210057230000000c84e10cc4e10c44e10000e300002601026d0100ed0002200894c108d4c12460e10090e300013c0852610002e326226109426100000000a4e300a6c32460e11462612462610006c30162e309426100022800022a0002220850e10890e108d0e10001a400000019949118d4911814911a14910002260014b30492612092610001240000000001d60d949100000019949118d4911814911a14910014d30000000104cd0100ed24a0e124a4c10001e400022000022219949118d4911814911894c11a14910014d300000000d4e30054d300010e2014910000fa0000000994c10894c108d4c10850e10094e30000001492611552611513210093630000000850e114526110532100d35300000025e91126291100ab131c0911004b130000000000f20000f40000000040050001a00040070080070000000000fe0001000000f80013110000fc0001ba0001cc00831d00002600002c0100ed01026d01031d01049d0104cd00011600016e00020600009c0001f401e4e300e4e300016825231125631126631124e49125a4910001f80001da00a4d30001c624a0e114a26124a26100010e00019c0001e400d4e3,
  0xc049100049d00000a0000fe0001000000260100ed00011600016e0160f300023600009a0000d20000bc0000b20000320000140000f60d84e10004c301092d01091d0104cd01049d01032d01031d01026d00002c00021401e4e300023a25a4912624910026930024d3002c9315626111631125632125626124a4c11de91125e92125e9110001560161e30002200001e40169330168e300023c18d4c11994c100023e1894c10001dc0000000450e10001241053212059211c592100016200d1e300d8e300d9330014930001e30008e32219111d092100010200000000549300d4e300016200010e0000fa00000000049d00009a0164d300002c01e4e300006a0000260104cd01032d01026d00022800022400023800022600022200022000019c08d0e10094c325a4c10000fa21949100a4e310131114131114626110632100571301671300000000002600049d00009a0164d300002c01e4e300022400022800008e0164b300000a0160f30000580000b20104cd01032d01026d0490e10890e10050f300d4e320149121949120d4912214911894c10014b325a4c100a4e314626124626110632124632101669301635300022a14926100021c0016930001ee2153110002e31003111403110942610043530000000cc4e100c0050c44e10c84e10000e30002160002180c049100049d00009a00005800000a0000ce00008e0000620000200000f60d84e10000fe0001000000260100ed00016e00011601092d01091d0104cd01049d01031d01026d00002c0002142523112563110001da1003111403110001f80023930001b42224911a24910160f30164b3,
  0x1e36300d3630000000001ea0094d30000001452610852610452611622612052610162730052730000000000fe0001000000260100ed00016e0001160104cd01049d01032d01026d00002c0002140cc4e100c0050c44e10c84e10000e30002160002180c04910000f600049d00008e0000a800000a00003600009a0002360002420002482460e124a0e10020f300600700a4e322249126249100a00725a4c10164d30164b300e00700025200025400022600025000024a0000000c94c10894c104926100d0e300000025626126226100013c00a2730002e30942610542611542610042730000000090e300024c00024e0054b30054d30453210090052523210050090120050000fa0165931013110055930000000e14910d94910c14910014d30000002014912194912214910014d30000000cd49108d4c120d4910054d30000000000fe0001000000260100ed00016e00011600002c0cc4e100c0050c44e10c84e10000e30002160002180c049100049d00009a00024201e4e30002360000bc0000b20000780c04d10000f601092d01091d0104cd01049d01032d01031d01026d00021400024022249121a4910026930024d3002c9315626111631125632121631124a4c11de91125e92125e91121e9111003111403110002200001e41c0911004b1301eb1300024400024600d4e300023c00010e0490e104d0e10002240000fa0094e32194d11013111413111c1911005b130000001894c10001dc0000001053211453211c592100db130000000104cd01049d19a49118a4c11a24910024d30000000cc4e100c0050c44e10c84e10000e3000216000218,
  0x1f400a4d30001ba0001742662612660e126632126691100027e00e00700a00700600714626110632101e2e300027c0000000100ed01031d0001140001000001e800016e00011600027401e2e300027c11231101200500000001e36301e35300021c00021e00027a00d35300027810191100010e0000fa0000000894c108d4c10952610092e300000000d35300d2e31019110c90e10cd0e100025a0000000001ba0001ea00002c01a4e30001d800000001031d01026d1562611523110160050120050120070000000002640100ed0001e800016e00011600026a01031d0001140104cd01049d00049d00032d00026d0000ed00026818e49118a4c100026e0001e004432104c0e10542610503210002700482610000000100ed0001e800016e00011601031d01026d0002e30001e300002200e2e300001614626115231100e1e300600701200500a00700e00700000000000c00e0f30000000001300c84d10c40e10001080c04910002160000f40000000004cd00049d0000ed0001e20c80e10cc0e10d84910c04910004d300000000009c00e4d30000000100ed01031d0001140001000001e800016e0104cd01049d00009c00e4d319a49118a4c100a4d30000000004cd00049d0000ed0000940000040001e200012e00000000000c0000040100ed2460e124a0e100a0f300000000049d0001300004cd0c04910002020001e200007200009c00025a0100ed01049d0c149124a0e125a49100a4d30000002223212223112222611003111403110942610002e300a2e315626111631125632110532100025c00036305032100433301e33300d333000000,
  0x2120005930001ca11031100000000026401031d00011400010000027201049d00049d0000ed00010400021800028e00010a0001ba0001c624e4910000000000ed00049d00026a00026c00031d0001040002181003111804910045c30000ca0002640100ed01031d0001140001000001e800009c00027200032d04432104c0e100026d0482610542610002e305032100036300002200004400013014031100435300005a00028000016e00020200007a01026d01049d01091d00459300028600028801e5c300091d1c0911004c930000be0046930000b400439300092d05c921000b230001680001ea00011601092d01032d00028c0c94c10cd4c10d94c10094d30c149124e49125a49100a69300ac9300026015626125632125626125e91101e2e300027c0000000000640000b400008a0001680001ea0001140001e600028a18d4c11894c10002840094d324e49125a4910001c600a69314131110131115626100d39301e39300000000d4d30001760894c108d4c10095c311192111132124692125292125e92125632100ab2300000001091d01031d11231111631111e91100ab130000000001680001ea0001140001000001e800016e0001162662612660e126631126691126649100010a00017400028200028400d4d30894c108d4c10850e10094d300027a1413111013111c191101e2e300017600db1315626115231111e91101ab1300000018d4c11894c11814910094d30000000c90e10cd0e10c14910094d30000000001680100ed01031d0001140001000001e800016e00011601091d0104cd01049d01032d01026d18e49119a49118a4c1,
  0x1103110041e300001601e1e30091e30000000000220894c100011415231125292125291125232125231101e2e30002a81019111413110002a400d33305532104592100926300000001026d0100ed2460e11462612462610850e101e2e300027a00000000049d00013000031d00026d0002aa00433315031115431114426100033300000000005200a33300000000091d00032d00031d11091111431110432100033300000000005201e33300000000d69301e69300000008526100027a0000000001300001c80001ca1413111013110002a000439315031115431114c2e100039300000001e39300d3930000000c94c10cd4c10c14910094d300000000049d00026a00026401031d0001140001000002720001680002920002980100ed00016e0001e80001160000ed0002900001e000000c01e0f30001ea00026c00009c0104cd01049d01026d00013000092d00032d00026d24e49125a4912664910001f400026200a4d314a26124a2610002960044e31984d118c4911884d10004e31442611c49211043210043930043530042e3004b130001c800005a0000220001ca01e2e300007a00028801e39301e35300029a0c94c10cd4c10c50e10094d300027a14131110131100d35300000000d49318d4c11894c10094d314131110131100d3930000000d94c10001e60000000001ea00002c01e4e30001d20000001984d118c49100059300000000029000026401031d0001140001000002720100ed0001e80000ed00049d00026a00026c01049d00031d00010a0001ba00021425231125631126631124e49125a4910044e30001c60002101984d118c491,
  0x11600026c0104cd01049d01032d01026d00031d00026d00029c00028400029e00d4d30002ae0002b80042e31503111543111482611442610003630002730002e300003818c4910044e30002ba24626124a26126626100a27325626100000000002c0000440001ea0001680002980894c108d4c10094d300000c00011401e0f300009c0852610952610090e30094e300029618e49119a49118a4c101a4e300a4d31462611063212463212663110002a801e36300021e10131100936300d3330513210000000002900002ae00026a0001ea00049d00026401031d00011400010000027200016800029200029800029c00028400029e00d4d30894c108d4c10094d30100ed00016e0001e80001160000ed0001e000000c01e0f300026c01091d01049d01026d00013000092d00032d00026d0000220002b00002b60002b411231111e9110002ac2662612660e12663112669110002a41413111013111c191101e2e314a26101a2e318e4910002960044e31984d118c4911884d10004e31442611c4921104321004b1300007a00db1301ab1300000015626125626101e2e30002a400000000026d00026401031d01032d01091d01092d0100ed00011400010000011600016e0001e800027200026a0001680002920001ea00049d00029800029c00028400029e00d4d30894c108d4c10094d30002900002ae0002b20000220002b00000520000ed0001e000000c01e0f300026c01049d01026d00031d0002ac01a3332662612660e12669212663110852610002a414131110131101e2e300d33314a26105192101a2e318e4910002960001760044e3000294,
  0x2440002460002c40001800000fa00000000026401026d0962610100ed08e0e108a0e10860e10002be01049d2424910001ba01091d2429111c29110c249101031d1423111023110000ed00049d00026a00026c00011401092d01032d00013000091d00032d00031d1804910002941103111503110503211d09110042e3004993004b130049330000220002a200a2e30000de00015c0000d426632126692101e99301e9330001c00002440001be0099330000002424910001ba2429112423111c29111824910c24911423111023110001140001300002c000028400029e00d4d30894c108d4c10002c20094d31413111013110001760002c418c49100029411031100020a0000640002a00000002424910001ba1023111824910c24910001142423111013110001762429111c19111413111c29111423110001a2004593005b1311091111c91111431100015c000b130000000001301003111804911c0911004593004c930049930000aa01e5930000be01ec930000de01e99300d5930001be101911009c930000000001ba0d94910994c11994c100d4d30000000000ed00049d00026a00026c00009c00026401031d00011401091d01049d01026d0100ed00013000031d00010000011600016e0001e80002720001680002900001e00002920002980002bc00020210031114031118049100007a0045930043530043630042e30044e300005a00004400002200002c00028001e4e30002860001f024e0e100026200000000049d00026a00026401031d0001140001000002720001680002920002980000ed0002900001e00001ea0100ed0001e800016e,
  0x1091d0002be1c291101031d1423111023110000ed00049d00026a00026c00011400013000092d00032d00031d00026d00014e00015c0002180001040044e30002d81442611c4921104321004b130000000001ba18149110131100d59300000000026401026d0962610100ed08e0e108a0e10860e10001ba0000ed00049d00026a00026c00026d0c94c10cd4c10c14910002cc0000fa0002d40a60e100013c0002d60002d80044e304826104c0e10542610002e30000001984d118c4911884d10004e30000000000ed00049d00026a00026c00026d0440e11442610042e300000000010e0002d000000000026401026d00026a00009c01031d00011401049d0002be0c249118249100031d00049d00091d01091d0000ed00026c0002c601e4d30962610100ed08e0e108a0e10860e12424910001ba00032d0002ca0c94c10cd4c10c14910000fa0002cc0002ce1804910002941503110503210042e300002200a2e30001c40a60e10002d000000000012000019c0000000000ed00049d00026a00026c00013000031d0045930044e31003110001040002180000000104cd09a4c10100ed08e0e108a0e10860e100002c00013400a4e30001d60a60e10000000002640104cd00026a00009c01031d00011401049d0002be0c249118249100031d00049d00091d01091d0000ed00026c0002c601e4d309a4c10100ed08e0e108a0e10860e12424910001ba1c291114231110231101092d01032d00013000032d0002c800459310031111091111c911114311104321000218000b1300400500015c0044e300002c00013400a4e30a60e1266321266921000220,
  0x1ba009b130093930001be0cd4910000001553111153110002e40000000002be00026401049d2424910001ba01091d24291101031d2423111824910c24911023110000ed00049d00026a00026c00009c00011400013000092d00091d00032d00031d00026d0002c601e4d30002e80d94d10994c11994c10002ca00017610191111191111d9111153110000fa0001800002de009b130002020002180001040044e30002d81442611c4921104321004b130000000002640104cd00026a00009c01031d00011401049d0002be0c249118249100031d00049d00091d01091d0000ed00026c0002c601e4d309a4c10100ed08e0e108a0e10860e12424910001ba24291124231114231110231101092d01032d0002d20000aa01e5930002da0002dc0000fa0002e018d4c11894c10095931119111513111d19110002e200002c00013400a4e30094e30a60e126632126692100010e0002e40002e60002180002ae00010400000000049d0001300002020001600002440000000002a800d3330000000000ed00049d00026a00026c00013000092d00032d00026d0002de00db130002020002180001040044e30002d81442611c4921104321004b130000000002be00026401049d2424910001ba01031d2423110000aa0001140c249110231118249101e59300026a00009c00031d00049d00091d01091d0000ed00026c0002c601e4d30002da0002dc0000fa24291100013000092d00032d00026d00d59311191111d91111531100959308d4c10001800002de009b130002020002180001040044e30002d81442611c4921104321004b13000000000264,
  0x1e39300a6c301e99300024409626125626101e1e301e36301e96300021e0002fc0003000002fe08926100025c1019111153110002ee0000001119111d191100db230000000001ba0091e30099630cd4910001be0000000492610552610513210093630000000002640104cd0002ea25a4c124e4c12664c124a4c10002be01049d2424910001ba01031d2423111824910c24911423111023110000ed00049d00026a00026c0001140100ed00013000031d0001e00002f81003111403111804910043330045930044e30000aa01e59300002c0001940860e12460e101e4e30002280002f60002dc00010e0000fa0000000000ed00049d0001e00002640104cd0002ea25a4c124e4c12664c124a4c10002be01049d2424910001ba01031d2423111824910c249114231110231100026a00026c00011401091d0100ed00013000091d0004cd00031d0002ae0002f200002c0001940860e12460e101e4e30002280002f60490e104d0e100010e0094c30000fa1994911013110002c40001760002941103111503110002a20042e30000000001ec00019c0000fa1413111013110002e400000011191115131105132100d33300000000026401031d0001140002be1023111423110002ae0002a80104cd0002ea24e4c101049d2424910001ba01091d2429112423111c29110c24910000ed00049d00026a00026c0100ed00013000092d00032d00031d00026d0002de0044e30002d81442611c49211043210002d6004393004993004b130001c80000de01e39301e9930002f00000fa0001c40002ec0002ee11191115131100d3330000000001ba0c14910002a2,
  0x1026d0100ed00002200013c01a2e32662612660e10892610492611492610c90e100d2e300000000026401032d0003020523210100ed04e0e104a0e10460e10002be01091d24291101031d2423110000ed00049d00026a00026c0104cd01049d01026d00013000091d00031d00001600a1e301a1e32662612660e12664c10892610492610c90e10002c61894c100d1e300013610191111d9111153110002de0002d8009b130044e300020200010400021800000000026401092d00030205e92101032d05232101026d0562610100ed0460e10002be0000ed00049d00026a00026c01091d0104cd01049d01031d00091d00031d0003060041e310031111c911114311000b2300099300008a18c49100ab230044e32662612660e12664c10892610492610c90e10002c61894c10001360000000000ed00049d00026a00026c00026d0042e31482610002e300000000026d0000ed04826104c0e10001e30000000000ed00049d00026a00026c00013000091d00031d0002020002180001040041e311c911114311000b130000000002be00026401049d2424910001ba01091d24291101031d2423111c29110c24911423111023110000ed00049d00026a00026c00011401092d0104cd01032d01026d00013000092d00091d00032d00031d00026d0002ea24a4c12664c124e4c125a4c10002fa04432104826104c0e100010405426105032105c9210001e3000218000363000b230009630000160002021003111403111804911c091100016000004400008a0000ee0045c30043930046c300499301eb230000ca00a5c30000640000d00000de252921252321,
  0x104cd2664c10002c600032224231124291101ab232663210003180001141023111423111c291100030400015c2669210002442662611003110003140003201413111552610150050000fa009b1300500711d9110090070110070003240002d400d00700000000026a00009c00026401031d00011401049d0002be0c249118249101e4d30001ba10231100049d18d4910cd4910001760001800002940002ce0000000814d100019c0000fa0000000002be00026401031d24231101091d242911000b2300008a01032d0003020523210100ed0460e101092d05e92101026d05626101ab2300ab2326632100031800026a00009c00011401049d0c249118249100031d00049d00091d0000ed00026c0104cd2664c10002c601e4d32660e100031404e0e104a0e100026d00031e1884d11482610044e30042e300013400031c0001e4000000000963000a6300031a00004e01aa6300da631dd91100000000002201a2e300d2e30000000000ee00996301a9630000001513110513210003000000000000ed00049d00026a00026c00032d00031d1103110503210041e30000000000ed00049d00026a00026c00032d00031d0003120003101103110503210041e30000000002640100ed0003020460e104a0e104e0e101026d05626100030e0002d601032d0523210002be01091d24291100001600a1e301a1e300030c2662612660e12663211119110513210892610c90e100d1e30000000002640100ed0003020460e104a0e104e0e101026d05626100030e0002d60000ed00049d00026a00026c00031d00030600030a0041e311431110c991000308000000,
  0x26c00009c01031d00011401091d0104cd01032d0100ed00013000092d00091d00032d00031d00026d2424912423112429110001ba0003020460e104a0e104e0e105232100031400032a00001600a1e301a1e32660e12664c12663210002c601e4d300032200032c0003320003340002de00033600d1e310191111191111d911115311009b1300020200021800010400032e1442611c4921104321004b1300000005132104d0e10091e300000000033200013400033000000010532104532100d1e300000000024600d4e305132104d0e10091e30000000000ed00049d00026a00026c0002d80044e300000000026a00009c00026401031d00011401049d0002be0c249118249100031d00049d00091d01091d0000ed00026c0104cd0100ed00030204e0e100032a00001601032d0523210460e104a0e100a1e32664c10002c601e4d32424910d94c10002da00000000032d00031600032804432100030600000000026401031d0001140002be10231114231101091d1c291100031600030400015c01092d00030205e92101032d05232101026d0562610100ed0460e101049d2424910001ba2429112423110000ed00049d00026a00026c00091d00032d00031d0041e311c911114311104321000b2300008a01ab2300ab2326626126632126692100024400031800032605526105d921009b230000000002be00026401049d2424910001ba0100ed0003020460e101032d05232100031600032d0000ed00049d00026a00026c0041e310432100031d11431100091d11c911000b2301092d05e92101026d05626100008a00ab232660e101031d01091d,
  0xa60e100a1e300000000011400034a00034c00035000a1e30e60e10660e100e1e310231101200500010000e00700600700a0070000000460e10c60e110632100e1e30000000003400000020104cd01049d01032d0100ed00002a00001400034200034a00034c0003480460e10c60e110632100e1e300000004a0e10ca0e118a4c100e4e300000004e0e118e4910ce0e100e4e300000000034000001400000200034200034600002a00a1e301a4e300034400022000000000034000000201031d0001140104cd01049d00009a19a4910da4910002680064d321a49121a4c10001300001e20001fa0002000001fc0c04910004d300000000034000000201031d0001140104cd01049d0100ed00009a00002a0e64c11a64c100e4e30064d30002680001162264c10001002024910001300001e20001fa0002000001fc0c04910004d30000000104cd0100ed0860e108a0e108e0e100013400a1e30002200a64c10000000000ed00026d00032d00049d00092d0002640001300100ed01026d01031d01032d01049d0104cd01091d00011400026a0002be1023111423110c24911824911c291100033800026800018e0860e108a0e108e0e109a4c10002020002180001040002ae00005200e33305232100033a00032e0001940001340662610663210660e10a64c100033e0001e400033c0002200000000003160003040000000104cd0100ed08e0e10860e109a4c108a0e10001940a64c100013400001601a1e300033200033400024604926100d4e30000001442611c4921104321004b1300000000026401049d0002be1824910c24910000ed00049d00026a,
  0x125930003441a64910994c100022018149100024c01a4e30055931462611063211c692120632120626120692110191111132100018e00e8e300e9332269110015c30001100a14c100033a0003680003660c84e10484e10040f300000018c4c10cc4c10044930000000000f30008e31c091100010200000000034000000201031d00011401092d0104cd01049d01032d01026d0100ed00009a00000a00002a0000a800002000035800034600034a00034c00035e0460e10c60e11462611063211c692100e0f300e4e30060f300e2e300018e1824912060e12063212062612069210003602224910124d301259300036200024200000000034000000200035801049d1824910002140003441a64910894c108d4c10090e310532100022600024c0055930000000001300001e000033a04826104c0e10542610002e300000000034000002a0000020100ed0104cd00035800034c01049d00034a00034601031d00011401032d01026d00009a00000a00008e0000200001940e60e10660e100034400026e00e4e30060f30894c108d4c11824910001181a64912260e10090e300010000021404532108526100600722626116626100a00700e2e300e00701200501200701600721632100035c0001e004432104826104c0e10542610002e30000002224910124d30124b300022600024c0054b30000000001300001fa00020000012e0001fc0004c30001e20000000104cd0100ed0860e108a0e108e0e109a4c10a60e10001940000000003400000020104cd01049d01032d01031d0100ed00002a00001400034e0003540000000003520860e108a0e108e0e1,
  0x18e00e93321232121292121291100011000037c0c60e100035020626100026e00e8e300033a00036c00036600036e0cc4e10040f300000000037800034000000201091d00007801031d1523110001141d2911112311006b1321291100011001092d21292101032d05232100002a0100ed0104cd00037a00034c01049d00034a00034600009a00008e0000140001940003740e60e10003442260e100e4e300026e00e1e30894c108d4c11824911a649100036c0090e300021400036e0453210001e000035c0000000104cd0100ed0860e108a0e108e0e109a4c10001340003580001940002200a64c10000000003400000020104cd0100ed0003640003760860e108a0e108e0e109a4c10001340001940002200a64c10000000003640003400000020100ed0003740460e10c60e100037200000000034000002a0000020100ed0104cd00034c01049d00034a00034600019401a4e300034400022000000000034000002a0000020100ed0104cd00034c01049d00034a00034600036400035601031d00011401092d00000a00e0f300e4e30060f318249100036a00013000036c0003700040f304c4e10444e100036e0000e320692100035a01a4e300016a0002200000000cc4910c04910c44e10000f300000004492105092104c4e10001e30000000c84e10484e10040f300000000036400019c00034000000201049d00002a00e4e31824910002140000fa00032201031d00011400000a0060f300e0f30100ed0104cd00034c00034a00034608d0e10890e101092d01091d01032d01026d00009a0000d20000c80000a80000322224910002420125c3,
  0x994c108d4c10c14910000fa00025a00019c2260e100035a22249100024e0124d300000000034000002a0000020100ed0104cd00037a00034c01049d00034a00034601031d00011401091d01032d01026d00003600006200001400037e00038400019401a4e30003740e60e106632112632100034416632100639300e4e300026e00e1e30894c10994c108d4c100e2732260e12263211824910001181a64910094e300010008526100600722626100a00700e0070003880000f200011000031121291121631101200701600700000000021400034600034000002a0000020100ed0104cd00034c01049d00034a00019400009a00008e00036c00038604592100035c0001e004c4e10444e10503210001e300000000036c00034000000201031d00011401092d1e692122692100018e00038000036e00000000034000002a0000020100ed0104cd00037a00034c01049d00034a00034601031d00011401092d01091d01032d01026d0000d600009a00003600000a0000a80000200000140460e10c60e11462611063211c69210003500060f300e2e300e4e300026e00e27300018e2060e12063212062612069211824910003600002142224910002422264910124d30003440894c108d4c100022600024c00038200011000036c00038000036e00000022691121291121e91101259301295300559310191111191111d91112191100195300000000033a0040f30042730cc0e11503210001e300000000034000000200037a01031d00011401092d01091d01032d01026d0100ed0000d20000780000320000140003781123111523110523211d2911006b13,
  0xa00e0f300038e0002140003920003940104cd00034c00034600034a00009a0060f32224910124d300039a00024a00039e01092d01032d01026d00003600001400036c00039c01a4e31462611063211c69210003502060e120632120626120692100039600e27300018e0003800000000c94c100024e0000000003400000020100ed01031d0001140001000001e800021400002a0104cd00034c00034601049d00034a00009a00039000000a0060f300e0f300038e00034400e4e31a64910003920003942224910124d300039a00024a01026d0000360054d300d4e300022220149121949100024c0492612260e10000fa16626100500500e2730454b10003980000001894c100022600000000034000002a0000020100ed0104cd01031d0001140001000001e800034c00034601049d00034a00009a00039000000a0060f300e0f300038e00021400034400e4e31a64910003920003942224910124d301032d01026d0000140054d300024a20149122149100024c00d4e30014b304926104532104592122626116626112632122632100038600e1e300000000035020692100036e0000000001300001fa00020000036c0004c30003700001e20000000001ea00017400028400029e00d4d300000001031d00011401049d0100ed0c249100016e00010000000000034000002a0000020100ed01049d00037a00034a01031d00011400009a00000a00e4e300026e0060f318249100038c00026600024200020400000000034000000200037a01049d18249100021400038a00002a0100ed0104cd00034c00034a00034600009a0003441a64910c94c1,
  0xe9932024912029110001300003a80003ae0003b40003b618c4910cc4910045930000000005930009931984910001061dc9110000001503111d0911004b1300000000034000000200039001031d00011401091d01049d0100ed0000a80000780000620003ac0001160001001023111423111824911c2911000146006b1300e39300e59300018e2024912029110003a60003a80003ae0003b00c84d10cc49100026c0c44e10000e300000000013000020a00459318c49100000011091111c911114311000b1300000000034000000200039001031d00011401091d01049d0000a800008e0000780000620003a41023111423111824911c2911000146006b1300e39300e4b300e5932024912029110001300003a60003a80003aa18c4910cc49104c4e10044b300000000013000020800020a0d84910c44e10004b300000000013001049d18249100039001031d0c04911804910001480000000001300001fa0002000001fc0004c30004d30001e20c049100000000034000000200039001031d00011401049d0100ed00009a00002a0001000001e800034a00e4e30003a20002660002420002040000000003400000020100ed01031d0001140001000001e800021400039000000a0060f300002a00e4e300e0f30104cd00034c01049d00034a00034600038e01091d00009a0000dc0003441a64910003920003942224910124d300039a00024a00039e0054d32014912214910003a000011021291121e91122691121191121d9110129930019930000000003400000020100ed01031d0001140001000001e800034400002a00039000e4e301049d1a6491,
  0x3400000020003900100ed01031d0001140003b800010000011600000a0001e80060f300e0f30002180003be20e0e120a0e12060e100600700a00700e00700027400013001091d0104cd01049d0000d60000a80003c421231121631101200701600700011800e5930002680003c61109110003c800059318c4910cc4910044d30000000001300d84911984910044d30000000001300003ba0003bc0005930004d31d091100495300e9531de91101e00501a00721a4c10001e20c84c10000000003400000020100ed01031d0001140003b80001000001e800005800039000011600000a0060f300e0f30002180003be20e0e120a0e12060e100600700a00700e00700027400e35300005000e33300013001049d01032d01026d0000a80003c20043530003c015031115431100e5930003330001181442611443212162612123210160070120070000000003400000500000020100ed01031d0001140003b800010000011600039000000a0001e80060f300e0f30002180003be20e0e120a0e12060e100600700a00700e00700027400e33300006200e3930001300003b201091d01049d01026d00009a1109111143110002080003ae18c4910cc49100018e0003330044e30044d31d291104426100e4d30120072162610001180160070000000001300003ba0003bc0043530005931503110000000001e00001040000000001300d849119849100459300000000013018c4910cc49100459300000000000200039001031d00011401091d01049d0000dc0000bc0000a80000781023111423111824911c2911000146006b1300e59300ec9300018e,
  0x15426120632122631120a2610020f300000014426114432120a26120626121626121232100600700a00700e0070120070160070003d80003d41de91121e92100e9531c49210049530000000003400000020003900100ed01031d0001140003b800010000011600000a0001e80060f301091d0104cd01049d0000d600009a0000a80000620001300003dc0c04911804910044d30001ea00e4d30001f400016a00017418e49119a49118a4c10001ba00039200028400029e0002660894c108d4c100025a0003e00045930003e21403110043930003e400e39315231116631101a5930002dc00000011231112631101a5930002dc0000002123112263112223110125930002dc00000010031110091122631122231120131100038200000000011411631121631100e3931403111003110043930000000001300003400000020003900100ed01031d0001140003b800010000011600000a0001e80060f300e0f301091d0104cd01049d01026d00009a00003600002a0002180003be20e0e12220e12060e120a0e10020f30220050060072260e100a00700e00700027400e2730003cc0003ca21291121e9112269110120070001cc0003d00003c80003d40003d621a4c10003d80160072162610003da0004c318c4910cc4910044d300000014826104826100427300000000011801a0070000000003c80001e20cc4910c84c10004d300000001e00701e0050000000003c011031100000000e4d30001f400016a00017419a4910003920124e30a10e10890e10850e108d0e10014e30000000001300003c800059318c4910cc4910044d3000000112311012005,
  0x2063211984c100600720a4c100a00700000010432110492121632121232121e9210003d40003d801600701200700e0070004000440e10c40e10040f30000000001e80001161063210003cc00600700e00700a00700040018a4c120a4c120a26100e6c30003680003da0004040006c30004e30542610c40e10040f30000001984c10d84c10044930000000001e800011600011400e1e300e35300e3330043530003e80003f02123112163110003f60003fa0003fe0003d40003d801600701200700e0070004000003fc0040f30cc0e10c80e10001e30000000001e80001162060e120a0e100600700a0070000001de91121e91100e9531c091100495300000004c0e10480e10001e30000000001e80001161503212063210060070003f805092121e9210003d40003d801600701200700e00700a00720a0e120a26104c0e10480e11542610002e30000000040f30003f40003d40003d801600701200700e00700a00718a4c120a0e120a4c120a26100e6630c80e10d84c11542610006630000000001e80001160002180040050040f30003f21503212063210060070003f40003d40003d801600701200700e00700a00720a0e10c80e10002160001080000001de91121e92100e9331d092100493300000000021800400500033315432115426120632120a26100600700a00700e0070120070160070003d80003d41de91121e91100e9330049330009331dc9110000001403111503111543110003330000000100ed0001e800011600039001026d14626114a26100027400600700e00700a007000000212311226311216311002713000000154321154311,
  0xe2e30004100000f20001100000f600031121291121e9112163110003d40003d801600700041200e00700040000041a0440e10c40e10042e314426120a26120626100a0070060070000000004000001e80001160040050004140042e30044e30004181884c114826120a4c120626100a0070060070000000044e30001e800011600041620a4c100a0070060071063211c692100035020632120692100e9630041e311032111c92100096300000018c4c11984c10004e30000000c80e10001080002160000000003cc01200700000001049d20e4910003ee22249102200521a4910100ed0001e800011600039001031d00011401092d01091d0104cd01032d01026d00040600e33300e1e300040200040800040a00040c0042730003f021231121631100040e00040000e0070120070160070003d80003d41de91121e92121e91100e93311c9211109211009110009330000000003ee0100ed0001e800011600039001091d0104cd01049d01032d0cc0e10c80e10001e30004e31109111103210d84c121e91120632120a4c10003d40060070003d800a00701600700e0070120070000000003ee0100ed0001e800011600039001091d0104cd01049d01032d01031d00400500021810031110091121231121631121e9110003d40003d801600701200700e0070004000003fc04c0e10480e11103210004e32063210d84c100600720a4c100a00700000022249102200521a49120e4910001e80001160044930040f30040050002181003111009110003de21231121e9110003d40003d801600701200700e0070004000003fc04c0e10480e11103210004e3,
  0x24692124632124626100039001031d00011401091d01049d0000dc0000780000620004222023112424912423112429112024910001ba00031800013018049100433300033a0043930049930002f001eb1300024401e39301e9930002ee0002fc0002ec0000000003400000f000000200039001032d10632101092d1c69212063211043212069211c49210049a301e9a300008801026d146261144321004b2301eb230000200042e301e2e300004200436301e3630000140041e301e1e320626100041c2469212463212462610100ed2460e101031d00011400009a00007800006a00041e0040f300433300033a01eb130004200001ca00010a0002440002fc0002f60002ec0c90e10cd0e10092e300000000034000000201092d1c692101032d10632101031d00011401026d14626100007801eb1300004201e36300041c2469212463212462610003900104cd01049d00009a00002022249121a4910024d30124d32664c12663112664910002b000039a00010a00024a00024400039e0002fc0001ec00000001032d24632100039001091d0104cd01049d01031d0000f200011000013000031121291122291121a4912163110001da0027130124d300010a2664c12669112664910002b000039a00031800024a00039e0054d300033221d9110099a300000000034000000200039001031d00011401092d01091d0104cd01049d01032d01026d0100ed0000d600005800003600000a0000ec0000d20000ce00006200005000004a0000200000140003b20003b80001000001160001e800e0f30060f30003e620e49122249121a4910220050003ee00e273,
  0x24291101031d2423112424912023111c291118249114231110231100039000011401092d01032d01026d0100ed00000a00002a0000dc0000bc0000a800007800006200004200002000001401e0f30004240024e32662612660e126632126692100042a0042e31442611443211543111503112162612123210003ce0003930123630122e30121e301e59301e39300042c0041e30004320004340492610450e100033600000000042e00043000000020d4c12092612052612113210091e30000000001ba0001260001280001240012e30090f30e14c10002dc0000002153211553111153110952610053630000000001ba0003ae11c91101eb13000c9300099301ec930001bc01e9930002dc0001be0001c00002ee0099930552612153210001280000000004d30040e30001e00001ba00034000000200039001031d0001140000dc0000bc0000a800007800006200002001e2e31482e10002a40004281103110002080003ae11c9110003ce01e39301eb13000c9300099301e59301ec930001bc01e9930001ec0002dc0001c00002ee0552610000000001300001ba00041c00034000000200039001031d0001140000580002f00043330043530000fa0002a80002f401e35300021c00010e0093330002ec00000000034000000201091d20291101049d20249101031d20231118249100041c0003900001140104cd0100ed00009a08e0e124e4c120e4c10001e201e4d30002c600000000034000000201092d1c692100008801032d10632101026d1462612063211043211443212069211c4921004b2301eb2300004200436301e3630042e320626100041c,
  0x2224c10460e10562610523210124e30024e30123630122e30125c30121e32662612660e126632126692100032200043800043a00042e0004400041e30043231442610004320004460004480c90e10cd0e100043c00000000d1e30052e30054e312132111191114926118d4c11994c10015c30000000c50e100033200000000042600034000000201049d20249119849118c49118049100041c2424910001ba01091d20291124291101031d2423112023111c291118249114231110231100039000011401092d0104cd01032d01026d0100ed00002a0000dc0000bc0000a80000780000620000420000200000140002c60001e221a4c12224c10004360460e10562610523210024e30123630122e30121e32662612660e126632126692100043800043a00042e0004400041e300044200043e0852610c50e10003320000002094c11894c10894c10c94c10054d30000000001ba1103110002080003ae11c9110003ce01e39301eb13000c9300099301e59301ec930001bc01e9930002dc0001c00002ee0000000001ba0041e300432314426100043200043c18d4910cd49108d4c10054d30000000091e30012e31113210a14c10e14c100d1e30000000001300001ba00041c00034000000200039001031d0001140000581043211443210043630043530042e301e35300021c00030e0002a40002f000021e0000fa00d2e30cd0e10002d00000000492610450e105526104d0e10003360012e30041e30613211043210000000003400000020104cd01049d2024910001e22224c121a4c100042619849118c4911804910040e30001e001091d20291100041c,
  0x42e314426100000000042600034000000201049d20249118049100041c0104cd01032d00002a00002000044a2664c125a4c10004500024e32223211443210042e300a2e310432125632100045200000000034000000201091d1c291101031d10231100011414231100007801026d00041c0104cd2664c100042600002a25a4c10024e322226101049d20249100013001032d22232101092d22292100033a01eb131443210042e31c49212424910001ba2429112423112023110003900000dc0000d20000880000140041e300044e00a1e3052321252921004b230049330049930002440002f001eb2300031801e93301e9930001be0099330000000003400000020100ed0460e10004240000000041e300041c0003400000020104cd25a4c12664c100042601049d2024910001302424910001ba01091d24291101031d2423111c291114231110231100011401092d01032d01026d0100ed00002a0000880000780000140cd4910d94910c14910000fa00044c0c90e12460e10024e300a1e32223212222612229210523212529211443211c492100033a0042e3004333004b2301eb130002440001c40002a80002ec00933301eb2300031800000025a4c12664c10094c30002d42624c12460e10024e300000000042600034000000201049d20249119849118c49118049100041c2424910001ba01091d20291124291101031d2423112023111c291118249114231110231100039000011401092d0104cd01032d01026d0100ed00009a00002a0000dc0000c80000bc0000a800007800006200004200002000001400044401e4d30001e200043621a4c1,
  0x3400000020100ed01031d0001140001000001e800011600041c01049d00000a24e49126649100042200a0f300000000041c0003400000020100ed24e0e12660e10002620000000001ba0c14910000fa0cd4910c90e10002d000000000041c00034000000200039001031d00011401092d01091d0104cd01049d01032d01026d0100ed00002a0000dc0000c80000b20000a80000780000620000420000200000141023111423111824911c29112023112424912423112429112024912029110001ba00013018049118c4911984910004260004540860e109626109a4c10004562662612660e12664c126632126692100045c0042e300030e01a2e30002a400045e1043210043630043330002f00000fa0001c400046000d2e30cd4910002d400000000000201031d00011401032d0000421552611513211453210093330093630002a801a3630523210000000001ba2223212123210043230123630121e31103111143110002080003ae11c91100043800059300069301e39301eb1300099300042e01e59301e69301e99300045a0001c00002dc0002ee0000000001ba1442611443211543111503112222612123210006930003930005930124e30123630122e30125c30121e301e69301e39301e59300043800042e00045a0002dc0004580041e30003ae11c91101eb1300099301e9930001c00002ee0000000cd4910d94910c149100969300000000042e0001ba0002dc0000fa00019c00044600d1e30004481213211119112092610013630000000003400000020104cd09a4c101026d0962610100ed0860e100002a0024e300013c0a2261,
  0x200000f20040f300046600047c0450e10490e104d0e105532100047e0042e300426300047000926314626115626115231100048010432100436301a3630002fc0000000513210553211623210613210123630013630000000513210553211442611443212222612062612162612123210613210123630013630000000000f20040f30004680001ba00034000000201031d0001140001000004660003900100ed0001160001e800000a01e0f300046a00046c0000fa00041c01091d0104cd01032d01026d00007800005000004200002000d0f30850e108d0e10890e10004762662612664c126631126691109526114131110131100047a1442611443212222612062612162610a12612123210123630123330013630053332113210000001c19111013111413110000f20100ed01031d0001140001000001e800011600039001092d01032d01026d0042e30002b00002b600047015231100047800433310432110492116232121e921012333012b1300533300db132019112013110003ae00000001a33300d3330000000040f30003400000020100ed01031d0001140001000001e800011600041c0003900104cd01032d01026d00003600004200002000046e24e4c10004742063210002b01443210042e30000000004720042e30042730002b600a27300000014426114432122226121626121232100236300000001e2e30092e30000000003400000020100ed01031d0001140001000001e800011600000a00042200a0f30000000100ed0001e800011600039001031d00011400019c00010e0001ec0000000c90e10cd0e10c50e10c14910090f3,
  0x11401091d01049d01032d00009a00048e2224912223212223112229110001300001e210432100433301e4d30002ac0002c60000000003400000020003900000200042e301e2e300041c01032d01031d0000420000141163112563112163211043210041e300436301e1e301e36300043800044600021e0001ee00d3630c90e10cd0e11153110004700000000001141123112529112123212129110001cc1043210001100041e300436300427301e1e301e36301e27300043800044600021e00d2730000000003400000840000500023330023a300042600000000041c00034000000201032d00008400005024632125232125632126632100048a0023330023a300042600000000041c00034000000201032d26632125632125232124632100039001031d00011401091d01049d00009a2224912223212223112229110001300001e210432101e4d30043330002c60002ac00000000041c00034000000201032d01026d00004200048624632125232125632126632100a3630004720023630043632223211043210000000003400000020100ed01031d0001140004620001000001e800011600041c0003900104cd01049d01032d01026d00009a00000a00008e00004200002000048218049120e49122249121a4910003ee0004220020f30124d30124b32662612660e12664c126631126649100039a00010a00024a00039e0004840054b300035c0894c11492612092610001ee1442610042e30000000450e10490e105532100047e0004700042e30000000003400000020100ed01031d0001140001000001e800011600039001032d01026d000042,
  0x4722664c10004b20450e10490e100047e0000000004ac0004ae0004b00012e300136308d4c11113211513212113210053630000000852611452612052610052e30000000894c11492612092610052e30000000a12611612612212610052e30000000012e300136308d4c11113212113210051e30000000440e104426104432120e0e12220e12060e120a0e12162612123210021e30123630122e32662612660e126632126631126649100049c00046400042e0004a60000000004a40a10e10850e108d0e10890e10012e300000000049c00049e0004a20004a01452612050e10052e30000002090e11492610052e300000000049c0012e300136320d0e11513210052e30000002210e11612610052e30000000450e10490e10610e105532105132100136300000000041c00034000000200039001091d0104cd01049d01032d01031d01026d0100ed0000360000420000200000140040e30044e300048804a0e108a0e124a0e114a26124a26118a4c124a4c120a4c120a2611442610042e301e2e30002a400048c00049000049200049600049426631126649100010a0004980450e10490e104d0e105532100047000000000034000000200039001031d00011401049d00008e00046400d2e30001ec1552611492611453210001e00092e320249120e49122249121a49118d49120d4910124b30054b30000000003400000020003900000200042e301e2e301032d0000420000141063212063211043210041e300436301e1e301e36300043800044600021e0001ee00d3630c90e10cd0e111532100047000000000041c00034000000200039001031d,
  0x20100ed01026d01031d01032d01049d00041c0004a80104cd0004be0004cc0450e10490e10513210002fc0013630612e10613211442e11043210043630000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a80003900004c00042e30004c40004c60004ca01a2e30004c824e4910004640000000460e10860e114626101e2e300000000034000002000000201026d0003900000140000420100ed01031d01032d01049d00041c0004a80042e30004c60004c400049a1844e10044c30104cd01a2e304e0e108e0e118e49124e4c10004c201e2e300049415231100000005626109626115626101e2e300000004a0e108a0e114a26101e2e300000000034000000201031d00041c26631100010a0104cd2664c100039001049d0100ed04e0e108e0e118e49120e4910004260001b60003a60001e60001f00000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800049a0003900104cd14426114432120a2612222612062612162612123210023630122e32664c126631126649104e0e108e0e118e49120e49100042600010a0004640001b60003a60001e60001f00000000004bc0c90e10cd0e10c50e10092e30012e30042e31442611443210612610a12611612612212611213210053630000000004b41442610042e30004b60004ba0004b808526114526100d2e300000008926114926100d2e30000000004b60092e308d0e100d2e315132100021e0013630043631613211043210000000450e10490e104d0e10092e300000000426320a261206261144321,
  0x3400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800049a0042e30004de0004dc0460e10860e114626110632120632101e36310432100436300000000041c0003400000020003900104cd01026d0100ed00002004a0e108a0e118a4c124a4c10004c40001b60002200004b60001e400d2e300d4e30004ba1453210001dc0000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800049a0004d200002a0004da25a49126649100a4e300000000034000004200000201026d01032d0000140000200100ed01031d01049d00041c0004a80004d00004ce0004d80042e300049a0004d20104cd0004d60004c80004b60004ba0004d400013400037a00045600d2e300d4e32664c11453210001dc00000005626105232101236301a3632223210043631043210000000001ba0c90e10cd0e10002d40c14910000fa0000000001ba0003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a80042e30004d00040e30004c80004b60004980004ba0850e108d0e10092e300000000041c00034000000200039001049d0100ed04e0e108e0e118e49124e49120e4910004260002140001b60003a60001740001f00000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800049a1844e10003900104cd00004a24626124a2612562612662610004720046630042e300a66300a2e319a49125a49109a4c121a49104e0e10004260001b60001ba0003a60001740001f0000000000340000014000020000042,
  0x1091d0104cd00009a0000880000782660e100019e0021e30022e300047219a49125a49125a4c109a4c121a49121a4c11123111523110523211d29112529212529112523212523112123212129212562612162610001ba0001300c04911043211c492100033a0003d6004363004333004b2301eb1301e4d30002c001e36301eb2300031800024400029e0002840002fc00d4d30002ec0892610093630000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800039000011401091d0104cd00009a0040e300049a0004ea2460e124a0e124e0e12660e100035800019400047219a49125a4c121a4910042e30003a60001e000a2e301e4d30004662163112029110002c60000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800049a0000840004d20004e80004e224632125232125632126632100048e00a3a32223211043211443210043a30000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a800049a0004d20004d00001140000840552610952611552610004cc0004e40042e300d2e300046424249125a4912664910001000001160001e80004e600019400042200000000041c0003400000020003900104cd18a4c124a4c10001b60001e40000001552610952610552611442611443212222612062612162612152612123210023a30052e32664910004640000000004d000034000000201032d01026d0000420004ce0004e014426114432120a2612222612062612162612123210123630000000004d00004ce,
  0x3cc00010000e0070004000000000004f400034000000201091d00041c0004f026691101031d26631101032d26632101026d2662610004ee0100ed0004ec0c40e12220e102200520e0e100001400002000004201049d0004a80003900001140004f200011000013020291121291121e91121a4910001000003d40004000003d800e00701600701200700000000034000000201091d00041c0004f026691101031d26631101032d26632101026d2662610004ee0004ec0c40e10000140000200000420100ed01049d0004a805626109626115626111631121631121632110432100436301e36300049c0004f20000f200031100000000034000004200436301e36300010a00000201031d0001140000580043330043530002a80002ec01e3530002f400021c00021e00933300d3331019110000000004ee0003400000020100ed0004ec0c40e120a0e12060e12220e120e0e100001400002000004201026d01031d01032d01049d00041c0004a800039000011401092d01091d0104cd00009a00005800000a00002a0000880021e30022e30020f30024e30004721123111523110523211d291125291125232125231121232121292121291109626125626118249124249120249125a4c121a4c10001cc1043211c49210001100004d60c0491004363004333004353004b230003d601e36301e35301eb2300031801e4d30002c000049c00021c0002840002ec00d4d30093630890e10000000003400000020100ed0004ec0c40e120a0e12060e12220e120e0e100001400002000004201026d01031d01032d01049d00041c0004a800039000011401092d,
  0x21532110432100436300d3630123630004d82129110002ec0001100043330000000004ec0c40e10004ee00041c00034000000201026d0004f026626101049d2664910004d60100ed2060e10000202220e120a0e120e0e10004f40122e301032d2663210005020004fc0004fa0004f801031d26631100010a0000140000420004a800000a2210e10a10e10005040052e30050f31043211413110120f30043632024910004600001300043330000000004ec0c40e10004ee00041c00034000000201026d0004f026626101049d2664910004d60100ed2060e10000202220e120a0e120e0e10004f40122e301032d2663210005020005060004fc0104cd2664c100002a0000420012e320d0e108d0e118d4c10004a00054e30123630124e321232109a4c11043210005000000000852611452612050e10052e30000000005022210e10a10e11613210052e30000000450e10490e104d0e10610e10553210012e30000000003400000140000200000420000020100ed01026d01031d01032d01049d00041c0004a80043630004ec0c40e12060e12220e120a0e120e0e10004f40122e30004fa0004f80004ee0004f02664910004d626631100010a01091d26691101092d2669212663212662610001140000580000880000840004f605232105e9210001160004d80123a3012b2300010020249100013000435301e35300021c00021e0004fc0004fe00936309526111532100d3530000001113210003180053a3004b232119211c49210000000892610004a200000001031d0001141423110003ee0001000000000100ed20e0e100039001031d000114102311,
  0x104cd09a4c100013400d4e30002460084cd0a64c100019400000011032111432111c921000b1300000001a2e300003e00000000831d00010a00892d00832d1003111403110001601c0911000244004b1300000000d3330000560001220000001824910c249100249120249100051400052200831d00849d00010a0005240000a001e4d30000000002c000d4d30002840000002024911824910c249100249100041c00009c00009401e4d301031d01091d2023112029110002c600000000003001e4e30000000c40e10004140c04910002180000000003c80001300044d318049118c4910002180004d30001041482610042e300000000026c0002c600000000041c00034000000201031d24231100010a01091d20291101049d2024912023110104cd0100ed24a0e124a4c120a4c100032200051400026c0002c60000000054e30054d30124e309a4c121a4c101e4d30005140000000001e20003d60c04910000000012e30004a008d0e10000000005022123210005040123630121e30004aa00000000041c00034000000201049d01032d01026d0100ed0000840000420000200004ec0c40e120e0e12220e12060e120a0e10004ee0004f02662612663212664910004d600050c1442611443212162612123210122e30123630004e40004a60000000003400000020100ed0004ec0c40e120e0e10004fa0004f80004ee01049d00041c0004f02664910004d601031d26631100010a01032d26632101026d26626120a0e12060e12220e10000140000200000420004a800011401091d0004f40122e300050200050a0005080952611552611153210052e3,
  0xc40e100041c0042e300d2e30004c60004ca0122e304e0e108e0e101e2e31423111523110023530005322663210043632053211043210000000460e10860e101636300000014626115626115231101236300000024632125632126232115032100036325232100a36300000000024c2624910000002050e12620e100000024626124a26125626126226126626100227300000000011410231114231120231101639300000015231111231100011421131121231100133301633300000020d49124249124e4912664912624910020f300000024231125231125631126631100a3330023630003f026231100000000010a20131100d3330003f00000000952611552612152610052e30000000c84c10480e11884c10044e300000000053800053c00053e00053a0962611562612563211163212562610163632053212113212213212153212092610013630000000001141123111523111d2911252921252911252321016333016b230169930001cc205321211321221321215321001333001b2320191121d9210001be0001101049211c49210049930000001223212622612623211623210a22610004b00004ac2092612152612113210163630013630000000023630123632663212662612664c126631100042e0004b200000000011404e0e10060050562610622610523210001000021e30123632423112663210662612664c100042e0004b200000000826d00831d00849d0084cd0004b00004ac20926121526100010a0012e320d4c118d49120d4911884c10005140044e300052400013600000000052c00d2e300000000d36300004801a363000000,
  0x5320004780003631503210503211103210043330000000100ed0001e800011600039001032d01026d1562612563210001ee1453210000000001a00002180000f608c0e10000020100ed01031d0001140001000001e800011601049d01032d01026d00004200003600000a00005000002024e0e12660e10020f32224910002520001b208526114526104526100010a00025e0000000942610882610100ed0001e80001160003900104cd01049d0002e300e2e30003ee00034a20e4c10004e30984c100000020526121626122226122626100227300000000000201032d01026d0100ed0000200000140005661442611443211442e12053212052e100056800056a00041c0005600840e12162612062612260e120e0e10022e30000002460e124e0e12660e12523210021e300000020526100000200039001092d01091d0104cd01032d01031d01026d0100ed0000420000dc0000880000500000140c50e12050e10840e10c40e100041c00050e0005402462610000000005640c50e12050e100055c00000000000201026d0100ed00004200002000001400056200041c0005600840e10842612162612062612260e120e0e10022e300000001032d0100ed2460e124e0e12660e100055e0021e320532125232100000000000201031d0001140003900100ed00000a0003b80001000001160001e80060f300000010432104432101032d01031d01026d0100ed2460e124e0e12660e10004fa0021e30022e311231105232109626125626100025c20526100436308426100000000000200039001032d01031d01026d0100ed0000580000200840e10440e1,
  0x21626100010a0160f30162e30162730163330163630050f30004ac00054420926100136300127321132121131115131111131100054611432105432101431100d3330043330000000005500000fe00010000600500600700a00500057c0004b00022730162e32162610000000000e30000fe00010009426105426115426100034000041c00005000000200003600004200057e01026d01031d01032d01049d01091d00058000057a00427300011000013001431100058414532100057425232100227300a3632623210043631143210000000000fe0001000060050005820022732224911229112623110163331513111413111553111613110013330000002563111163212163111513111413111553111613110163330013330000000000fe00010000600500600700a00500a27301e2732563112563212562611413111553111453211492610092730000000000e30000020100ed01031d0001140001000001e80001160003900000360001ee0002e300057a00a27301e27325631100d27300010a0000000450e10c50e12222610005500162e30004b00000000942610542611542610042e30042730004140000f20000f60000000000020100ed01031d0001140001000001e800011600039001049d01032d01026d0000420000581562611523110003ee16226116231116232100a3530002ac00a36324e4910003f00001ba0001ec0000f300031110031100435300433309426105032100036300000000000201031d0001140001000005740100ed0001e800011600039001032d01026d0000502662612663211452611053212053210001ee152311,
  0x1049d01032d01031d0100ed00004200009a00000a00002a0000b200008e0000e300a00700059424e0e100a0f300e0070000f30003cc01636300059800059a1804910001b20005960000002624911a24910cd4910d94910c14910e14910164b30014b300000025a49125a4c10cd4910c94c10090e30000000000e300051e00013000a4d300a69300a4e30046930004e315432100012c26232100042e2624c10e14c10c94c10cd4c10012e300000000026d00003600227300000201026d0005920005600005500000fe00010000600500600700a0050003900000200162e30104cd01049d01032d01031d00004200009a00000a00002a0000b20000e300a0070004d60c90e10cd0e124e49125a49126249100a0f300e00700a4d300a69300a4e300013000051e0000f30003cc0004e31804910001b201636300012c0046932624c10e14c11543210012e326232100042e00000022226121626100227300000000058600026d0000200000500000a800000200000a00003600004201026d01031d01032d01049d01091d00039000058e0005602222612162610022730000000000e300d0e30000fe00010000600500600700a00500055000058800058a0022732222610160f30162e301627300058c0050f300010a0001ba00021425231126231124e49125a4912624910004e311431100a5930003bc0000000005440004ac22226100026d0000fe00010000600520926100053c0012e300127315432111432105432100054a0042630001300001a000433300021800a3331123111d29112529112523110001560001cc000162000000256311256321116321,
  0x3900000200162e300056000055001091d0104cd01049d01032d01031d0100ed00004200000a00002a00008e0000500005a800059e0005900004b00004ac00054400058c0892610090050012730012e30050070814d108d0e108d4c10000fc24e0e10001682624c125a4c100a4e30004160004e300012c2624911a24910002260164b30054b30000000553210513210492610612610013630000000002630000e30000fe00010000600500600700a00500026d00000201031d00003601026d00059200056025631100010a00055000025800004215626101032d1163210163630000500163330162730003900000200162e32563210104cd01049d0100ed00009a00000a00002a00008e0005a60005900004ac0005440892610012730012e314131110131108d0e108d4c100533324e0e12624c125a4c100053c20131100054a00a4b300a4e300041605432101431100051e0044b30000000000e30000fe00010000600500059a0005a20005a424e0e124e4910004d60000000000e300051e00013000a4e30005a00004e319849100000025a49100059800046400000000a4d300a4b300a4e30044d30044b30004e30984c10543212624c10e14c100042e0c94c10cd4c10012e300000000026d00003600000201026d00059200056000055000039001049d01031d0100ed00000a0000200000fe00010000600500600700a00500227300059c00057c00025824e0e100010a0001ba00a0f32624910000f30001b200000000026d00003600227300000201026d0005920005600005500000fe00010000600500600700a0050003900000200162e30104cd,
  0x18149100166300012800d4e32194c120d0e10884c100054200000000026d00003600000201026d0005920000fe00010000600500600700a0051622610162730012730003900000200162e30012e300005000006200008e00000a0000420100ed01031d01049d0005600005500005ae0005b00160f301092d01091d01032d0000dc0000bc0000a800008600007800001400a00700a0f300e0070003cc0163630161e30013630005b22620e10cd0e100051208d0e120d0e12523212563212623210052e30051e30050f31513111119211019110001ba26231125e92126292126291125a49126249100a99300ab1300011000a59300ac930001b20003b600052e0003b40000000880e10480e10042630001e00005482624911a249100054a1413111013111814910167230057230000000000fe00010000600500600700a00500a0070452610050050492610552610612610012e300127304d0e10000fc24e0e12620e100a0f300e0070880e10480e10003cc0042630001e001639300054800059a00054a14131110131100539300000000026d00003600000201026d0005920000fe00010000600500600700a0050003900000201622610162e300056000055001092d01032d01031d0100ed00004200008800001400a0070002630005ac0452610492610552610612610012e304d0e124e0e100e0070003cc0163630013630005aa05192125232125632126232125e92126292100a1e315432111432105432100ab230001e3004b231d09210000000002630000e300026d00003600000201026d0005920000fe00010000600500600700a005162261016273,
  0x54d30a14c10994c10014e30852610450e124a26124626124e0e12620e100a0f308c0e10cc0e104c0e10040f30000000000f200031100000000026d00000201026d16226100003600059200056000055000039001031d0100ed0000420000500000200000fe00010000600500600700a0050005ae0005bc00057c0002582620e100010a0880e10480e10005480042630000000000fe00010000600500600700a00500026d0000020100ed0104cd00003601026d0005920005600005500003900000201622610162e30162730005ae00005000006200008e00000a00004201031d01049d0005b00005ba01091d0000a80005b80005b60004ac0a126122126116126100059a00527300010a0001ba0001cc25231125631126231124e49125a49126291100a3930001b200a4b300a5930002080004b30003bc0000002092611492610892610052e30052730c90e10c94c10002142620e12624c10880e100054200000000026d00003600000201026d00056000055000039001091d01049d01031d0000a800008e0000620000fe00010000600509526121526100054415526100059a00527300010a0001ba0001cc25231125631126231124e49125a49126291100a3930001b200a4b300a5930002080004b30003bc00000000026d00005000006200008e00000a0000420000020100ed01031d01049d00039000003601026d0005920005600005501622610000fe00010000600500600700a0050000200162e30162730005ae0005b00160f30104cd00002a00004a0012e30012730005b424e0e118e49124e49124e4c10cd0e108d0e10166630164e30001ba,
  0x4d60002dc00000011431111031110031110432100033300000000008001233300000000d33300047800008000000014a26100008200055800000001e33300008000000000849d00041c0003400000020104cd24a4c118a4c10000200003900952610852610100ed01031d00011401049d2424910001000001e800047001026d00002a2624910005da0005140005dc0012e30162e320a26120a0e100051e0005420005d00000000005140a10e10a126100051e0005420005d00000000994c10a14c12224c10014e30164e30000000104cd00034000009a0024d300a4d30002420005141a24c100000000002201e2e30000000000260003900104cd0100ed00037a24a0e118a4c124a4c10001b60002200000000004fa01031d0001140003900002180000f600031d00049d0002021403111003110001c600007a0002880043931413111013110000640002a00000000005ce1442610442610042e30000000002d80002e30044e305426100000000002a00002c00026d0003400842610984c10884c108c0e10004e30000000620e10a20e12220e11a24c10164e32624c12620e10001ba0004d60004420005c40005c80005c60610e104d0e10001aa0014e30054d30994c10000002194c12214c120d0e10014e30000002624c10001280054b30001aa1a14c10000002620e10004d60001ba0450e10850e10005520050f300000000010000049d00036800008e00002a00000200000a00009a0100ed01026d01049d0104cd0003900001160001e82224912624911a24912624c10001ba0164e30164b30164d300039a00044200024a00024c00039e0054b3,
  0x215311001b1300000020131120191124231125231126631126231125e911002b130000002163212163110005e80000000000fa00060800d27300900508526100500700000000003c01e27300000001e33300005600000000d33300533300433300060010432100000008427100427114427104427100034000050e0000500000420163330163630005f80006060000fa00060800d2730090050852610050070000001452611552610092730000001413111013110002e400533300433300060010432100000000034000003600000a00002000041c01031d00011401032d01026d0100ed00427114427104427124e0e12660e10005f40004fa05626109626125631125632111632125626100010a0005f60006020004660020f30040f32620e10c40e100000000034000004200050e0163630005f800010a01031d0001140000580163530000500163330000d200004c00041c01091d1c2911242911016933016a630005fa10432100042e0005fe0006000000000005ee2113210000000005fc0059330053331dd911145261161321001a6300000012132110532111d911001a6300000000010a0043330043530002ec0002f400935314131110131100d3330000000452610552610513210002fc00136300436306132110432100000005626109626125626101e27314926108926100d2730492610000002660e124e0e10022e300a2e32620e10042e30c40e10000000005f01443210443210043330000000003f000433305432105032104826100036300000020532122132121532100136300000000010a11e9111269110001620000e4012b13000000,
  0x1141023111c291100091d1423112029110001560000f80006220000fa0006240000140000200000a80000d20000dc0000020000420003b80100ed01026d01032d01049d01092d0003902423112424912429111824910169931e1911121911016593005993005b130cd4910d94910004d60e149116131100959324a0e124e0e12660e100062c0169330059330050050001c404526114532100056a2620e126226100051e0006280002180001a00001040042e31543111442611482610005560000000001302660e124e0e12460e124a0e105626105232100236300a2e300a36300a1e30622610623210629212620e100051e0006280002180001a000062a0001040042e3150b11154b1114426114826100036300000000021800033a00052e0040050041e30000000001301804911003110045930000000c50f10c90f10090e300000000091d0000f80000fa0080ed00849d00891d0004d600010e00019c1e19111219110051e30059930000120000e00169930003900000000001141023111c291100091d1423112029110001560006200003b800831d00891d1513111113111d1911005b130000002423112429111513111113111d1911005b130000001c291100091d2029110001560000f8001b1300061c0000620000e80000020003b801049d00039024249124291118249101639311d9111dd911016d13001393005d1318d4910000000000f80000fa0080ed00849d00891d0004d600010e00019c11d9111dd9110050f30059930000060000e000039001699300000011d9111dd911005b1300000000891d00831d21191121d911221911,
  0x200000f80000fa20a0e12060e12220e120e0e10006441053210013330050050006482660e100019c0054d30005160054e30124e309a4c121a4c101e4d30884c108c4c10984c10004d300000000002a0000580000b20000200003ae0001100003b4001b130000740003900104cd01032d01026d0100ed0000f80000fa00051e0cc4910d849120a0e12060e12220e120e0e10006441053210013330050050006461543110006930002a60006482662612660e114926100019c0013530054e30124e309a4c121a4c101e3530c84c10003530000000000420000200022e30004720562610003330005e0000000001b1300007401032d0000200100ed20a0e12060e12220e120e0e1000644000110004b130006421dc911000b130000002663212563210022e3000000001b130000740100ed20e0e12220e12060e120a0e100004200004c00002000001401092d0104cd01032d01026d0000f80000fa1053210013330050050006400022e30122e32662612660e12664c10004fc001a63000510012a6305432105e9210043330005e00000000562612163210005e00543210043330000000003ae0001100003b40043930049931543111dc911000b130000000cd4910d949100159300000000849d0000020003b801049d2424910000001423111023110000f800011400091d20291100062200062e00061e00063000063200063600849d0000020003b801049d2424910000000000f80006340055930cd4910d949100159300000019949118d49100159300000011532111531100832d2423110003b80000000000a40000ac01049d000390182491016593,
  0x43330005e004a0e104e0e105626105232100053400021e00008201a363000000001b1300007401049d1824910003ae0001100003b420249100021800039001092d0104cd01032d01026d0100ed0013130000f80000fa00004200064a00065a004b130006461dc9110001a00001040003be000b130004260041e30042e30043630043330001c400065600065c00065e2662612660e126692126632100019c1059210013330005e000064005232100031c01a36300021e00000000001400a1e300013c25292100064010592100133300000020a4c1000652000000001b1300007401049d20249118249100064a0000f00003ae0001100003b400021800039001092d0104cd01032d01026d0100ed001313154311000b131dc91100064c0001a00001040003be00050e0004260049630048e300033300064e0006540006560006580013330006480005e004a0e100000010532110592125232125e9210029a30000000000f80000fa0460e10860e12460e10002f600010e00000000042600050e0000422222612224c11482610006520005560006501053210460e10013330005e000000008a0e124a4c100051800052600000000004200003200a8e300055605e9211053210005e000133300000000042600050e00002a00009a001b1300007401049d18249120249100039001092d0104cd01032d01026d0100ed0000f80000fa2660e12664c126692100010e00019c1059210054d30013330005e00460e104a0e105626105232105e92100051600031a2222612224c100030e1482610005140005260002e300018018c4c10044e300000000002a00009a,
  0x49d0001a000051e0002180006280000000000a40000a60000ed00031d00049d0001a000051e0002180006280000000c60e101031d01049d18249100015400066e0006300000ed00031d00049d0001a000051e0002180006280000002023112024912060e100051e0001a000062800021800000000063a0006380001101c29111423111023110000f80000fa00011400063400063600063200063c00066a0003b80080ed00826d00832d00891d00010e00019c10532111d9110054b30050f3001333001933001b1300008c00000e0000e400016000015601eb130100ed01026d01032d01049d0104cd0003900002182023112024911824910006680460e10860e12060e100e0f30001a00003be00000000063a00063c0006360006320006340006380001101c29111423111023110000f80000fa00011424291111d911001b130000740000e400016000015601eb130100ed01026d01032d01049d0104cd0003900002182023112024911824910006600080ed00826d00832d00010e00019c1053210050f300133300193300000e0006680460e10860e12060e101e0f30001a00003be0000000054e30000c60054d30000c20002180006660001a020a0e12220e120e0e10124e309a4c121a4c101e4d30884c108c4c10984c10004d30000000054e30000c60054d30000c200066420a0e12220e120e0e10005160000000000ea0054e30000c60054d30000c20003ae0001100003b400021800010400051e000662154311000b131dc91100493301e93304a0e104e0e10005162223212224c11443210005140001360002d80044e30000000042e3004363,
  0x1423110006700104cd01032d01026d00826d0084cd00067e00068621a4c100068000068800063215526100068a2090e12050e10005c800000001031d00011401032d01026d0053330052e300536300067c0000820962610562612163212162610005e001e3630005e80005f20000000006720100ed01031d00011400067000039001049d1824910001540006740006302023112024910006762220e120e0e120a0e10104cd00067801026d01032d01091d1c291120291100067e00068621a4c100068000892d0084cd00832d00063a0001ba0000fa00010e1423110006840054e318d4911915911a15911894c10006820013931053211453211c59210000660002a0005993005b130000e00000e401eb1301e99300063e0000000884c108c4c10984c10004d30000000006720100ed20a0e120e0e12220e10006740003900104cd01026d2090e120d0e12195912050e12215910014e30012e300068000002400067c21a4c12162610004c60884c108c4c10942610842610002e300000019949118d4911a15910014e30000000000c60124e300000000892d0084cd00832d00826d00067400063a0001ba0000fa00010e00021800011014231100011408c4d10984d10884d10005240000a00005930000e300800501e4d31109111503110003b408426100400909626100433300015c00024400067a0005e005232100067c0005440004a60000820123630000000000240122e300000000891d00832d00831d00826d00063a0001ba0002f400933300063215526100d3330000000c04910006280000000001a000051e0002180006280000000000ed00031d,
  0x5c000010a0001ba00831d00000201031d01049d00069a00056024e4910001da00000000011000091d00010a00831d00000201091d01049d01031d00006a0001ba00063a0005c000013022291121a4910003ec00000000067201031d00011400039001049d18249100015400067400063a0100ed01026d0104cd0006700006302023112024910006760006960004d60001ba0000fa00019c00069400000020a0e120e0e12220e10080ed2260e100002000002a0024e30022e321a4c12162610884c108c4c10842610000e300000000067201031d00011400039001049d1824910001540006740006302023112024910006780100ed00067620a0e120e0e12220e100063a0006700104cd0006920080ed2260e100009a00002a0003b80024e300069000000000067201031d00011400039001049d18249100015400067400063a0001ba0000fa0006302023112024910006780100ed00067620a0e120e0e12220e101091d2029110001101423110006700104cd01032d00010e00068c00002000009a00002a0003b800064400068e0006900006800024e30054e32664c11894c100068210532114532100068a0000000001ba09a4c121a4c125a4c100068600052401e4d30000000006720100ed20a0e120e0e12220e100067401031d0001140003900104cd2090e120d0e12195912050e12215910014e30014d300068009a4c121a4c101e4d300068600000000067201031d00011400039001049d18249100015400067400063a0001ba0000fa00010e0006302023112024910006780100ed00067620a0e120e0e12220e101091d2029110001101c2911,
  0x91d0000800006ac00000001032d01031d01026d14626114a2611562611523111622610023630004801663210000000100ed01031d00011400010000011601091d01032d00091d0006aa0163331163111229111123111063210005e600000001031d01026d1462611562611523111622610005e60000000100ed01031d00011400010000011600039001049d01032d0c149100059a25a49124e4912664910004fa0024b301633310632100000000011000091d00056000004200008e00007800005001031d00011400039001091d01049d01032d01026d0100ed00069c0005c02423110001da25231125631126631126231104e0e108e0e118e49124e0e124e4910006160023330164b31814910c14911063212463211462610054b301636300049c00000000069c00011000091d0005c00100ed01031d0003900001140006a01413111013112013110006a20080ed00826d0c50e10450e100012400539300533300000e00006600054e0000800001220001000460e10060050000000005c00006a020131110131114131101031d00011401026d0100ed00069c00011000091d00006200003600056000069e0005500001000852610452610001e80001160053630052730002580005e201627300000001031d00011400039001091d01026d0100ed00069c00011000091d0005c000831d00007800000a0000360005602423110001da25631100055004e0e108e0e124e0e10006160852610452610160f30c50e10050f30000000005c020131110131114131100039001031d00069c00011000091d00063a00054e0c149100539300000000011000091d,
  0x612610552610492610006ae0162e30012e304d0e12660e124a0e124e0e12460e10002420020f30164d301669300059a2624910002260056930000000005c001031d01091d0001100006c40006a400011400039001049d01032d01026d0100ed00069c2423110001da25231125631126631126231100055004e0e118e49124e0e124e491002b130023330164b30004d618149111e9112463211462610054b300055a0005aa00000000061620131125631100000001031d0001140006ba00039001026d0100ed00069c00011000091d0005c00006a414131110131120131100539300006600054e0001000006b00001e80001160053330005020005aa0000240162e30005e21622610000000884c10c84c10040e300000000011000091d0006ba00056000004200003600000a00006200005000002001031d00011400039001032d01026d0100ed00069c0005c00006a40006a600069e1413111013112013110001000006b00005500053330001e80001160612610552610492610006bc2660e124a0e124e0e12460e12620e10020f300000004d0e10012e30162e314626114a26115626115231116226100055800233300049c1663210000000005c00001300001100100ed01026d01031d01049d01091d0003900004f820e0e121626100011420231121231121a49121e91100011c0004fa0001000003d40004000003d800e00701600701200700000000019c0001280050f30006b60000000002d40c90e100000014526100025804526100533300012410532124a0e100056a00000000011000091d0005c000013000063a00054e20d491001393000000,
  0x26631126231104e0e108e0e124e0e124e49124e4c100233300012a0004d61814910002b00054d30000000005c000011000091d00007800056001031d01091d0006c400003600000a00008e0000620000500000200001140003900100ed0006a614131110131100069e0001000001e80001160160f30006d62660e124a0e124e0e12460e12620e10020f30000000100ed01031d0001140001000001160001e800039001032d01026d00011000091d0006d00006d20006d40450e10552610492610610e104d0e10012e30162e314626114a2611562610005e200227300049c1663210000000100ed01031d0001140001000001160001e800039001026d00069c00011000091d0001300001240053330001280006a80050f30892610952610a10e10012e30162e31462611562611523110005e600000024a26125626124626126626100227300000001031d00011400039001049d00069c0005c00001301623111223112624910163930004d600539300000000039001031d00011000091d0005c000013022126121526120526121131120d4910013330013930006b000006600054e00000000039001031d01026d0005c00001100006ca2113112213112153110006b20006b000055000133320526100000000039001049d01031d01026d0100ed00011000091d0005c00001302423110001da26231100055008e0e124e49100012a22126120926120d4912194910014d300000001031d00011400039001091d01049d01026d0100ed00069c0005c00001300001100006a40006c40006c614131110131100069e0001000006b00005500001e8000116005333,
  0x3600039001032d01026d0c50e10005740001ee14a26100227300056c16632110532100000001031d00011401026d1452611492610013630012730005e201627300000001031d00011400039001049d01026d0005c000013024a2612462610006d200054a1623111223110013930163930000000100ed01031d0001140001000001e800039001049d01026d00011000091d0005c00001300001da25231125631126631126231124e49100233300012a0006d20004d620d4910004ca00024c0004ba0000002090e12210e12050e120d0e10010f300000000011000091d00050e00056000000a00007800006200005000002001031d00011400039001091d01049d0100ed00069c0005c00001300006c40006d80c40e10042e30006da14131110131100069e0006de2660e124a0e124e0e12460e100013c0004fa0020f31163112624910163930c149100539300000000011000091d00000a00050e01031d0001140003900100ed0000620000200000500005600005c000007801091d0006c40006d80c40e10042e30006da00069e0001000001e80001160160f310131114131100003600008e01032d01026d0006d00006d20006dc0450e105526104926104d0e10004701462611562611523110005e20023330005f81663210000000100ed01031d0001140001000001160001e80006da10131114131100039001026d00069c00011000091d0001300001240053330001280006a80050f30892610952610004701462611562611523110005e60000000003900104cd01049d01031d0100ed00069c00011000091d0005c02423110001da252311256311,
  0x1163110162730163332620e11e29112629110c40e1000156016a630042e30001c40006f80006fa00527300061a005333085261089261001a6312131100000001026d25626101031d00011401032d14526100058200000009526115526100527300000000010e0006b80000000006e000011000091d00050e00056000000a00006200002001031d00011400039001049d0100ed0005c00001300006f20006f024a0e124e0e12460e10005f400054a0004fa0001da11631121131122131121531101639300139300000000039001031d00011000091d0005c000013000063a24231100054e20d49122149121131121531100139300000000069c0006e00000fa00010e00011000091d00050e00056000005800003600000a00006200005000002001031d00011400039001049d0100ed0005c00001300001000001e80001160160f30006e20c40e10042e30006e42113112213112153110006e60006ee1623111223112624910162e30163530004d60004ba00135300000000011000091d00006200000a0000360005600005c000002000005000069c0000fa00010e0006e42113112213112153110006e60100ed01031d0001140001000001160001e800019c00039001032d01026d0006e80006ec1063211462610163930001ee0013930cd0e100000000011000091d0000360100ed01031d0001140001000001e80001160005c000002000005000056000069c0000fa00010e0006e421131122131121531100006200000a0006e60006e800019c0006ea00133300054c0005e61163111563110163330000000100ed01031d0001140001000001160001e8,
  0x831d00849d0084cd0004d600070420231122231121231121631120e49121a49121e91100011c0001000004fa0003d40001e80001160003d801600700041200e0070004000c40e10042e300070800070a0002a414131100d2e30552610004b60000000000fa00010e00019c00d2e31552611613110007060000000000240004ca0004c401a2e30000001513111452611492610013330013630005e600008210632120632101e3631043210043630000000080ed00849d0004d600891d00831d01031d00011400039001091d01049d01026d00069c00011000091d0005c00007021413111013112013111814911c1911005393005693005593005b1300006600054e0000ac0000e40007000004fa15626115231116231118e491012b1301659311e91100000000849d00831d0080ed01031d00011400039001091d01049d01026d0100ed00011000091d0005c00001300006fe00061821131122131121531120d4912194910000e400139300159300169300006600054e0000ac0007000004fa15626115231116231118e491012b1301659311e91100000000091d0000b600006601031d00011400039001091d01049d01639301669311631112291111231118e49101239300000000069c0000fa00011400011000091d0006380006f600010000000e0001e80001160160f300000001031d00011400039001091d01026d0100ed00069c00011000091d0005c000002000004c00005000000a00003600050e0005600006e00000fa0006f40006380001000001e80001160160f30006f62660e124a0e124e0e12460e10005f40004fa0001da0020f3256261,
  0x1612611a14c100569300000001031d0001140003900000b601669300000000026d00000e01031d00011400039001026d0100ed0001000001e80001160160f320626120a26122226120e0e10120f300000000026d00000a0104cd01026d0100ed00073020626120a26122226120e0e10006960120f300072800000000000a00056000072000000022149100071a00000019949118d4910095930000001513111113111d1911005b130000000000f80000fa0006f60006e20000000000f80000fa00071200019c00010e00d0f30006f60040f30006e20c40e100000001031d00011400039000000e0160f30000000104cd01032d01026d0100ed2660e124a0e124e0e12460e12620e100019e00056a0022e309a4c12562610562610163632092610006000000000000f80000fa01031d0001140003900100ed0001000001e80001160160f300071e0006f60006e20000002660e124a0e124e0e12460e12620e10020f300000001049d1824910000f800039001091d01031d00063400071a0c049118049100015200000020d4912194910015930000001513111113111d191100db130000000000f821d911211911221911001993001b1300063420d49111531100067800d5930000000000f800569300559315531111d911009b130000000cd0e10006b600000000041c0100ed2460e124e0e124a0e12660e100034000000a01031d0001140004660020f30040f32620e10005c200051e0000000080ed0000fa0006180006f600000000069c00011000091d0005c00001300100ed01026d01031d01032d01049d01091d0003900001140006fc0080ed00826d,
  0x41c0100ed01031d0001140001000001160001e800039001049d1804910001c60044d30044e318e4910001740001f00005200000000000020000720002020000000000020000b00000060000740080ed00831d00849d00891d0004d60007560007580000000007540007280840e10000001413111814910001620056930000000007260007280440e10000001023110001140000ed00031d00049d0840e100067800074a0003400001540080ed00849d0005ea00000001031d00074e00831d2423110003b800000000063a1814910c149101049d18249101031d10231100011400039010131100074c00017620231120249100067800000014131100063a1814910c149101049d18249101031d1423111023110001140006300007360002dc00569320131120149100067800000000831d24231100041c00000020626120a26121626122226101227300044200074600056e0005c80000000007400007420007441994c118d4c11a14c10016c30000000056930054b316126114526104d0e10012e30000000c50e10cd0e10c90e10e10e10012e30000000552610006f800000001031d26631125631125231101049d24e4910001f80001c600000001031d00011400039001049d0163930165930004fa18e49100000001049d0c149126649124e49125a4910c50e11013111413110c40e10440e10100ed01031d0001140001000001160001e800039001032d01026d2624910006a80006d20024b30053331063212463210004380161e300000000026d01031d14231101049d1824910007360001141023110006300000f801091d00072a00066c,
  0x1ba00831d00074a00073e00041c00000001031d00011401092d01091d01049d01032d01026d22249120e49121a4910004fa012c930125930126931de91121e92121232121626100015c00033a000000005593005393005b130000ac00006600073c0000e40007720000002119110007181c0911004b1300000001031d00011400039021131122131121531100072e000634001b130c049118049100015800000000039001031d12131116131100539300006600054e00000010131114131101091d01032d01031d00559300539300073c116311112311106321000772005b131c19112669110002880023332629111223111009111c0911140311004b1300000001091d11e91101031d112311116311012b1301ab131229111223111009111c0911140311004b1300000001091d01031d00016000063800072a00066c1c09111a1491004b1300071400000014031110031101091d01031d00016000439300076c0007161c0911004b130049930007180002ee11531115531100d39300000001091d01031d00016000063800072a1c0911004b130049930007140001be18d49100999300000000071c00063c0000000001000001ea0003920001d80001e80001160002a400052000003e0004c60004ca0004c401a2e318e4910000000007340007320007280080ed0000000100ed01031d0001140001000001160001e800039000000e00072401e0f30007622060e12220e120e0e120a0e10120f30000000440e10c40e10040f300000000041c0100ed01031d0001140001000001160001e80440e10c40e100073a1804910044d30044e300a4d30004e6,
  0x1c191118149110131114131100077c2013112014910001621003111403110c04910006780000e40007720043930002dc00d3930000ac00006600073c00000000075000063a01091d01031d00016000079e00062000066c0007760e149100079c0c049100000021131122131100076a0000000cd4912429110001600006380006201009111c091100063c00499316131100999300061a0000000850e108d0e10890e10a10e10994c10014e30000002563112523112663110001b000239300000001049d24e49125a49126649101031d1163111123110026930001f80002101223110006780000000952610552610006f800d2732152610003da00000000055024a2612562612462610003da00a2730000000c90e10c50e10007880100ed01031d00011400010000011600050e0001e80004fa01627300041c00078000039001049d0440e10c40e100076020131114031100427300078e00059a1804910044d30044e300a4d30004e60000000004fa0100ed01031d0001140001000001160001e801032d01026d0026930006d211631125632100060a00000000041c00071e00046600076200000000041c00050e00072000075800076200046600000000075c0080ed00831d00849d0004d600010a00075a0000ed00031d00049d0840e10007620006780000080000a60002dc0007580000000001ba0004420cd4910d94910e14c10014d300000000026d20626120a26121626122226120e0e121a4c100067c0006800124b30022e30126c30124d30126932262612264c100074800000000026d00000a00071e00056020626100069600000001031d00010a,
  0x18249101031d1423111023110001140003900000620000b20000dc0003b801e39301e69301e99324291100076e0000000104cd01026d0100ed00002000008e0000b20000ce00003600009a0007840000000007b00007ac01049d18249101031d14231100073600011410231100063000075001091d0001600007ae00076e00077800000001031d1423111023110001140003900000660163930000000007ac01049d18249101031d14231100073600011410231100063000075001091d00016000063800072a10091100066c00076c00077614031100000001091d1c291101031d1023110001140003900000e00169930000000004d600078800078001031d0001140003900100ed0007640007581413111013111814911c19110007a20007a620e0e10004f80004fa0007a82013112014911003111403110c049100439300d3930002a00000660000000007880004f80100ed20e0e12220e100078001032d005593005693005b13005393005c930000ac0000b60000660000c000077e0c04910040e304432121632121232101239300000000078800076400075810131114131100078001031d00011400039001049d01026d0100ed0440e10c40e10007a42013112014911403111804910042e30044d30044e30007680000000c40e10440e10007880007640007581814910100ed01031d0001140001000001160001e80004d600078000039001049d01026d005593005693005b13005c930000ac0000b60000e40007720000c000077e1804910044d30044e30001ea0007680001d80042e300052014031118e49119a491222311212311012593000000,
  0x1100001300005c000091d0007c010231100063a00074a00075020291100063800063021131100072e00000000011000091d0005c000013000078001031d00011400039001092d01091d0104cd01049d01032d0100ed0001000001e80007be0007040000500000620000780000e800000a00003600041c0007bc26631125231125631100073e0001da262311002333002b1318e49124e0e124e4c100012a1063211c692125e9110007ba00039a016d131019110006c41c1911005d130000000100ed0001160001e80005c000013000011000039001091d01049d01031d01026d21291121e91100011c20e49121a4912163110003d40004fa0003d801600700041200e0070004000440e100070c14426120626120a26100600700a00700000000011000091d00002000005000006200007800008e0000b200000a00003600009a00004200050e00041c0007b80007ba0006d80440e100070c1442611443210006c800000000039001091d01031d0100ed0006fe0007200006cc0440e114426100070c00000000041c00050e00011000091d00004200009a00003600000a0000b200008e0000880000780000620000500000200100ed01031d0001140001000001160001e80005c000013000039001091d01049d01032d01026d00071e2660e124a0e124e0e12460e10440e10004fa0020f300070c0162e32624911223112629111e2911144261144321016363000156016b230005500002580006c82623210005aa0006ce00058400059a00042e00072a00061a0004ac001b2300000014031110031100439300063a0001ba00075001091d1c291101049d,
  0x1049d01026d00001400002000005000006200007800008e0000a80000b200000a00003600005800009a00004200050e00041c00078c00078a1413111013110007c60007c826649124e4910007960004fa0163530163330162e30163930007ca2013112210e12090e12050e120d0e11003111403110012e300435300d35309526100055024a26125626124626104426100a2730042730000000100ed01031d0001140001000001e800039000050e00011601049d00041c24e4910004fa0162e326649100078001032d01026d00539300535300533300074200050209526125232125632124632100055024a2610001f800a2e30442611442610c04910042e300000000001400002000005000006200007800008e0000a80000b200003600005800009a0000420007c20100ed00000a00078c00076400078a0007c610131114131100041c00050e00078001091d01032d01031d0004d61814910007a20007742669112529112013112014911003111403110c04910006780043930040e30005ea00d39304432100073c12232111631110632100233300000010131114131100041c00050e0100ed01031d0001140001000001160001e80007c200078000039001049d0440e10c40e10007c426649125a49124e4910007960004fa0163930162e30007900002a000539320131110031114031100439300000000041c0100ed01031d0001140001000001160001e80007800003900004d61814910007742013112014911003111403111804910043630042e30043530044d30044e30002800001ea0001680001b60001d800000000078001031d00011401091d,
  0x523210053330163330000000007c201031d00011400039001049d0100ed0001000001e80001160007d00007640007ce00831d00000a00002a00050e00041c00078c00078a00073e1814910007d40007d82014912210e12090e12050e120d0e10c04911804910001c600019a18e4910014e30164e300000000831d00041c00073e0004d601031d25631125231126631100002a00009a0000580100ed0001140001000001160001e80007800003900104cd0007d610031114031100435300a35318a4c124a4c10164d30164e30054d300079a00000000831d00002a0003900104cd01049d01031d2623110001da00012a18e49124e4c10054d30164e300079a0000000007c20100ed0007d00007ce00831d00000a00078c00041c00073e0004d600076400078a18149101031d25631125231126631100050e00009a00005800003600008e0000620000500000200000140001140001000001160001e80007800003900104cd01049d0440e10c40e100079800075e18e49124e4c12014910164d30164b30054d30054b30007d22623111003111403110042e30043330002b000a3330000000100ed01031d0001140001000001160001e800039001032d01026d0006d200235300233314a2611063212463210162e30161e300043800000000078001031d00011400039001049d01026d0100ed0000ed00049d00026a0002d60003400440e10c40e11804910080ed00826d00849d0084cd0044e30007680000000007c20007cc0080ed00826d00849d0084cd00891d0007aa0000000007c20007640100ed01031d0001140001000001160001e8000780000390,
  0x39001091d01049d0007800007c20007da10231100016018249100074a0007de0080ed00849d00891d0004d60007e40000ed00031d00049d00020200026a0007520440e10c40e11804910006780007180000fa0044e300015400072c00010e00019c00013600d4d30000000007de00849d0080ed0004d600891d0084cd00832d01031d0007da00074a01049d18249101091d0007c20001601023110007800001140003900100ed0007500000fa00010e00019c0007e220231120249120291110031114031100052a0c04911804910006781c09110044d30044c3000154004b130005240005260007180860e108a0e108e0e100053000072c0044e300d59300016404432100066c12132100000000075001049d18249101091d01031d0001601023110001140006300007b20c04910007e000072e000778000718211911100311140311004b131c09110000000007b20c049101031d14231101049d18249100073600011410231100063000075001091d00016000063800072a10091100066c00077000077614031100000001031d0007da00074a01091d1c291101049d1824910007c20001601423111023110007800001140003900003400000dc00050e00041c00063a0007500169930006300007362429110007a01003111403110007dc0004d60007b20c049100077000072e00077a00000001031d00011400034010231100050e00063000041c00004200005000002000001414231101091d01032d0100ed2660e124a0e124e0e12460e10006040042730443210440e10442610007222620e100062000066c00056a0021e3121321161321061321,
  0xc149100831d00011400039001091d0001c600239300024200021a01659310191100559300000000076600073400026d01026d0100ed00010a0007f20080ed00826d00832d00849d0084cd00891d0c14910006c20007a220626120a26121626122226120e0e100067c0005020004ae0004ac0004b00005440012e300012820d0e100000000076610131114131100010a00026d01031d0001140003900104cd01049d01026d0100ed0000620000a80000360007820007ec0007f020626120a26121626122226120e0e10004f800059201227300067c2262612264912664911a649100e5930006782013112123110007ee01239300000000026d0000360000b20000620000200100ed01031d0001140001000001160001e800039001049d01026d00056000055024e4910007960004fa0163930162e30162730007ee2210e12090e12050e120d0e12152610012e300000000539300074000074200000000026d0000360000b200006210131114131100010a01026d0100ed0c14911814910007e820626120a26121626122226120e0e10004f800059200067c2262610007ea2210e12090e12050e120d0e12152610012e300000001031d00011400039001049d00569300539301269301239319a49121a4912123110001760006780000001814910c14910006be00026d0000360000d20000a800007800006200005000002000010a0100ed01031d0001140001000001160001e800039001091d01026d0005600007a200055000077426691125e9112529112152612210e12090e12050e120d0e10001a80029330012e31462610162e300000001031d000114,
  0x1032d01026d0100ed2660e124a0e124e0e12460e12620e100019e0022e309a4c125626105626101627300072400080420926120526122126121526100127300000014231100011410231100026d0000500163330000360162731c29110001560006300003b800001400063a0001ba0000fa0006200006b400066c0050050a12611612610052730000000007e60840e10842610007f40008000001ba0007fe00000000026d00831d0000360000a801031d00011400039001049d01026d00073e00056020626120a2610004f80005922263112264911a649100067800e5930000000100ed01026d0104cd0007e60840e10842610007f400831d0007820007660006be00026d00004200003600006200005001031d00011400010000011600039001032d0c14910007fc20626120a26121626122226120e0e10004f800059201227300067c0004fa22626122631126631110031114031100e39300e3330043930043330c04910443212014912123212263210007400123630004a600000000831d0006be00026d0000360000500000200100ed01031d0001140001000001160001e800039001026d0005602663112523112563110005500007fa2210e12090e12050e120d0e10001a82152610012e30023330162e314626100000001031d00831d0005602563112523112663111814910c149100002a00009a0000a80000780000620100ed0001140001000001160001e800039001091d0104cd01049d0007d61003111403110007f80023930007f60001b400000018e49124e4c10001c20164e300079a0054d300000001031d256311252311266311181491,
  0x5c20e14910007360016930007400007920002520000000100ed24e0e10004fa01031d00011400006200039024a0e10001000001e80001162460e100600700a00700e0070003cc0163932660e100000a0020f300009a0000a801091d0001100001300005c02629111e29110002420001ae00015600073600072a000816000818161311155311000636001b1311d9110000000053930056931213110006340000000e149100063c0000000008100008120000000007880001100005c000069c00091d0000060000740000ba00000200070e00849d00891d0c14911814912019111c1911005c9300000001031d0007e60842610840e100026d00080200080e00831d2423110003b800000000026d00063a0001ba0007500000fa01049d18249101031d10231100011400039001091d01026d0100ed00080a0080ed00826d00891d0004d600010e00080c20231120249120291120626120a2612162612222610006ba20e0e11003111403110c04911804911c091100067c000160004b130006980005440004ac000718009b1300066c00063400015800000000063a0080ed0004d600891d0001ba0007040007e200000000026d00063a0001ba00075001031d10231101091d0104cd01049d01026d0100ed0008082023112024912029112062610006ba1003111403110c04911804911c09110006960006980049930046930004d60007b600000001091d00026d0003b824291100003600006200063a0001ba00075000039001031d0100ed0008060004d60007e20006cc0006fe00000000026d0003b800003600002001031d14231100011401091d0104cd,
  0x2420005c20e149100059a01659300082800063c14526108526121131111131100d35310031114031100435300000001031d00011401091d0001100005c02629111e291122191121d911211311215311000156001b1300000000041c0100ed2660e100000a24e0e124a0e12460e10020f300078000081400081a00082c0005be00071004c0e100000000078000041c00081a0100ed01031d0001140001000001e800039000002000011624e0e10004fa0162e32660e100000a24a0e12460e10020f300046600003601026d00081400082a0c04911804910001e00044d305426104826104c0e10001680003920002e30002520002a400000000078000041c0100ed24e0e10004fa01031d00011400006200039024a0e10001000001e80001162460e100600700a00700e0070003cc01639300081a00081e0008260000580163530000500163330000360162732660e100000a0020f300009a0000a801026d0008140002420005c20165930007360164d30008221003111403110043530008280007400008240093531a14910892610054d300000000041c0007920002520000001513111113110053930000000006340013330056931452610000000004fa00041c01032d01031d01026d0008200005801513111553111613110003da00133300025214526100000000539300081811131100000000041c0007800008140d949100081c0c04911804910044d30001ea00016800029e0000000d94910cd4910100ed01031d0001140001000001e800003600011600041c24e0e10004fa0162732660e100000a24a0e12460e10020f300009a01026d000242,
  0x7800100ed01031d0001140001000001e800039001049d00083c00072e00073c01659300139318e4911153111553112153110004fa10031114031101635300435300d3530000000c04911804910044d300000001091d01032d01031d1163111123111063210002880023331229111223111009111c0911140311004b1300000000016800039200000001031d00011400039001049d00072e01659318e4910002420000000007800100ed01031d0001140001000001e801026d21131115131111131110031114031100435300d35301e35314a26115626115231101a35300000001091d01032d01031d01026d0001100001300005c021949120d49122149121131121531100072e00139300169300073c00070011631111231110632111e91112291114a261002363012b13126911001b1321d91100000000041c00078000009a00005800003600000a0000a800008e0100ed01031d0001140001000001160001e800039001026d0008140004662660e124a0e124e0e12460e10004fa0020f300600700a00700e0070003cc01635300082e0008300008340008360c04911804910001e00044d304c0e100016800039200082800025408526108d4c10090e300000000041c0100ed2460e124e0e124a0e12660e101031d00011400010000011600039001026d0002420005c221949120d4912214910164b30008280014b308526104526100d0e300000000041c0d94910008320c04911804910044d30001ea00016800029e00000001031d0003900100ed0001140001000001e800011600600700a00700e0070003cc00041c00078001049d01026d000814,
  0x8420024d30024b300269300259320a4c12463212063212163112529110003680004041003111403110004f20480e10543210004e30002e30004de0001ee1553110000002660e124a0e10024d300000000016800017400084008d4c10894c100025a00000001091d01049d01031d0100ed0001100001300005c021291121e91122291120e49121a491216311012b130023930123930125930126932660e12669110004d600072a000820155311161311001b1300063611d91100000000041c0007800000a800007800006200005001091d00084a0c149118149114131110131100084c2013112014910005c01003111403110006780c04910007a20002dc00439326691100d39300084200073c00000010131114131101091d01032d01031d00077400559300539300011000073c12291111631111231110632111e911002333012b13126911005b131c19110000000100ed01031d0001140001000001160001e800072400041c00078000002a00004200009a0000580000a80000780000620000500003900104cd01049d01032d01026d0008140000fa0008380004d600010e00019c0006f600083a00084000084420d4910008460003cc1063210008420060072662612664c100084818e4910164d30164e300024c00039a00044200d4e30005420003680004040004e300000022149120d49121949100009a0000360000200100ed0001160001e801031d0001140003900104cd0004fa00e0070162e301627300a00718a4c10164d300073600024c0016931492612092610004420004ba00079400d2730003680002e300057a00000022149120d491,
  0x86200084420e4910004fa21a49122249120d4910100ed01031d0001140001000001160001e800039001032d00081400083c00072e0125932123112123211003111403110043530004f201e35304c0e10480e105432100021c0002e301e2e30001ee0004ba0092e315531100000001091d01049d0001100001300005c021291122291121949120d49122149120e49121a49121131101259300159300000000078000041c0008520000fa01031d00011400010001091d0104cd01049d01032d01026d0100ed00081400085000084422249120e49121a4910006d20004fa0008540004d60006f600019c00010e0008562664c126691126632100085820626100085a0124d318a4c120a4c100036800040400085c10031114031100085e1063210000000043530100ed0001160001e801031d0001140003900004f201e3530480e100021c0004e30001b60054e30002460000000004fa01026d00041c0006d20100ed01031d0001140001000001160001e80003902123112163110125930126930123930008260008201553111613111452611492610006340012730054e301e2730001b60003da0004e300000000039a0054d300000001049d20e4910004fa01026d00041c2224910006d221a4910008520100ed01031d0001140001000001160001e80003900104cd0120f30124b320a26120a4c10054b300036800039a19949118d4911a14d10014b31452610001ee00527301e2730003da00057a0002e30000000100ed00041c01049d22249120e49121a4910008540004fa01031d0001140001000001160001e800039001091d0104cd01032d000814,
  0x4e30008740008762669111c1911005b1300077201e5930006780003bc212311216311100911012b1321e91100000001031d00011400039001091d00084201e5930006780003bc212311216311100911002b1321e9110000000008441804910c049101091d01049d01031d01026d0100ed22226122291122231100086e0005d01009111c091114031100067814a261156261152311004b1300435300a35300028600000000539300571300569301031d0004fa00086e0008701163111123110123930000000004fa01031d0001140003900002a00007ea21631110031114031100439300000001031d00011400039001091d01049d22291122231110091114031100471300439300469301e39301e69311631111231119a49101a71300000000041c01026d0100ed0004662660e124a0e124e0e12460e10090e30001e00020f308526104c0e10480e100025200000001031d00011401091d01049d22249120e49121a4910126930004fa0125932163111163111d29112129112529111003111403111c09111c1911004b13005b1300015c0000001814910c149101091d01049d00011000013021291122291120149120e49121a49101259300559300000000041c00078001091d01049d01032d01031d01026d0100ed0000fa00085200086000086200084421949120d49122149122249120e49121a4910006d20008540004d600019c00010e00085626691126632100086411631111231100077201269301259300169300072e215311000718211911100311140311004b131c09110000000007800000fa00010e00019c0004d601049d00041c000852,
  0x81424a0e124e0e12460e100054800a3530001da0043531003110000000000fa01031d25631125231126631100011400039001091d01049d0100ed0001100001300005c02623110001da002b1318e49124e0e111e91125e9110165930006f621191100072e00000000041c00078000000a0000b20000a800006201031d0001140003900100ed00087c00071e0004d600087e2060e12220e120e0e120a0e10004f80004fa0120f30007281814911413111013110002a00008680008800c049100087020131110031114031100439300000000086818149120149100559300569300086a0000000100ed00000a00041c00087c00071e0004d60007800000a800007800006200005001091d0007301814910006d814131110131100084c0007a22013112014912669111003111403110006780c04910008420043930002dc00d39300073c00000000078000009a00005800003600000a0000b20000a800008e00007800006a00006200005000002001031d00011400039001091d01049d00084e0008660c14911814911413111013110008680008782013112014911003111403110006780c04911804910047130043930046930002dc00d71300d69300087a18e49100015400077200084212691100016200000000d39301031d00011400039001049d0004fa00086e01e6930002a019a4911123110125930000000007800008681814910c149100041c01031d00011400039001091d01049d00081400559300569300571300539300086a0c04911804910008440044c300016800084008d4c10894c100086c00087218e4910004d20005420044e304c0e1,
  0x1ea00017400028400085204c0e10480e11019110004e30001760006780003bc222311100911002b1321e91100000022249120e49100239300000001049d01031d0001300005c020e4910001da00000001031d00041c00088226631100078000002a00004200009a00005800000a0000a800008e0000780000620000500100ed0001140001000001160001e800039001049d00072400088a0c149118149100088c0008420008901019110008922014912019110c04911804910001c610091100459318e49100d59301e59300000000088c0008901019111814910c149101031d00011400039001049d00088e00559318e49101659300000001031d25631125231126631101091d25e911002b1326231110031114031100021a00000000088c01031d0001da1003111403110007f60000001814910c149101031d25631125231126631100011400039001091d01049d0001300005c02014912623110001da002b1318e49111e91125e91101659310191100559300000001031d2663110007800100ed0001140001000001160001e80003900104cd01049d0008140000fa0007200008520008840008420008440008860004d60006f600019c21949120d49122149100083e00088818e49124e4c10164d30164e300039a00024c0002220004420005420003680004040004e300000001031d2563112523112663110007800100ed0001140001000001160001e800039001091d01026d0004fa0001da00239300024201635310031114031100021a0164b30043531119110014b300a35300d35324a26114526100000001031d2563112523112663110100ed,
  0x89a00073e0000b200079600089e01049d24e49125a49126649100009a0100ed0008a40008440001ea00016800029800a4d300949324a0e108d0e10cd0e118d4c100d4d300000000041c00000a0007200007800000fa00089a00073e0000b200079600089e0100ed01031d0001140001000001e801049d24e4910004fa0000580163530000620003900163930000360001160162730000200162e300072425a49126649100002a00009a0000ce0000a800005001091d0104cd01032d01026d0008142624910002420006d200012a0026930008540024d30025930164e30166c325632100019c00010e0006f600071224a4c125291100083c0008a01003111403110043530004f200021c04c0e10480e10008a20004040004e300d4e300024600000000044220d4c12194c12214c10014d30000000006fa21531122131100d27300d2e300139300135318d4c120d4c10004ae00d6c30003680004040003da00057a0006c300000001049d24e4910004fa25a49126649100009a0000b20000a80000780000500100ed01031d00011400010000011601091d0001100001300005c02624910026930008540025930006fa1d291125291100015600089c1013111c19110006c4005b130000000005c000011000039001091d01031d0100ed0006fe21191121d911221911215311001b1300000000041c00078000004200005800007800006200005001031d00011400039001091d0104cd01049d0100ed0008140008822663112523112563110008940008960008420008860008900004d60008980c04910001c600084400075e18e49124e4c120e0e10004d2,
  0x16930000000008b40000f60001a00007300006d800000000009a0000580000360000ce0000b20000a800008e0000780000620000500100ed01031d0001140001000001e800039001091d0104cd01049d01026d00078000041c00089a00073e26649125a49124e4910007960004fa0008aa0008ac0008b01413111013110008b22229112223112224911009111403110c04911804910008440043530046c30001680002980001f400a4d301e35300d35301e6c324a26108d4c10894c10952610096c30000000004fa01031d00011401091d0026930025932163111d29112129112529111003111403111c09111c1911004b1301eb1300db1300000001049d00041c24e49125a49126649100073e0007800100ed0000fa0008ae0008440001ea00016800029800a4d300949324a0e108d0e10cd0e118d4c100d4d300000000041c01049d01026d0100ed2224910006d20008540024d300019c00010e00071220a0e100085600000001091d01049d01031d0001100001300005c021291100089821631100000001049d00041c00089a24e4910004fa0000b200079625a49126649100073e00078000002a00009a0000580000a80000620100ed01031d0001140001000001160001e80003900104cd01026d01639301635300089e0008a61413111013110008a80025930002102624910006780c04911804910008442013110001680001f400a4d30053930053530164e324a0e124a2610cd0e10c90e10001e400079a0005de0044e304c0e100000010131114131101031d00011401091d1d29112529110001561c1911000162005b1300000000078000041c,
  0x19a4911a24c10001940984c10004e30000000d94910cd4910001ba00169300045a0046931403110006fa12131100533300000000072008c0e10880e10001ba0000fa01031d0001140001000104cd01049d0100ed0008140008c618e49124e0e124e4c10004d600019c00010e0006f60008c400000000072008c0e10880e10001ba0000fa0100ed01031d0001140001000001160001e80003900104cd01049d01026d0008140004fa0162e30008c22660e12662612664c10004d600019c00010e0006f620d4910008c419a49118a4c11a24910124d300024c2092610004ba0942610002e30000000001ba0100ed0001160001e801031d0001140003900164d30164e300039a0008a200d4e30984c10004e30000000004fa00072008c0e10880e10001ba0000fa0100ed01031d0001140001000001160001e800039001026d0008140008420002420163930164d30164b30166930008be0006d20008c00004d600010e0006f620d49100024c2092610004ba0942610002e300000024a0e12460e10020f30000000100ed01031d0001140001000001e80003900002420164d30001160004fa01627308c0e10880e10001ba0104cd01049d0008140008ba20d49100083e0005542113111513111113111003111403110008bc00d3930043930002560004e30004042624c100044200000008c0e10880e10104cd0100ed0004d600039e24a0e12460e12624c125a4c10984c10001940004e30000000001ba0000fa01026d0100ed0006f624a0e12460e10002520005be0007400942610002e30001c40008b80004ba0054b30002260000000cd4910d94910e1491,
  0x8d400019c00010e0008dc19a49118a4c10008cc2462611c69210001560169930008de0008e01003111403110006780043930002100008da25291100077a0013532219111c0911004b130049930002ee00000021131121531122131100135300000008c0e10880e12092610004ba0942610002e30000001804910c04910001ba0100ed0001160001e801031d0001140003900104cd0008140164d30164e30166930165930008d61003111403110006780043930046930008da0008d818d49100d4e30004e300012c2624c120d4c100000011531115531100d3930000000001ba00969300939319949111131100d5930000000001ba21131121531122131100063400135300d4e30004e300012c2624c100044200000008c0e10880e101026d0100ed24a0e12460e10002520005be0942610002e30001c40004ba00d0e30090050852610050070000000004fa1804910c049108c0e10880e10001ba0000fa0100ed01031d00011400010000011600039001032d01026d0008140004d60cd4910d949124a0e12460e10002520005be0008cc0942610166930165930002e30001c400013c2563210008d010031114031100067800469300959300045a1513111113112113210002ec0005f209526100d36300000021131122131100063c0000000100ed01031d0001140001000001e80001160004fa01627300072008c0e10880e10001ba0000fa00039001026d0008140006f624a0e12460e10008c00002520005be0007400942610002e30001c400013c0008cc0166930008ca0050f30004ba00900508526100500700000008c0e10880e10104cd01049d,
  0x19c00010e0006f60008de0008ee0003cc10632100e00700600700a00718a4c10164d30164e30008a20984c10004e300d4e30001dc1452610004b000d2e30942610002e30000000100ed0001160001e801031d0001140003900008140163930163330163530163630008e01003111403110043930008da0008ec00d2e30002a00002e311131100057a0013532212610000000006000008e015131114526100021e0013530093332212610005f20000000001ba0008da0008d800939319159115131100d6930000000100ed01031d0001140001000001e80003900000200001160004fa0162e300005000006200007800008e0000a80000b200000a00003600009a00002a0008b40005600007240008b60008c81804910c049100072008c0e10880e10001ba0000fa0000580104cd01049d01026d0008140008420163930163330163530008ce0008e20006d200012a0008c00004d600019c00010e0008de0008e01003111403110006780043930046930008e40008a20984c10004e30008e619a49118a4c10024d30000000001ba0008da0100ed0001160001e801031d0001140003900164e301669301659300d4e30008d818d49100000024a4c125a4c10024d30000000000500000b200000a0000360008b40005600100ed01031d0001140001000001160001e80007240008b600002000006200007800008e0000a800009a00002a0008c80c04911804910003900004fa0162e30008420163330008ce00004201636300005801635301639300072008c0e10880e10001ba0000fa0804d10000dc01092d01091d0104cd01049d01026d0008140008d2,
  0xab132623110003b400000001031d2563112523112663110001ba0100ed0001140001000001160001e80003900104cd0008140004fa0001c60007980023930162e30162730002420002560164d30164b30166930004e30008ba00040420d49100024c2624c10004420000000008b400056000000a00072008c0e10880e10001ba0000fa0008b60100ed01031d0001140001000001160001e800072400002a00009a0000200003900104cd01049d01026d0008140008f018e49124e0e124e4c10164d30164e30004d600019c00010e0006f60008a20984c10004e300d4e31894c10001dc0008f22662611452612052610942610002e300d2e30004ca0004c400057600000000002000005000006200007800008e0000a80000b200000a00003600009a00002a0008b40005600100ed01031d0001140001000001160001e80007240008b60008c80c04910001ba0000fa0008f024e0e10006f600039001049d18e4910164d300010e0164e30004d600019c00072008c0e10008140880e10104cd24e4c10008a20984c10004e300d4e318d4911894c11994910014d322131110031114031100439300067801026d00084201659300072c1513111113110002a014626114a26115626115231100057800233300000000002000005000006200007800008e0000a80000b200000a00003600009a00002a0008b40005600100ed01031d0001140001000001160001e80007240008b60008c80c049100072008c0e10880e10001ba0000fa0802710000420000580003900104cd01032d01026d0008140004fa0162e30008e82660e12662612664c12663210004d6,
  0x20a4c10024d30000002123112163110023930000000100ed01031d0001140001000001160001e80003900104cd01049d01026d22249121a4910002420008c00008e40026930024d300019c00010e21626120a0e120a4c109426108826108c0e10984c10002e30004e30005740001b600d4e300024600000000000a0104cd01049d0100ed0004d600071e24a0e124e0e12460e10008c00880e108c0e10005722224c10005980984c10001940004e30000000008140000f60040050040070001a00080050006ba0882610000000001ba00009a0000a800007800006200005001091d01031d0005600008b60008f80c14910008fc0008421269111263110007a20000001814910c14910001ba01031d00011400039001049d0008fa0008900008921019112014912019110c04911804910001c610091118e4910045930001760000001814910c14910001ba14131110131100084c2013112014911003111403110006780c04910043930002dc00d39300073c0000000008b60100ed01031d0001140001000001160001e80007240005600001ba0008b400002a00009a00003600000a0000dc0000b20000a800008e00007800006200005000002000001400039001091d0104cd01049d0008140000fa0007200880e108c0e10008f42663112523112563110008900008420161e30008f618e49124e0e124e4c10164d30164e30165930004d600019c00010e0006f60008a20008c40984c10c04911804910004e300d4e319949118d4911894c10014d32219111009111c091100459300499300072c1119111d191100d1e300d9930001e30169931de911002b13,
  0x104cd01049d00091018e49124e0e124e4c120e0e120e4c100019c00010e0880e108c0e10984c10004e30001b600d4e31894c10001dc0009120006d21452610002e30005740001ee00d2e30004ca15231100233300000020626120a2610005920000000001ba0000fa0100ed0000200000620000780000b20000dc00000a00003600009a0008b40008fe00005000090000084200081400090200091024e0e100010e20e0e108c0e10880e10104cd20e4c10984c10004e300019c00039001049d18e49101031d0001140001000001160001e80001b600d4e320e4910000a801026d2222612223110942610006780002e301e59300072c1513110001ee14626114a2610005780000000001ba0000fa00090001031d0001140001000003900104cd01049d0100ed0008140004fa0009040c049118049100090a0880e108c0e100090c0008c000090600090800019c00010e1003111403110006780984c10043930046930004e301e39300090e19a49118a4c10024d30000000100ed0001160001e801031d00011400039001e6930001b60008ea00d4e318d49100000008c0e10880e11804910c04910004fa0001ba0000fa0009000804d10100ed01031d0001140001000001160001e800039001092d01091d0104cd01049d01026d0008142222612229112223110001a60001b80942611009111c09111403110006780008d40002e3004993004b1300439300019c00010e0001ee01e39315131115531100939318d49100d4e30001b619a49118a4c10008cc0002101c692125291101e99301eb130002ee0000002060e12220e120a0e10020f300000021a4c1,
  0x8de0001ee2092e100000008c0e10880e101049d21a4910004fa0100ed01031d0001140001000001160001e80003900104cd01026d00091e0124d320a26120a4c10942610984c10002e30004e30001ee0001b614526100d4e300024600000008c0e10880e10001ba00085a0008a200039a0984c10004e30001b600d4e30000000004fa0009000100ed0001160001e801031d00011400039001092d01091d0104cd01049d01026d0008142220e12222612229112223112224c12224910880e108c0e10942611009111c09111403110006780984c10c04911804910002e3004993004b130043930046930004e30001ee01e39315131115531100090e00939319a49118a4c118d49100d4e301a4e31c692101e99301eb130002ee0000000001ba0000fa0008b40008fe0009000000580000360000dc0000a80000780000620000500100ed01031d0001140001000001160001e80003900104cd01049d01026d0008140008420009020009140942610009160882612523112563110008980001c618e49124e0e124e4c120e0e120e4c100019c00010e08c0e10984c10002e30004e30001b600d4e31894c10001dc0009180006d200235314526114a2610001ee0000000c04910001ba01031d00011400039001092d01091d2229112223111009111c0911140311000678004993004b1301e59300ab1300072c1de91125e92101e9930001c00000000008b401026d0000360008fe0009140942610008140009020000500000780009000008420001ba0000fa00009a00000a0000dc0000b20000620000200100ed01031d0001140001000001160001e8000390,
  0x1ba0000fa00019c00010e01031d0001140001000000620000780000b20000dc00002a26631101091d26691100091c00000a00092400092e18a4c101049d19a4910124d30009220c049108c0e10880e10004fa01092d2669210009000000d60000580000a80001160001e80003900009260054d30984c10004e300d4e30006801c69212062610942610002e30001ee15131115531114926114526100047014d3910009301003111403110006780043930009342129111c0911004993004b1301e99301eb130002ee0000000043930004fa0001ba01031d00011401091d01259300d59310d99111d9210009321c0911004993004b1301eb130002ee00000021e9111219110129530019530000002123112163110008e001235300000008c0e10880e10004fa0100ed01031d0001140001000001160001e80003900104cd01026d00092c20a26120a4c10942610984c10002e30004e30001ee0001b614526100d4e300024600000008c0e10880e10004fa0001ba0100ed01031d0001140001000001160001e80003900104cd01026d00092819949118d49100092a0984c10004e30001b60002461452610001ee0002e300057a0004b02062612162610122e30000001894c121a4c11a14c10124d30014d30000000100ed01031d0001140001000001160001e80003900104cd0009260984c10004e30001b600d4e300000021a4c10124d30008a20054d30000002060e120a0e10007280120f300000001049d21a4910004fa0001ba0100ed01031d0001140001000001160001e80003900104cd00092018a4c10124d300085a00039a00024a00024c149261,
  0x1009111c0911140311000772004b130002440000000100ed0001160001e800039001026d14a26120a2610009380942610002e300000001092d26692110592101026d2662611452610000360100ed01031d0001140001000001160001e80003900009400942610002e30001ee1462610005e200057600536300000020626121626100056e0122730052730000001c59211059210009000100ed01031d0001140001000001160001e800039001091d01026d0008142222612229112223110942611009111c09111403110002e3004993004b130001ee00057400d99300024415231101e99301ab131de9110000000001ba0000fa0100ed00091a2660e100010e00019c0004d60104cd2664c101026d2662610008fe0008b401031d0001140001000001160001e800039001032d0008140004fa00093a0003cc1063210004f800e0070060070880e108c0e100a00718a4c120a26120a4c10942610984c10002e30004e30001ee0001b614526100d4e30002460000000004fa0001ba0000fa0100ed00091a2660e100010e00019c0004d601091d2669110104cd2664c101026d26626101031d2663110008fe0008b408027100002a00009a00000a0000dc0000b20000780000620000200001140001000001160001e800039001049d00081400091c0009240880e108c0e100092e19a49118a4c10124d300093619949118d4911894c10014d30009380002e300057a0004ac2062612162610122e30000000001ee01e2e31553111452610092e30000000104cd00081400002000009a0008b40802710008fe01026d00091a2662612664c10100ed2660e10004d6,
  0x1049d2229112223112224910001b21009111403110c04911413111013110043930002a00000000008fe0001ba0008b400002a00003600000a0000200100ed01031d0001140001000001e80008140000fa00094600095200094800095400095a2220e12260e10009240000000100ed01031d0001140001000001e80009520009480000fa01026d08c0e100057020626120a2612162612222612262610120f300067c0122730009580004b00004ac0005440009560012730006f62092610000000452610050050000000004b00004ac00054400d0e30012730892610000000100ed01031d0001140001000001e80009520001ba0004d60cd4910009500000000104cd01049d0100ed20e0e120e4c100034a0880e108c0e10984c10004e300000001031d00011400010001026d0100ed0009482260e10880e108c0e100057020626120a26121626122226122626100067c00094e00094c0452610050050000000892610852610001a400000022226120626120a26121626101227300094a0090e314926120926100527300000022226120a26114526100094000000001031d00011400010001026d0100ed00091400090a00057008c0e10000000001ba0000fa0008b40008fe0009000000dc0000780000200100ed01031d0001140001000001160001e800039001092d01091d0104cd01049d01032d01026d00081400091a2663112660e12662612664c12669212663210004d600019c00010e00093c18e49120e0e120e49120e4c10880e108c0e10c04910984c10004e30001b600d4e300024618d4911894c114526100094400094222291122231100093e,
  0xe0070003cc00e1e300e39300e3330001e30009722263110003ea1003110043930043330c049105432105092121a4912014912123212263212269210124b30127230123630054b30002300005aa0000001814910c14910001ba1413111013110007ea2013112014911003111403110c049100439300000001026d0100ed2220e122226108c0e100057000000000095c1814910c14910008b40008fe0009000001ba00009a00000a0000b20000a800007800006a00006200005001031d00011400039001091d01049d00096418e49120e4910009660009682663112669111413111c191100096a00096c0001761163111123110007720005ec005b130000001413111804910c049101091d01031d000678004593212311216311201311100911005b1321e911012b1300000001031d00011400039001091d2229112223111009111c0911140311000678004b1300017600db130007720000001804910c049101031d00011400039001091d000842000176000678004593222311212311216311100911002b1321e9110000001013111019110008900000000c14910009000001ba0100ed00096200090a0009600000000004fa1814910c14910001ba01031d00011400039001091d2663112669111413111013110008800c04911804910008722013110001621003111403110007720043930002a000000008c0e10880e10004fa0009000100ed01031d0001140001000001e80003900104cd00081400084200095e0009060009081003111403110984c10004e30002560007980043931413111013110002a00000000004fa01031d00011400039001091d,
  0x1032d01026d0008140000fa0007200880e108c0e100097a00097e00012a0008c00008e40006d200269300019c00010e0006f60008de2563210008a20008ee0984c10002560004e300000008c0e10880e100073e00010a0000fa0100ed01031d0001140001000001e801049d24e4910004fa01635325a49126649108027101032d01026d0008142624910008d40c049100019c00010e0006f600097c0008de0008ee0008e025232100067800021000000024a26124626100025200000000072008c0e10880e100073e00010a0000fa01049d24e49125a4912664910804d10100ed01031d0001140001000001e80003900104cd00081400071224a0e12460e10008c00008cc00a4e32624910164d30004e318049100012c2624c10e14c10004420cd4c10d94c10014d30000000008b400002a00004200009a00003600000a0000b200008e0000860000620000500000200000140100ed01031d0001140001000001160001e80003900104cd01049d0008140001ba0008fe00090000095c0c149118149100096e0009520004fa0009480009700009742060e120a0e10004f82260e100e36300e39300e3330009762263111003111403110043930c049121a4912014910124d30006800054d300079a2264c10884c108c4c10000e30000000004f800090001032d01031d0009720007f42163112163210006140005f200000000081401031d0001140001000009700100ed0001e80003900001160009520004fa00e2e31814910c14910009000001ba01092d01049d01032d01026d0880e108c0e10005700002e320626120a26121626122626100600700a007,
  0xa0000dc0000b20000a80000780000620000500000200100ed01031d0001140001000001160001e800039001091d01049d01032d01026d00081400073e26649125a49124e49100079600010a0004fa00098200090000091400090a09426108826108c0e10002e301e2e30009840009880009661413110009600008b20c90e10c50e10cd0e122232122291122231100097c00094e0092e31009110552610002ec00025c0005f200000000081401026d01049d2664910009140882610100ed24e49100090a08c0e10942610002e30009000004fa00073e00010a00079625a49101031d0001140001000001160001e80003900104cd0000fa0001c400071200019c0009040001ee00d4931513111553110009860008e40006d20024d318d4c11894c10009440000000c04910004fa01031d00011400039001091d2229112223111009111c0911140311000678004993004b130002101d291125291101e99301eb130001be009b130000000104cd01049d0100ed24a0e12460e10008c000a4e32224c12224910001b800041600000001049d00097824e4910004fa00073e00010a0000b200079625a4912664910000a800007801031d00011401091d0008b60009800009661413110008a80002100025932624910c04911804910006780045932013111009112629111e29111c1911000156005b130000000100ed01031d0001140001000001e800039000002001049d00097824e4910004fa0001160162e30008b600072400073e00010a0000b200079625a4912664910008b408027100002a00004200009a00005800003600000a0000620000500104cd,
  0x1163110006800009961c69210000000004e300054200000000010a00015600015a1dd91111d91121d9111009111c091100495300d9530000d80169530000000004fa00099200831d00010a0080ed0100ed01031d0001140001000001160001e800072400849d0004d600891d0007040007a20000fa0006f600010e00019c00072800826d00039001032d01026d00081411531115531121531121526110031114031100435300d35300005c0163531163111123111063210005e400433304c0e10480e10542610002e300d2e30007080000000100ed01031d0001140001000001160001e800039001049d01032d00081400002000005000006200008e0000b200000a00003600005800004200002a0008b40804d100097800098a0005600009520009700009000004fa0009482264911a64910c049118049100e4e300e4b300e6930003de0044b300469314031121231122631101239300010a00098e1413111013112013110053930009902060e120a0e10004f82260e10007f401233300067c00e36309426108826100533300036300050205032122632100000001031d0001140001000009700100ed0001e80009520104cd01026d0880e108c0e10004e300057000012c20626120a2612262612264c100067c0123530cd4c100535300094e0000000100ed01031d0001140001000001e80009520009480009700000fa00098c00095a2260e10009240000000100ed01031d0001140001000001e80009520009480104cd0007120009502260e10cd4c10880e108c0e12264c10004e30984c10000000009780008b40804d100002a00004200009a000036,
  0xc049120d49100024c0000000008140009920080ed00831d00010a00849d0004d600891d0007040007a20000fa00019c00010e0100ed01031d0001140001000001160001e80007240006f600085200099a0007280880e108c0e10003900004fa00099c0009ac00826d0008de0084cd01092d0104cd01049d01032d00099e0c04910009aa0984c10004e30009ae0000c60164e319a49118a4c101a4e31063211c69210009a00009a80000000080ed00010e00019c00849d0004d60084cd00d4e30001dc00000000849d0080ed0004d600826d14526120526100d2e30942610002e300000001031d0001140003900104cd1a24c10008a20000c20164d300000000070400831d0008e01003111403110043930009a601031d0001140001560009a20009a400000000831d00010a00849d0080ed0004d601031d0001140003901153111553110008da0002a000006600000000831d00010a0008e010031100891d14031100077a00849d0080ed0004d60013532219111c0911004b13004993009b130001be00000001031d0001140003900000e001699300000000005c01635300000001031d00011400039001049d20d4911a24910005540000c20164d30000000000240162e30000000004fa00099200831d00010a0080ed0100ed01031d0001140001000001160001e800072400849d0004d600891d0007040007a20000fa0006f600019c00072800892d0084cd00832d00039001092d0104cd01049d00081400084420d4912194912214910009940016930000b600073619a49118a4c11a249100012a0008a200039a000368000404000998012693000222,
  0x10e0006f60009b218e4910009b60880e108c0e10009b80164e30009ba00012a0008a20984c10004e300d4e319949118d4911894c10002460014d31452612052612053211053210009ac2213110000242052e10004ca0004c40004c600099c1003111523110005320005e40005f20000000100ed01031d0001140001000001160001e80007240009920080ed00849d0004d600831d00010a00891d0007040007a200072808c0e10880e10000fa0006f600010e00019c0084cd00832d00826d00039001026d0008140009aa0984c10004e300d4e30002461452612052612053211053210009ac0000242052e10001a60004ca0004c40004c61523111623110005320005e41003110005f200000000002e24e4e100000001049d0009b218e49100099200831d00010a0080ed0100ed01031d0001140001000001160001e800072400849d0004d600891d0007040007a20000fa0006f600019c0007280008520084cd0003900008140008440009b400012a0008a200039a0003680004040009980005200002220000000007240000fa0006f600019c0007280004d600039000099e0009aa1894c12094d100036800040400099800052000022200000000099200831d00010a0080ed0100ed01031d0001140001000001160001e800072400849d0004d600891d0007040007a20000fa0006f600010e00019c0007280008520084cd00826d00039001092d0104cd01049d01032d0008140004fa00099a0880e108c0e100099c0008de0009ac0009b000012a0008a20984c10004e30009ae0000c60164e319a49118a4c101a4e31063211c69210009a00009a8,
  0x831d00010a00892d00891d00832d11531111d91100015a00000000010a15131111131100d3530000000080ed00010e00019c00849d0004d60084cd00d4e300024600000000005c01e35300000000099200831d00010a00891d00849d01091d01031d11631111231111e9110009c000072e00077a211b110000e401ab130000002123112163112153112113110009be00139300000020a4c10008a20124d30000c20000000001100001300008622119110000ac00072e0000000004fa0009920080ed00831d00010a0000fa00010e00019c00849d0004d60084cd00826d0100ed01031d0001140001000001160001e80003900104cd01049d01026d0008140050f300000e01e0f30009c400084422249121a49100085a0009240000c20124d318a4c120a26120a4c100036800040400099800036c00052000d4e30002461452610052e30052730000240004c400003a01e2730002e300057a0000000009920080ed00831d00010a0000fa00010e00849d0004d600019c0050f300000e0084cd0100ed01031d0001140001000001160001e800039001091d0104cd01049d0008140001100001300005c00000f621291122291121a49100085a2163110040050009240000c20004140124d318a4c120a4c10009be0008260009c00009c20054e30005200005420004160044e30000001a14910006340000000000ac01259300000000006601239300000000099200831d00010a00849d0080ed0004d600891d0084cd00832d00826d0100ed01031d0001140001000001160001e800039001049d01026d0008140007040007240007a20000fa00072800019c,
  0x2229112223110001b80880e108c0e10942611009111c09111403110002e3004b130049930043930009e40004ba00d2e31513111553111452610092e30009d214d3910000c600052019a49118a4c101a4e31063211c692100015c0002ee0000e001e9930000000100ed0001160001e800039001026d0000240001a60000000004fa0080ed00831d00010a0000fa00010e00019c00849d0004d60084cd00826d0100ed01031d0001140001000001160001e80003900104cd01049d01026d22249121a4910009dc20d4912194912214910009ca0884c108c4c10984c10000e30004e30009de0014b30009d20000920005200124b318a4c12062610942610002e30009e000024c0008de00002401e2e30000000000c20124d30000000009ac0000242052e101e2e300000001049d21a4912224910080ed00831d00010a0000fa00010e00019c00849d0004d60084cd00826d0100ed01031d0001140001000001160001e80003900104cd01026d0050f300085a00000e0000c20009240124d30880e108c0e118a4c120a26120a4c10942610984c10002e30004e30005200009d21452610052e30000240004c400000001049d0009d820e4910001300008440000000009920080ed00831d00010a0000fa00019c00891d00849d00832d00826d0100ed01031d0001140001000001e801092d01091d01049d0004fa0009c60009c800084422249121a49120d4912194912214910009cc1003111403110043530009ce0009d000021c0014b30000920124b31c69210009d400072e0009c02129111c0911004b1300015c0009d600d353155311149261009353000000,
  0x4fa0009e20c04910009e60009ec0009ee0884c108c4c10984c10004e30009de0009d20000c600052019a49118a4c101a4e31063211c69212062610942610002e30009f600d2e300002401e2e300000000099200891d00831d00826d01031d00011400039001091d1513111553111492610009f01003111403110043930009f41c09110009f200006601e39300000021291121e91121d9112219110019530000d801295300000000439300891d00849d01031d000114000390004b1300499300015c0002ee0000e001e9930000000009300008e000005c00000021a4c10009ca0000000004fa0080ed00831d00010a0000fa00010e00019c00849d0004d600891d0084cd00832d00826d0100ed01031d0001140001000001160001e800039001092d0104cd01049d01032d0050f300000e0009240880e108c0e10009e80050070009ea0984c10004e30009d200052019a49118a4c10120f30009e01063212063212069210054d318d4911894c100900700d00700010c0051e300001801e1e30001e300036e1103211503210043330043930005e00009a60093330002f400000021a4c120a4c10009e00054d300044219949118d4911a14c10014d30000000100ed01031d0001140001000001160001e800039001026d1452610052e300527300002400003a01e2e300094a0002e300057a0000000008140009920009da0009e21804910c04910004fa0009000080ed00831d00010a0000fa00010e00019c00849d0004d600891d00826d0100ed01031d0001140001000001160001e800039001092d01091d0104cd01049d01032d01026d2220e1222261,
  0x20e49100013018e49100099200891d0009fc1c191100831d10131114131100849d18149100010a0080ed0004d601031d000114000390005b130055930000e40000ac00077200096a01e59300096c00000000099200831d0009fc10131114131100849d1814910009bc00010a0080ed0004d60009fe2013112014910005c01003111403110006780c04911804910043930046930047130002dc00d39300d69300d7130000ac0000660000b600006e00087a00000000099200831d0009fc10131114131100849d1814910009bc00010a0080ed0004d60053930056930057130055930000660000b600006e0000ac0008800008680c04911804910008720000000009bc00099200831d00010a00849d00832d00826d0080ed0100ed01031d0001140001000001160001e80003900104cd01049d01026d0008140000fa00085200019c00010e0009da0802710009000009f818e49120e0e120e4c10880e108c0e10984c10004e30005200009d21452611053210009fa0009de20526120532114626114a2611562611523110942610005e400053200036305032111032115032100433300000000099200832d10532100826d14526100831d00010a00849d0080ed0004d601091d01032d01031d01026d0008140009e800536300533314626114a2611562611523110000820005580000800006aa01a33301a3632223212229112223110005f21009110000000009da0009000802710009920080ed00831d00010a0000fa00010e00019c00849d0004d60084cd0100ed01031d0001140001000001160001e800039001092d0104cd01049d01032d01026d000814,
  0x14626114a2611562611523110014d30005320005e42213110005f210031100000000831d00010a00849d0080ed0004d60084cd00051400039a0002220003680004040009980000000009920084cd00831d00010a00849d0080ed0004d600891d0007040007a20000fa00019c0003920100ed01031d0001140001000001160001e80007240006f600010e000728000a0400826d0003900104cd01049d0008140004fa00099a00099c0880e108c0e10009de0008de000a06180491000a08000a0a00012a0008a200012c0004e30009d20000c600052000034c19a49101a4e3000000000a0800099200849d0100ed01031d0001140001000001160001e80007240080ed0004d600831d00010a00891d0007040007a20000fa0006f600081400039000019c00010e0004fa0007280084cd00039200099a08c0e10880e10009de00826d00099c0008de000a06180491000a040104cd01049d0009aa0009ba00012c0000c60004e30164e300034c19a49101a4e300000000099200849d0100ed01031d0001140001000001160001e80007240080ed0004d600831d00010a00891d0007040007a20000fa0006f600081400039000019c00010e0004fa0007280084cd00039200099a08c0e10880e10009de00826d00099c0008de000a060c049101092d01032d1063211c69210009a00009a800000020d4912214910010f300000000099200831d00010a00849d0080ed0004d600891d01031d00011400039001049d0009bc0009fc181491101311000a0018e49120e491000130000a022013110001620006780000e40001760007720000000009bc01049d000a00,
  0xa121c191100831d10131114131100849d181491000a1000010a0080ed0004d601031d00011400039001049d005b130055930000e40000ac000868000772000a1618e49120e49100096a00015400096c00000000099200831d000a1210131100010a00849d000a101814910080ed0004d60055930000ac00086814131100571300006e0056930000b6005393000066000a140c04911804910008720000000004fa00099200831d000a1210131100891d1c191114131100010a005b130000e400849d000a101814910080ed0004d60055930000ac0008680007720056930000b6005393000066000a0401031d00011401091d01049d22249121a4910007ea0009c02163111d291121291110031114031100eb131c0911004b13000000000a10000a0400099200831d00010a0084cd00849d00832d00826d0080ed0100ed01031d0001140001000001160001e800039001026d0008140000fa00019c00010e0003920009da0009f808027100090020e0e10009520880e108c0e100002e20e4e10009d21452611053210009fa0009de20526120532114626114a2611562611523110942610005320005e4000363050321110321150321004333000000000a0400099200831d00010a00849d0080ed0004d600891d0084cd00832d00826d0100ed01031d0001140001000001160001e800039001049d01026d0008140007040007240007a20007280000fa00019c00010e0006f6000392000a0c18e4910064d30064e300009e00002e0008a2000a0e0880e108c0e10984c10004e30009d200d4e31452611053210009de20526120532119949118d4911894c1,
  0x831d00891d0009a60000660007180009f2000000000a1a00063a0001ba00075001031d000a202023110005c010031114031101049d2024910c049100067801091d2029111c0911000160142311182491180491004693000a24000a28004b1300011410231100039000015424231124291100071800072c000a22000166000144000158009b13000000004b1300439300063a0001ba01091d1c291101031d142311102311000114000390000a260003b800e39300831d00891d0009a600006600072a0009f200000001031d00011410231100039001049d1824910001540001ba01091d24231124291100062000072c000a2200071400000001031d0001140003900000b601e6930000000cd4910d9491009593000000000a1a00063a0001ba00075001091d1c291101031d142311102311000114000630000156000a1e0000620003b8242311242911000a1c0006f200079e0007e21003111403110cd4910d949100077a00959300072e000678000000000a1a00831d00080c00000001031d000a1a00063a0001ba00075001091d0006380001100001141423111023111c29110001560007ac00063024231124291100062000080c0007e20008160007a00cd4910d949100067800959300000001031d00011400039001049d0009920080ed00831d00849d00891d0004d600010a000a04000a10000a12181491141311101311000a182013112014910005c01003111403110006780c04911804910001620002dc0043930046930047130000e40000ac00d39300d69300d7130007720000660000b600006e00e59300087a18e49100000000099200891d,
  0xed00026d00031d00032d1003110005c00002020000f800085200026a0880e100081408c0e100049d1804910004cd00012c0004e30942610002e3000a2e0c049100091d1c0911004c930000be0049930000de14031100439300006400007a0005cc0000fa01031d00011400010000469300067800039001092d01091d0104cd01049d0100ed0004fa0001c4000a32016393000a300008da00082619a49118a4c100939318d491000a3600015c000a3426691125e91100ac930000001d29111c692100021001a4e32660e100d4e300019c00000000939318d4910000f8009b130002ee1dd911016993005c931de91101ac930000000000f8000a2c00031d1003110005c000091d1c091100049d0c049100499314031100439300020201091d01031d11631111231111e91100028800077201a39301a9932669110008da0008260002ee0000000004fa01031d0001140000b40003900166930000640000aa0000f80000fa0100ed0001160104cd0163930008e60008ea00019c0005d408d4c12660e12460e125a4c100019400000000002200007a0000f80000fa0100ed01031d0001140001000001160001e80005c00003900104cd01049d01032d01026d0004d62660e124a0e124e0e12460e100028800a2e30004fa0001c40001942562612563210004c625a4c10005a20002a41452611053210002e40053630005f200004801636300000001031d00011400039001091d01049d000a1a1023111423111c291100063a0001ba000750000a202023112024912029110005c01003111403110c04911c0911000160004393004b13000a2a0003b800e393,
  0x1de91125e92100052000019c00010e01699300d4e30001c000072c000000000814000a2c0000ed0000f800085200026a0880e108c0e100026d0942610002e300049d1804910004cd00012c0004e30000fa0100ed01031d0001140001000001160001e800031d1003110005c000091d1c09110c049100499314031100439300020200067800032d00039001049d01026d000a3e0080ed00826d00832d00892d0004d600019c00010e000a4218e4910005200009d200d4e314526100024400d2e300007e00077200003e0004c60004ca0004c4000a4000015415231100072c000a3c0000000000f80000fa0080ed00010e00019c0004d600891d00826d0100ed0001160001e801031d00011400039001092d0104cd01049d01032d0004fa000a400052e30004ba1513111553111452610009d20092e300003000052014d39119a49118a4c101a4e31063211c692100015c0002ee0000e201699300000000003e0162e3000000000a2c00049d1804910004cd0000f800085200012c0000ed00026a08c0e10880e100026d0942610006c30008140002e30004e30000fa0100ed01031d0001140001000001160001e800031d0005c000020200067810031100032d00039001092d0104cd01049d01032d01026d00007a0000aa000a2e000a3818e49124e0e124e4c100052000019c00010e00d4e319949118d4911894c1000246000574000a3a14626114a261152311000a3c00072c0165930002880007722669212663210002440000000005c01513111113110005320053330005f200005601a3330000000000d00166c30001ee0096c3155311000000000a2c,
  0xf80000fa000814000a2c01031d000114000100000a4a000a4c0080ed00010e00019c00892d0084cd00832d00831d00826d0100ed0001160001e800031d1003110005c000091d1c091100049d0c04910049931403110043930002021804910004cd00026d0000ed00039001091d01049d01026d0004d600039200026a00012c0880e108c0e10942610004e30002e3000a4218e4910005200009d21452611053211c592100024400d2e300599300007e00077200003e0004c6000a400000e20169931523111de91101ab130000000100ed0001160001e80004cd00026d0000ed00039001049d0003400005cc0880e108c0e10942610064e30002e318e4910000220004fa0062e30000000000f80000fa000a2c00031d0005c000049d0c049100091d1c0911180491004c931003110049931403110043930002020004cd0000ed01031d00011400039001091d01049d0100ed000814000a4600849d00073e26649125a49124e4910003400005cc00007a0000640000de0000be00028800ac930004fa0880e108c0e10984c11de91125e911016b130163930004e301699300072a000a480007120008da0001be009b1300000024a0e12460e100a4e30000000000f80000fa0100ed01031d0001140001000001160001e8000a2c00031d1003110005c000091d1c091100049d0c04910049930002020006781804910004cd00032d00026d0000ed00039001092d01091d01049d00081400085200026a00012c0880e108c0e10942610004e30002e3000a4400831d2663112523112563110001c600007a0000de000a2e00028800ab1318e49124e0e1000154,
  0x1ba0100ed01031d0001140001000001160001e80005c00003900104cd01049d01032d01026d0004d60cd4912660e124a0e124e0e12460e10002880004fa000a480001c400013c0005d60005a225626125632100094e1452611053210002e40005f200004400025c00000001031d000114000100000a2c00031d0005c000049d0c049100091d1c0911180491004c9314031100469300020201091d01049d000814000a50000a5800849d00007a0000b40000be000a4c00096600079600073e26649125a49124e49100010a14131100ac930004fa1de91125e91100015c1c1911005b1300000001031d000114000100000a2c000814000a56000a4c000a54000000000a500c14910001ba000a2c00031d1403110005c010031100049d0c04910043930002020006780080ed00831d00891d0005ea1413111013111c19110000ae00d393005b1300006800073c00007e000772000000000a501814910c14910001ba000a2c00031d0005c000020200049d00067801031d00011400039001091d01049d00007a000966000a5218e4910001760002880007721269112663111c1911141311005b13000000000814000a2c0000ed0003400880e108c0e100026d0942610002e30001a000031d1403110005c010031100049d0c04910043930000640006780000aa00020200007a000a501814910c14910001ba0100ed01031d0001140001000001160001e80003900104cd01026d0004fa0005d20001c60005d62662612664c114131100084c0002a40001ee26633104133100000001031d000114000100000a2c000814000a4a000a4c000a4e00849d000000,
  0x1e9930000000001ba0000fa0080ed00010e00019c0004d600832d00831d00826d0005200001540009d200d4e300072c1452611053210008260002a0000068000000000814000a2c0000ed0001ba00085200026a0880e108c0e100026d0942610002e300049d1804910004cd00012c0004e30000fa0100ed01031d0001140001000001160001e80c049100031d0005c014031100469310031100091d1c091100499300020200067800032d00039001091d0104cd01049d01026d0005cc00007a0000de000a5c000a6018e49124e0e124e4c100052000019c00010e00d4e319949118d491000246000574000a64000154009593000a6626631125231100089000ab131d19111119111de91100599301e993000000000114000a6214626114a261152311000a3c000000000a2c00031d0005c000020201092d01032d0002880007721269211263210002440000000000b401e6930001ee009693155311000000000814000a2c0000ed00026d00031d00032d1003110005c00002020001ba0000fa00085200026a0880e108c0e100049d1804910004cd00012c0004e30005cc000a5c00091d1c09110c04910049930000de1403110046930000b400439300006400007a0942610002e301031d00011400010000067800039001092d01091d0104cd01049d0100ed0004fa0001c6000a320001c401e3930008260008da00939318d491000a5e00090e00d4e319a49118a4c101a4e3000a3624692101e99300015c009b130002ee11d9211dd9210059130000000104cd0100ed00019c08d4c12660e1000a4825a4c100000000007a0880e108c0e10942610002e3,
  0x1ba000a5a000a2c00031d0005c000020200049d00067801031d00011400039001091d01049d00007a000966000a7c18e4910001760007720002882663112669111413111c1911005b13000000000a2c0000ed0003400001a000049d0c049100031d0005c01403111804910046930000b410031100471300006c0043930000640006780000aa00020200007a0c14910001ba0005d20009620000000001ba0100ed01031d0001140001000001160001e8000a2c00031d0005c000020200049d0006781804911003110004cd00032d00026d0000ed00039001049d01026d0008140000fa00085200026a00012c0880e108c0e10942610004e30002e3000a680080ed00826d00831d00832d00892d0004d600019c00010e000a7818e4910005200009d200d4e314526100024400d2e300007e00003e00077201e2e30004ca0004c60004c4000154152311000a3c00072c00000000892d00832d0001ba0000fa0100ed01031d0001140001000001160001e8000a2c00031d1003110005c000091d1c091100049d0c049100499314031100439300020200067800039001092d01091d0104cd01049d01032d0004fa000a760003cc10632100e00700600700a00718a4c10005200009d2000a640002440000e60000000001ba0000fa0080ed00010e00019c0004d600891d00831d000a6a19a49118a4c1000a6e000a741513111113110008260002a00000680000000001ba000a701d29111c6921000a7200d4e300072c0000ae01a59300000000003001a4e300000000015c000a6c009b130001be0000001153111553110008da0002a00000680000000000e2,
  0xa820880e108c0e10984c100079600073e26649125a49124e4910004e300010a00a593000a480004fa1d291125291100015c00072a000a880009661413111c1911005b1300000000010a0000fa000712000a6e000a70000000000a5a01031d000114000100000a2c00031d1003110005c014031100049d1804910047130c049100469300439300020200067800039001049d0008140001ba000a80000a820080ed00831d00891d0004d6000a840005ea1413111013111c19111814910000ae00d39300d693005713005b130000680000b800007000087a00007e00077218e49100e593000000000814000a2c01031d000114000100000a5a000a80000a820080ed0004d600892d0084cd00832d00831d00826d0001ba0100ed0001160001e800031d0005c000020200049d0006781804911003110004cd00032d00026d0000ed00039001049d01026d0000fa00019c00010e00039200026a00012c0880e108c0e10942610004e30002e3000a7818e4910005200009d200d4e314526100024400d2e300007e00077200003e01e2e30004ca0004c60004c4000154152311000a3c00072c0000000004cd00026d0000ed0003400005cc0880e108c0e10942610005700002e30000220000000001ba000a5a000a2c00031d1003110005c014031100049d1804910047130c049100469300439300020200067801031d00011400039001049d000a7a0c1491181491000a7e0080ed00831d00891d0005ea1413111013111c19110000ae00d39300d693005713005b130000680000b800007000087a00007e00077218e491000154000000000a7a1814910c1491,
  0xc049114031118049100469310031100091d1c091100499300067800032d00039001091d0104cd01049d01026d0000fa000a9218e49100034a000520000a5c24e0e124e4c100019c00010e00d4e319949118d491000246000574000a6400015400072c000a9426631125231100089000ab131d19111119111de91100d993000a6c0000000005c0000114000a6215131111131114626114a2611523110005320005f20000520004780000000001ba0000fa000814000a2c0000ed0003400880e108c0e100026d0942610002e30000220004cd0984c10004e300031d1003110005c000091d1c091100049d0c04910049930000de14031100439300006400020200007a0005cc0100ed01031d0001140001000001160001e818049100469300067800032d00039001092d01091d0004fa00e2e3000a5c0001c6000a9011631111231111e91100077200028801a39301a9932669112669210008da0001c00002ee0000000001ba0000fa0100ed01031d0001140001000001e80003900000220001160004fa00e2e30001c40005d60000640000aa01092d01091d0104cd01049d01e393000a6e000a8c19a49118a4c1000a8e00019c00d2e3151311000a7426691125291100a5930000002660e1000a480000000004fa0001ba0000fa0000b401031d00011400039001e69300090e0008ea000a5e00000001031d000114000100000a2c00049d0c049100031d0005c014031118049100469310031100091d1c09110049930043930002020006780004cd0000ed00039001091d01049d0100ed000814000a5a000a8600849d0003400005cc00007a0000aa0000b4,
  0x1160001e8000a2c00031d1003110005c000091d1c091100049d0c04910049930002020006781804910004cd00026d0000ed00039001091d01049d01026d0008140000fa00019c00010e00039200026a00012c0880e108c0e10942610004e30002e3000a9e18e4910005200009d20009ac1053210002441c592100003e0004c6000a9c00007e00077200d993152311000a6c01ab131de91100000008c0e10880e10080ed0001ba0000fa00010e00019c0004d600891d00831d00826d0100ed01031d0001140001000001160001e800039001092d01091d0104cd01049d01032d0004fa000a9c0008de0009ac00d2e30009ae15131115531100003000052019a49118a4c101a4e3000a7410632100000000003e01e2e30000000001ba000a8a0100ed01031d0001140001000001e8000a2c00031d0005c000020200049d0006780004cd0000ed00039001091d01049d0008140003400005cc00007a0880e108c0e10984c10004e3000a960c1491181491000a9818e49100034a000966000176000772000288266311266911000162000000000814000a2c0000ed0003400880e108c0e100026d0942610002e30000220001a000031d1403110005c010031100049d0c049100439300006400020200007a000a8a0100ed01031d0001140001000001160001e800039001091d0004fa00e2e30001c60009660005d21413112669110002a0000162000772000000000814000a2c0000ed0003400880e108c0e100026d0942610002e30004cd0984c10004e300031d0005c000020200007a0005cc0001ba0100ed01031d0001140001000001160001e800049d,
  0x10a000718000a8800000001031d000114000aa6102311000390000a2c00031d00049d00067801049d1824910001540003a8242311242491000aa80c14910002dc000000000aa601031d000a2c00049d0003a824231100010a00031d0005c000020201091d0001602429110007180c049114031118049100469300011400039014231101049d1824910000b401e69310231110031100439300006401e39324249100091d1c09110049931c2911000a6c00067800015400076e000a22000000000a2c0004cd0000ed01031d00011401049d0100ed0008140001000001e8000aa200849d0003400005cc0880e108c0e10984c10004e3000aa424e49100034a000000000aa200849d000814000a2c0000ed0003400880e108c0e100026d0942610002e30000220100ed01031d0001140001000001e80004cd0984c10004e300021400049d0c049100031d0005c01403111804910046930000b40006780000aa0005cc000a8a00011610031100091d1c091100499300439300020200039001091d01049d0004fa00e2e300073e26649125a49100079600a593000a481d291125291100015c000162000718000a88000000000a8a000a2c00031d1003110005c014031100049d1804910047130c049100469300439300020200067801031d00011400039001049d0001ba000a9a0080ed00831d00891d0004d6000aa01814911413111013110002dc00016200d69300d71300d3930000ae00007e0007720000b800007000006800073c00015400087a18e491000000000a9a0080ed0004d600892d0084cd00832d0001ba000a8a0100ed01031d000114000100,
  0x766000000000ac000000a0100ed000ac2000ac40001a000073020e0e100090a2260e1000000000abe000ac000400500041c0004660040f300071e000414000000000abe0104cd01026d0100ed00078c0842610840e1000782000000000abc000218000000000abc0000f2000000000aac000aae0080ed00831d00849d00891d0004d600010a000ab8000ab0000aba00031d00049d00091d0002021003111403110c04911c09110000760007180043930049930000600008da0000da0001be009b13000000000aac000aae0080ed00831d00010a000ab80000fa00019c00849d0004d60084cd000096000ab2000524000000000aac000aae00831d00010a00891d1413111013111c1911000ab4000110000ab600020200007600db13000000000aac000ab4000110000aae00831d00010a00849d0080ed0004d600891d0000b0000074000756000000000aae00831d10131100849d18149100010a0080ed0004d600891d00091d2019110000a4005593000000000aac000ab0000aae0080ed00831d00010a0000fa00010e00019c00849d0004d60084cd00826d00081400002800000600001c0000960007280006f60008a2000a0e0880e108c0e10984c10008de0009ac0004e30009ae000000000aae00831d00010a0001100005c000091d00000600007400070e0000000000020003400000a200067400000001031d01049d01091d000390000114000a2c00031d00049d00091d0005c01003111403110c04910006781c0911000202004393004993000aa61023111423111824911c2911000160000154000aaa0080ed00831d00849d00891d0005ea,
  0xada0003b800003600002001031d1423110000f80000fa00011401026d0100ed0042730042e30001c400a2e32562610005f6000612000000000ac0000abe000ada0003b80100ed2460e124e0e124a0e12660e100010400063a00009a00003600008800002001049d18249101031d1423110000f80000fa00011400039001091d01032d01026d0c40e100050e0006040004560164d3004273144261144321000adc000958000ade00072400099c0162730008040009562212612092610cd4910d94910014d300000001092d01032d01026d05626105232105e921062321002b230000002622612562610022e3000000000ac0000ad600849d000ad80000ed0003400001a0000000000ac0000abe000ad600849d01031d0001140001000000f80000fa000ac6000aca000ac800071200046c0001040001a00004140040f3000000000ac00000f80000fa000ace0080ed0084cd00019c000392000ad40000ed00026a0001a0000000000ac0000abe0000f801031d000114000100000ace0080ed0004d60000fa00019c00010e000ad0000ac8004005000ad20001a00004140040f30000000100ed01031d0001140001000001160001e800039000072800000e0160f32220e120e0e10009240000000100ed0001160001e801031d00011400039000d0f300001001e0f3000000000ac0000acc0000ed0003400001a0000000000ac0000abe01031d0001140001000000f80000fa000ac60004d600046c000ac8004005000aca0001a00004140040f3000000000ac600000a0100ed0007302220e120e0e1000924000000000abe0007580007640842610840e1,
  0x10401091d24291101031d24231101049d1824911423111023110000f80001140003900104cd0006300164d30163330008d00003f00002f400072e00051c18c49100029e0044e325a4c1000a8e0000000000f80000fa000958000af200000000061208926114926100d273000000000abe000abc00008800004c00002000001401092d01032d01026d05626105232105e921000ade00013c0022e300a1e300aa630042e306292106226100062a15426114826115cb11000a63000000000ada0003b80100ed2460e124e0e124a0e12660e100002001026d000ae8000aec2162612222610022e3000000000ac0000abc000104000ada0003b80100ed2660e124a0e124e0e12460e1000ae0000414000aea01049d000ae820249100009a18249101031d14231100011400039001026d154261148261000273000610000ae6000ae401e4d325626100051c00013c000000000abe01031d000ada142311000114004273000ae2000610000000000ada00063a0cd4910006260003b80100ed2460e124e0e124a0e12660e101091d24291101031d24231100009a0000360000780000201c291101049d1824911423111023110000f800011400039001032d01026d000630016b130164d301627300072a000816000ae6000adc000804000000000ac0000abc000104000ada0003b80100ed2660e124a0e124e0e12460e1000ae0000414000ae200063a0d949100002a0104cd01026d154261148261000273000ae425626100013c00051c0002e300029e18c49125a4c10044e3000a8e0000000000f80000fa000958000612089261149261005273000000000abe,
  0x22e30002e3000556000b020164d30164b3000b00000b0418c4c10044e30044b30044d300019a000a8e25a4c100028400d4b30050050453210000000000f82624c10008a2000000000ac00003b80100ed24e0e100010400002a0104cd01049d20249100051c18c4910005220044e325a4c1000a8e000000000abc000ac0000abe01031d000ada01091d000638000ae00001040003b80100ed2660e124a0e124e0e12460e1000414000af000004a000afc000aea14826115426101026d000273142311000114000610000af425626100013c0002e30000200022e3000afa24231100063a00002a00009a01049d1824911023110000f80003900104cd0006300007b00164d300082600066c000776000afe18c4e1000a8e0044930044d325a4c100051a0000000044e300041618c4912624c10a14c100085a0000000104cd01026d09a4c109626100035800266300013c0044e30a22610a24c10042e3148261000416000000000ac0000ada00063a0cd4910006260001040003b80100ed2660e124a0e124e0e12460e1000ae0000414000af000002001026d000aee000af8000adc2212612052612092610010f3000000000ac0000abc000104000ada0003b80100ed2660e124a0e124e0e12460e1000ae0000414000af0000aee000aea00002a00004200009a00005000002001031d1423110001140104cd01049d01032d01026d154261148261000273000610000af425626100013c0022e30002e3000556000af620249100051c18c4910005220044e325a4c1000a8e000000000ac01482611542610002e3000ada00063a0d94910004140100ed24e0e1,
  0x1032d000104000b0c0c40e10100ed08a0e100045626632101026d0a62610962610860e100050e0000f80000fa000b0800010e00019c00063a0004d601031d2423110000420000500000201423111023110001140042730042e3000af201a2e300030e00d2e31452711552711513110004b8000b0e016333000662052321104321012363062321000000000abe009333001333004333161321104321000000000abe0007620000f80000fa000b0800010e00019c000ada00063a0004d60003b800004200001401031d0001140003900104cd01032d01026d0100ed0001ec0460e104a0e1056261000b0a14426114432106226100053800067c000000000ac0000abe01032d0000f80000fa000b0800010e00039000019c000ada00063a0004d601031d0001140007620001ec05232101026d0562610100ed04a0e10460e100050e1023111423110009a00c40e10001040003b82423110000420000200042e301a2e300a2e300030e00d2e30662610663211513111553111452610013530004b816136101a363000000000ac0000104000ada0003b800004a0000200000f80000fa01026d0100ed2660e124a0e124e0e12460e1000ae0000414000afc000afa000b06000adc00095800d0e3089261085261009005005007000000000ac0000abc000abe00004a000104000ada0003b80100ed2660e124a0e124e0e12460e1000ae0000414000afc000afa000af0000aea00063a00002a00004200009a00008e00002001049d18249101031d1423110000f80000fa0001140003900104cd01032d01026d154261148261000273000610000af425626100013c,
  0x4693000000000abe004593000000000abc000294000000000abe004993000000000abc00052e000000000abc0003d2000000000abc000b13000000000abc000933000000000abc0003ae000000000abc000208000000000abc000440000000000abc000493000000000abc000593000000000abc000693000000000abe0044d3000000000abc0003c0000000000abc0003d6000000000abc0003ce000000000abc000abe000188000000000abe0001a2000000000abc0004b3000000000abc000393000000000abc0004d3000000000abc000273000000000abc000353000000000abe0003da000000000ac0000414000000000ac00001a0000000000ac0000104000000000abe004333000000000abc000333000000000abc0002ae000000000ac0004007000000000abe0042730000000000f80000fa00010e00019c0004d601049d000ada18249101031d0001140003900104cd18d491000b1601e4d30164d320d4d12024910005160005262224c1000000000abc18d4910000f80000fa00019c0004d600052400024a0054d30008a20003d6000000000abe000b0800000a01031d0001140003900100ed000758000762000b1204e0e108e0e101e0f3000000000ac0000ada00050e0007b001031d0001141023110006300c40e10000f80000fa000b0800010e00063a0004d60001040003b82423110000420000dc00008800005000001400039001092d01091d0104cd01032d01026d0100ed000b0c0860e108a0e10962610004560a6261000b101442611443210a226100067c0005400004ac00082600066c000000000ac0000abe000ada0003b8,
  0x13c0022e300a4e30042e30a22610a24c10044e3148261000416000000000b24000b14000b28000b600000f80000fa000b0800010e00019c000ada00063a0004d601031d0003b824231100002a00009a0000200001140003900104cd01026d0100ed0001ec0460e104a0e1056261000af02662612664c1000b18000b90000b92000b9606226100067c0004b00004ac0005440004ae0012e3000000000b2801049d000ada18249101031d0001140003901542611482610002e3000b9401e4d30164d300051c2024910000000000f8000524000b4000051c18c4c100085a0008a200000001a2e300030e00d2e31553111452610092e300000000009a00002a000ada00063a000b08000b14000b280100ed0000f80000fa00010e00039000019c0004d601031d000114000b24000b600001ec0460e104a0e10003b80104cd000af02664c1000b1801026d266261056261000020000b1a0042e3000af201a2e300030e00d2e3145271155271000186000000000abe0007dc000000000abe000794000000000abe000792000000000abe00078c000000000abe000762000000000abe000758000000000abc000690000000000abe00068a000000000abc000686000000000abe000662000000000abc00063e000000000abc000abe00062a000000000abe00060c000000000abe00033a000000000abc0003b0000000000abe000404000000000abe000368000000000abe0003b4000000000abe004393000000000abe004353000000000ac0000182000000000ac0004005000000000abc0000f3000000000abe0040f3000000000abe0044b3000000000abe,
  0xd0f3000ada01091d24291101031d24231101049d1824911423111023110001140003900001220164b30163a3000ba8000ba6000baa00053000013414526110532100d4e30053a30005280006340003f0221311000000000b28000b24000ada0000f80044e318c4910002d8198491000b3c00051c000b3400073800d4b3221261000634000000000ada01091d24291101031d2423110000f80006202113110002f40003f00000000000f80000fa00010e0004d60009c200072e0054b30000000104cd000b9a2664c101026d0a626109626109a4c10100ed08a0e10860e10000201482e101a2e300d2e3000b9214526118d4910005300044e300041620d4c10a24c10054e3000680000000000ada0003b801032d000b24000b14000b28000b98000b9a26632101092d2669210104cd2664c101026d0a62610962610100ed08a0e10860e10000f80000fa000b0800010e00019c00063a0004d601091d24291101031d2423110000dc0000bc0000a80000780000620000201c291101049d1824911423111023110001140003900042e301a2e300d2e3000b92155311145261000b160005300044e3000b9c000b7c000ba020231120249120291118c4910002d8198491000b4800000014d691000ada00063a18d49115131101091d1c291101031d142311102311000114000630016b13000b9e00072e20d4d10002d8000000151311000ada0000f801091d01031d00066c005593000714161321121921000b54000000155311151311009333001333000b221613211613110005e800000001026d0962610104cd09a4c10100ed08a0e10860e100002a000020,
  0x8a0e10860e1000b28000b2418249101031d1423111023110000f80001140003900104cd01026d0044e318c4910002d8000b3200051c000b3a01e3930a226100015400082600051600072c000000000ada0003b800063a01031d242311000b24000b080004d60000f80000fa00019c00010e000b14000b28000b98000ba2000ba401032d000b9a26632101092d2669210104cd2664c101026d0a62610100ed08a0e10860e101091d24291100000a00008e0000840000780000501c29111423111023110001140006300007ac0007b0016b13000bac052321000bb0000bb2000bb6000bb400053000033c000244205261205321205921000b780000002113112119110007180001c0111311000b7a00d393000000000b28000b240044e300072e0002d800051c000b3c22126120d4c12194c10015930000000100ed08a0e10860e1000b28000b2415131114526100072e0005300044e30002d800051c000b3c22126120d4c12194c100159300000001091d000ada1c291100007801031d000114142311102311016b1301049d1824910000b20003900166930007b0000630000ba20003b801032d000b24000b14000b28000b98000b9a26632101092d26692101026d0a62610962610100ed08a0e10860e100063a000b080004d62429112423110000f800082600066c0007761503110003f0154311000323000bae00569300539300061a18d4911a149100072c000632121921009b13009393000b3a000b72000b540000001612611492611482610004600003630000000100ed08a0e10860e10000f80000fa00010e00019c0004d6000b24000b28000b60,
  0x7b001031d0001141023110006300003b824231100004200000a00008e00002000001401049d18249100039001026d0100ed000bc40160f30164b30860e108a0e1096261000b660a20e10054b30008260022e300067c0006340a62610004ac0000000104cd01032d01031d01026d0100ed0460e104a0e10562610620e100053800067c000000000ada00063a00000a0000f80000fa01031d0001140003900100ed000b24000b080004d600019c00010e000b14000b28000b6000d0f3000bc004e0e108e0e101e0f3000000000b14000b280000f80000fa000b0800010e00019c000ada00063a0004d6000b2401031d0003b82423110000621423111023110001140104cd01049d01032d01026d0100ed000b980860e108a0e1096261000b9a0a62612664c1266321000ba2000bb82023112024911503110003f0154311000bbc000bbe0005301452611053212052610002e4148261052321000363000532000000000ada00063a01049d18249101031d1423111023110001140003900044e318c4910002d8198491000b32000b3c000b3a000b4201e39320d4c1000a240008ea000000000ba201031d000ada000bb8202311154311000b141503110003230003f00003b800063a242311000b24000b080004d60000f80000fa00019c00010e000b28000b98000ba401032d000b9a26632101092d26692101026d0a62610100ed08a0e10860e100002a00009a00006201091d1c2911142311102311000114000bba0005301452611053211c5921000b800002e4005b130629210a226105232100015c000b7800033c00000001049d000ada2024910100ed,
  0x1e4d30164d320249121a4c1000b3c0000000c94c10d94910cd4910094d300078600039e000b3c000000000bc200000a00007801091d000ada1c291101031d1423111023110001140003900100ed00050e016b13000bca000728000bd204e0e108e0e10160f3000000000bc201091d000ada1c291100007801031d00011414231110231100050e016b13000bca0007280000f80000fa00010e00019c00063a0004d6000bc80c40f10007b00003b824231100009a0000f00000200000140104cd01032d01026d0100ed000bcc0860e108a0e109a4c10962610a20e10006800022e300067c0006440a62610004a2000506005007009007000bce2210f120d0f10012e3215261215321144261104321000bd00442610000001553111153110000f80000fa00010e00019c01031d000ada14231110231100011401032d000b220043630002ec0005320523210000000008260052e30054e315531101500518d49100d00700010c0110070000000007280000f80000fa00010e00019c000ada00063a0004d601031d24231101049d18249100011400039001092d0104cd01032d01026d0100ed0164d30007240460e104a0e105626105232105e9210620e10121e30029a300067c2662612664c10004a2000506000524000b1600500700900700d00700010c0051e30008a200024c000b3c00000000050e000ada0000f8000806000b8e14426100000000050e000bc200000a000ada01031d0001140003900100ed0040e3044321044261000806000728000bc604e0e108e0e10160f3000000000bc2000ada0008060007280000f80000fa00010e00063a0004d6,
  0x4a6000000000be4000be6000b26000ada0003b80104cd01026d0100ed2460e1000806000696000000084261088261000b64000b1c008005000000000ada0003b80100ed000bc2000be204e0e108e0e120e0e124e0e1000724000728000000000bc2000bd4000b640040e3000be0000ada01031d0003b824231100063a00002a0000f80000fa0104cd01026d0100ed000bde0860e108a0e109a4c10962610a20e10006800024e300067c0a62610a60e12664c10009580004d600019c0004fc0005060005c80052e30054e315531118d4911a14c10012e30000000c84c10cc4c10000e3000000000bc2000bd4000b640040e3000ada01031d0003b824231100063a00002a00008e00008400002001049d1824911423111023110000f80000fa0001140003900104cd01032d01026d0100ed000bd8000bda2023112024912060e12220e120a0e10cc4910d84910006440000e3000b340006c021a4c10006800024e32660e12662612664c100019c00010e000bdc01e4b300d4b319949118d4910094b32050e1145261105321000b8000000001032d01026d05626105232100067c0123a30004a20005060005c80052e30054e315131115531118d4911a14c10013a3000000000bd4000b64000bc2000ada0003b800009a0000360000f000002000001401031d14231100011401026d0100ed000bcc0008062660e124a0e12460e12620e10022e3256261056261016273000af4000b1a000b2a000b2e154261000000000bc2000ada00063a0003b800009a01049d18249101031d0001140003900104cd0100ed0004d62660e124a0e100019e25a4c1000bd6,
  0x849d0004d60084cd01049d000ada18249101031d0001140003900164d3000524000bf80008a2000bfe000000000b3c000bfc000000000b6e000b70000b460000001984c118c4c1000b460000000000f80000fa000bf20080ed00019c00849d0004d60084cd000524000bf60054d300085a1a14c1000b3c000000000ada0007b001031d000114102311000630000bf200849d0080ed0004d600831d0000f801091d00082600066c0000000000f80000fa000bf20080ed00010e00019c00849d0004d600832d00831d00826d01031d000ada14231110231100011400039001032d01026d0100ed0042e300070800d2e3145261000b9c161321000b7c104321000000000bf00000ed000340000b26000000000ada01031d0001140003900100ed00002000005000007800000a00009a00004200002a0003b8000be4000b26000be8000728000bee04e0e108e0e120e0e10160f3000000000b260007280000f80000fa00010e00019c000ada00063a0004d6000be601091d1c291101049d18249101031d1423111023110001140104cd01026d0100ed000bea000bec016b130007240163330860e108a0e109a4c10962610a20e10024e300067c0a62612664c10004ac0005440004b00004ae0012e300133320d0e10006200000000004d6000be6000b2601031d0001140003900104cd01026d0100ed2060e12220e120a0e1216261000b820022e300067c0006802662612664c10004ac0005440004b00004ae0012e320d0e118d4910054e300000001032d01026d0100ed0460e104a0e10562610523210620e10022e300067c012363000644266261000544,
  0x860e1000b240000f80000fa000bf20080ed00010e00019c00849d0004d600892d00891d00831d00826d0c40e1000c18221261000bf41442610000000000f8000c14000c16000534000bb60042e3001b13144261215261000000151311155311001b1300000021d9210001be1049211c4921000b5600000009a4c10000f80a24c120d4c12094c12194c10006800014e3001593145261000bb6000000000ada0007b00100ed000c0808a0e10860e10000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00832d00826d0104cd000bf6000c0a000c0c000c0e000530145261105321005393000000000b28000b240044e300054200041600000009a4c10a24c11a14c10006800054e300000001026d000c080962610100ed0860e1000b24000bf200849d0080ed0004d600832d00826d0000f80c40e1000bf41442611443211612611213210053930000000000f80000fa000bf20080ed00019c00849d0004d60084cd000c06000c0000009e000524000bf8000bfe0008a2000000000b240000f80000fa000bf20080ed00010e00019c00849d0004d60084cd000ada01031d0001140003900104cd01049d01026d0100ed20249100051e0001e000052600d0f321a4c120a4c12224c100000e01e0f30460e105626100068000067c000c042214c11a14c10054e300000000051e0044c318c4911984910004c31884d1000b2400849d0080ed0004d60084cd00826d000c0220d4c12094c12194c10005360014e300051c14526100d2e30000000054e30052e319949118d4911894c11452610014e30000000000f80000fa000bf20080ed00019c,
  0x1503111543110a22610a24c1148261000c0e0003630005301053210053330005320005e005232100000001049d000ada000c1e20249100051e01091d20291101031d2023110100ed000c0808a0e10860e1000b240000f80000fa000bf20080ed00010e00019c00849d0004d614231110231100011400039001026d000c22000c20000c0a00006601e3931613910000000962610005340052e30042e30000240122e31442610a22610000000100ed08a0e10860e10000f80000fa000bf20080ed00010e00019c00849d0004d600832d00831d00826d01049d000ada18249101031d14231110231100011400039001091d01032d01026d15131115531114526100066c0013330005300001540044e318c491198491000b44150311110911000b7c0000000100ed000c0808a0e10860e10000f80000fa000bf20080ed00010e00019c00849d0004d600892d00891d0084cd00832d00831d00826d01091d000ada1c291101031d1423111023110001140007ac0007b0000156000c10000c1a000b28000c1c2213112219112214c1000c0e0005301452611053211c592100024400d39300d993000b7a000000000c1a000b28000c1001031d000114000ada14231110231101091d1c29110001560007b00007ac0006300100ed000c0808a0e10860e10000f80000fa000bf20080ed00010e00019c00849d0004d600892d00891d0084cd00831d00826d0104cd000c12000bfe000c0e000524000530000136145261000634000bb6000000000c1001031d000114000ada14231110231101091d1c29110001560007b00007ac01026d000c080962610100ed08a0e1,
  0x10532120526100d3331482610005e000036305232100053200000000051e000b2400849d0080ed0004d60044e30002d8000c0e18c491198491000b3000051c2224c100053600067c000000000b240100ed000c080860e108a0e101026d096261000c1e01049d000ada20249100051e000c28000c300000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00831d00826d0104cd155311145261149261000530000c2a000c0e0000000000f80000fa000bf20080ed00010e00019c00849d0004d600832d00826d01032d01026d000c2e0005340042e314426114432120926122226121232100060001236300008200000001091d000ada20291101031d2023110000f80000fa000bf20080ed00010e00019c00849d0004d600892d00832d00831d00826d1c291114231110231100011401032d01026d0100ed151311155311145261149261001363001333000082000c2c000b7c144261144321222261212321012363000000104921000b4c21d92100015c009b130000002224c120d4c100067c0012e300000001049d000ada000c1e20249100051e01091d20291101031d2023110100ed000c0808a0e10860e1000b240000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00826d0104cd000c24000c26145261000c20000530000c0c000c0e000000000c2401049d000ada000c1e20249100051e01031d20231101026d000c080962610100ed08a0e10860e1000b240000f80000fa000bf20080ed00010e00019c00849d0004d600832d1423111023110001140104cd01032d0005340052e30042e30000240122e30003f0,
  0x4d601031d000ada14231100011401026d0052e30052730000240122e300003a05626121626101e273144261000b1a04426100000001049d000ada000c4020249101031d202311000bf200831d00826d18249114231110231100011400039001091d15131115531114926100066c00135300015400005c01e353000b44000b52000000000c3e0100ed000c4020a0e12220e12060e10000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00826d000ada0104cd01049d01032d0040e300052604432121a4c121632100068000067c000c02000000000c00000bf800009e0000000000f80000fa000bf20080ed00010e00019c00849d0004d6000ada0100ed000b24000c3a04e0e108e0e1000c3c000b8400d0f3000b28000b60000000000b2401031d00011400039001049d00000e00072401e0f32024910001e0000000000b240000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00832d00826d01031d000ada14231110231100011401049d01032d01026d0100ed000c080860e108a0e1096261000c1e20231120249100051e000c28000c362214c1221261000c38000c0e0005301452611053210005340042e30003f015031115431114826100d3330003630005e0000532052321000000000bf4144261000000000c2801049d000ada000c1e20249100051e01031d20231101026d000c080962610100ed08a0e10860e1000b240000f80000fa000bf20080ed00010e00019c00849d0004d600832d00826d1423111023110001140104cd01032d000c30000c320005340042e30003f0150311154311000c34000530,
  0xc500a20e10860e108a0e10104cd09a4c100068001026d09626100067c0000f80000fa000bf20080ed00019c00849d0004d600010e00826d0004a2000506005007009007000c5200832d20d0e12210e10012e321532121526100831d15531111531101031d000ada14231110231100011401032d044261144261104321000b2200436300d3330005e00005320523210000000000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00831d00826d01031d000ada1423111023110001140003900052e3000c02000bce00006601e393161391000000000c3e0000f80000fa000bf20080ed00019c00849d0004d60084cd01049d000ada18249101031d0001140003900104cd0100ed000c4c2210e12090e12050e120d0e1000c4e0000c201e4d30164d32194d1000bfe2060e12220e120a0e10014e321a4c10006800000000000f80005240008a2000bfe000000000c3e0000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00832d01031d000ada1423111023110104cd01049d0100ed000c402023112024912060e12220e120a0e1000c4a000b640040e3000be00cc4910d849121a4c10006800054e319949118d4911894c11a14c10014e3000c44105321000b80000000000bf200832d00831d00826d01031d000ada142311102311000114000c46151311155311149261000c48161261161321144261104321000b680009d0009353000000000c4601049d000ada000c40202491000c420cc4910d8491000c44000000000c3e0100ed000c4020a0e12220e12060e10000f80000fa000bf20080ed00010e00019c00849d,
  0x1140003901442611043211c4921000b74000b6a000b5600015c000718000a88000000000bf20080ed0100ed000c58000b26000728000c6204e0e108e0e120e0e1000724000000000c58000be6000b260000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00826d0104cd01026d0100ed000c600860e108a0e109a4c10962610a20e100068000067c0005060004a20004ac000544000c020012e320d0e1000000000bf20080ed000c58000b26000728000be600826d01026d0100ed000c5c2210e12090e12050e120d0e12152610012e3000024000c5e0007242060e12220e120a0e12162610122e300000001026d0100ed0460e104a0e10562610620e100067c000000000c58000be6000b260000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00826d01049d000ada18249101031d0001140003900104cd01026d0100ed000c5a2060e12220e120a0e121626100067c0005060004a20004ac000544000c020012e300068018d49121a4c10054d3000b7e0000c201e4d3000000000bf20080ed000c58000b26000728000be60000f80000fa00010e00849d0004d600826d01026d0100ed000724000bf60460e104a0e10562610620e10004ac00067c000000000bf20080ed0100ed000c3e000728000c5604e0e108e0e120e0e1000724000000000c3e0000f80000fa000bf20080ed00010e00019c00849d0004d60084cd00826d0104cd01026d0100ed000c500860e108a0e109a4c10962610a20e100068000067c0005060004a2005007009007000c520005c8000c54000b64000be00040e3000000000c3e0100ed,
  0x104cd01049d01032d01026d2222612224c1222321222311222491154261148261000bfe000c0e1503210003f00003630002ba0000000001ba0054d3000840000bfe21a4c12224c10009e000000001049d000c6a0004fa000c6801031d0001140003900100ed000c6e00010000011600600700a00700e0070003cc000c7800831d000c7600006601639300000001049d000c6a000c6e000b240004fa000c6801031d00011400039000005000006200000a00003600041c016393000c762663112523112563110001da00a0f300a33300a273000b860003f0000b1a0000000c14910001ba141311101311005393000000000b240c40e11442610042e30000000080ed00000a000c70000000000b88000ac4000000000c681814910c14910001ba01031d00011410231100074a00063010131100559300000001031d0001140003900104cd0000c20164d300012a1a24c1000132000bfe000000000b2400849d00063a00000a00041c26649100a0f30020f30001e026249100000001031d00011400039001049d01032d01026d0100ed0000f80000fa000ada102311142311182491000bf20080ed00826d00832d00849d0084cd0004d600019c00010e000c640000ed00026d00031d00049d0004cd000b24000b2600051e000bfe000b1e0005240000a001e4d30860e108a0e108e0e1096261000c66000c0e0005301452611053210005340042e315031115431114826100036300d33300053200060e052321000000000c640000ed00049d00051e00092d00032d00026d000bf200891d00831d0080ed01091d000ada1c291101031d1423111023110000f8,
  0x181491000c7a000c901023111824911c291100074a202311202491202911141311101311000c7600051e00569300017600006601e393000a24000c92000b5a000b4c00015c005b131c191100891d24291100041c00000018c491198491000b4a000b42000b3e000b6a154351000000000c7a000c6801049d000c6a1814910c14910001ba0004fa01031d0001140003900104cd0100ed000100000c7200011600600700a00700e0070003cc000c8200826d00831d0084cd000c7600006601e393000c840814d108d0e10890e10850e1000c88000c8a000c8c000c8e000bfe000bfc000c0e0001d8000520000a7219a4910000000994c121a4c10a14c10006800014e3000000000b280100ed01031d0001140001000001160001ba0003900104cd01049d01026d2222612224c122249100051c000c0e0001d8000520000a7219a49100000009526101026d0c40e1000c86000c740a12612162610012e300067c0000000002a4000a9c00000001092d01026d222261222921144261104921000b6a0000000001ba0054d3000392000bfe21a4c12224c10009e00000000100ed01031d000114000100000116000c72000c7a000c6801049d000c6a1814910c14910001ba000b240004fa0003900104cd01026d00002000000a00041c00050e000b28000b6000a0f32662612664c1000c7c08d0e10890e10850e10952610994c10004700042e3000c7e000c800002200014e3000c0e0a14c100000000050e0003900104cd01049d00068019a49121a4c10001b6000c0e000000000b2400050e000b28000b6000041c0100ed01031d000114000100000116000390,
  0xa24000b72000c9211091111c911000b4c000b5c00015c00db131442611c1911000b4e00891d2429110000d400e933000000000c681814910c14910001ba0104cd20a4c1000bfc000bfe01026d20a26118a4c10100ed04a0e1000390000c720001ea00017400d4d308d0e10890e10094c3000ca000826d000c88000c74000c0e0001ce00052000000000041c00050e0005d4000c0e0000000104cd000c9418a4c10100ed04a0e1000b240004fa01031d00011400039001049d01026d000c6c00099c000736000c9600849d00063a00002000006200008e0000a80000b200000a00003600002a00041c000c700001000162730164e326649125a49124a26124a4c10024b300a4b326249100051e000b5e18c491198491000b341844e1000c98000c9c00d493000c9a18d4c11894c10005de00000001091d01031d00010a0001cc2523112563110001da26291100a39300a59300a693000c92000000000b240001e000074000d493000ad01994c118d4c11894c10450e10004b60014e3000c740612610000000104cd00849d00041c24a4c101026d24a2610100ed04a0e1000c680003900007120c90e10c50e10cd0e10d94c10000fc0005de0014e3000740000470000c741612610612610052730000000104cd18a4c10100ed04a0e1000c6801031d00011400039001026d0001ba0c1491181491000c6e0054d3005693000c7208d0e10890e10850e114131100831d00008e00041c0005d40164b324a26124a4c10952610002a40007440012e3000c740a14c1000c0e0000000004fa000c6801031d00011400039001091d01049d000c6a0001ba0c1491,
  0x52200047000051c00000001031d00011400039008d0e10890e10850e10952610004700042e3154261148261150321000363000b2001e36300021e0093630002fc0005e01113210053330000000100ed000ca60460e10004fa01031d0001140003900104cd01049d01026d000c6c00099c000caa00849d00063a0000620000a80000b20000ce00000a00003600009a00041c000c7001627326649125a49124626100a4d30024d30005d8000bfe2624910166c32624c100051e000b40000c9c000740000442000cac00d4931994c118d4c11a14c10016c30000000c50e10cd0e10e14c10012e300000001031d0001140004fa01032d10632101092d1c6921000156000c680001ba0c14911814910054d3000ca800831d00891d1413111013111c1911005b130000000100ed000c6e000c720850e10890e108d0e101032d106321000b240004fa000c6801031d00011400039001026d00006200005800041c016393246261000c760952612523112563110001da2663110092e30012e300a3530a1261000c74000b280042e3154261148261150311000b2c000000000b240004fa01031d0001140003900104cd01026d0100ed000c9404a0e118a4c1000c9e20a4c1000bfe000bfc0001e0000ca400849d00063a00000a00041c000c7000050e0001ea01e0f324a26124a4c1000c0e0002140005200001d20000000104cd20a4c1000bfc000bfe00026c01026d20a26118a4c10100ed04a0e1000c6801031d00011400039001091d0001ba0c1491181491000ca21023111c291100074a202311202911141311101311000c7600569300017600006601e393,
  0xc7200002a0000360000ce00002000001418a4c101031d00011400039000099c0161e30166c30162730164e3000cba000cbc00000001049d26649100849d01091d01031d00010a0001cc2523112563110001da25e91100a3930023930001f800a99300ab1326291100051e000b7a00000001031d00011400010000849d00041c000b240003900007400054931994c118d4c11894c10096c30016c31a14c1000bfe000bfc00026c0001f00044e3000c0e00054218c491198491000c9a0006c3000c880a12611542610042e30000000104cd00041c24a4c101026d24a261000b24000c680003900004e60007120c90e10c50e10cd0e10d94c10000fc0014e30007400e14c1000470000bfe000bfc000c0e00026c000c740004380a12611612610052730000000104cd18a4c1000390000ca4000c6c00099c000736000c960000000104cd01049d000cae000cb400849d00063a00009a00041c26649125a49100a4d30024d3000bfe2224c1000000000ca601092d000cae20692101032d20632101026d2062611c69211063210004fa000c6801031d0001140003900001ba0c1491000cb200831d00891d141311101311000c761c191100006601e393005b1300599300015c000a6c000b54000b74000b28000b56000b6a1d09211dc921154261000b50000000000c681814910c14910001ba000ca601032d000cae20632101026d2062610100ed0460e1106321000b240004fa01031d0001140003900104cd01049d00002000004200041c00050e2460e1246261246321000b28000b60000cb00054c30001ec000c7c0450e10490e104d0e1055261202491,
  0xcc40004f80100ed2220e12060e11814910c14910001ba0004fa01031d0001140104cd01032d01026d000100000c840001160a10e108d0e10890e10850e1095261000c8e0012e300067c216261216321000cc8000b64000be00040e3000000044261144261104321000b220043630005e000d33300049c00008201e363000000000cc2000cc40004f80100ed2220e12060e1000c681814910c14910001ba0004fa01031d00011400039001092d01091d0104cd01049d01026d0000620000780000a80000bc0000dc00009a00002a00041c00050e000b640040e3000be021a4c10024e30006802663112660e12662612664c126691126692114131110131100079a1c1911000c7c0054d30054e3005b131824911c291120231120249120291101e4d305526100015c0001760cc4910d8491000b48000b6c000b3a000000000c681814910c14910001ba000cc20004fa01031d0001140003900104cd01049d01026d0100ed000c6c000c6e0054d3000100000c720810f10a10e108d0e10890e10850e100011600099c0012e309526100826d00006200008e00003600002a00041c2462612562610006d200600700a00700e0070003cc016393000c762523110120070160070001180164b30164e30005ca00079a000bfe0001680000000004fa0003900104cd01032d0100ed000ca61063210460e1000cb618a4c1000cb800849d00063a0000620000780000dc00041c000c7224a4c1246321000cbe000cc020a4c100050e000bfe000bfc000b28000c0e0002980005200001f00000000104cd000cb800849d00041c24a4c101026d24a2610100ed00063a,
  0x44e3000b400001d80000000004fa01031d00011400039001091d0104cd01049d01026d0100ed000cc2000cd204a0e118a4c120a0e100072400099c000736000c6c000cd400849d00063a0000620000780000a80000ce0000dc00003600002a00041c000c720166c30162730164e326649125a49124a26124a4c1000cd600010a0001cc2523112563110001da25e91100a39300239300a5930001f800a99300ab13262911000b7a000b4c000b6c0cc4910d8491000b4400000000079a000740000cd0000742000bfe000bfc0054930050f300029818d4c11894c10610e10016c30000000100ed20a0e1000c6801026d0001ba0c1491181491000c6e0054d3005693000c720a10e108d0e10890e10850e11413110012e300831d09526100041c24a261000000000cc201031d0001140003900104cd01049d0100ed000ccc00849d00063a0000a800000a00005800009a00002a00041c000100000c7226649125a49100011600090a0005d800a4d30024d3000724000c6c0164e3000bfe2624912624c1000cd000010a2523112563110001da00a35300a593000b52000b3a00000000079a000442000cce0054930050f31994c118d4c11a14c10450e10014e30000000c50e10cd0e10e10e10d94c10014e3000000000cc20004fa000c6801031d00011400039001091d01049d0001ba0c1491181491000cc40004f8000cc600831d00891d1413111013111c1911005b13000cca1824911c291120231120249120291100017600015c000b4c000b6c0003ba0003bc000b44000000000c68000cc600831d1013111413110084cd00832d00826d0080ed000cc2,
  0x1091d0104cd01049d01032d01026d0100ed000100000c7200011600099c000ce4000ce619a4910005d82663112662612669112669212663211413111013111c1911201911000cea0161e3016333016363000ce80044e3000b40000cda0007680008400002760894e108d4e10854e10042e30952611c69210006000012e314432100015622126122192100054600db13000336000b780000000100ed00011600039001032d01031d0003cc10632100e00700600700a007000000000c6820149119849118c4912013111013111413110c14910001ba01031d000114000390000cde0002a0201591000b4a190591000b6a000b321543110000000104cd00009a00041c000ce40004fa00003601031d0001140100ed000100000116016273000c7200002a00004200000a0000ce000062000c6c000cd80003900007360166c30164e3000ce20000002664c10001680008e42624c1000bfe0000000100ed01031d000114000100000116000c682014911814910c14910001ba0004fa00039001032d01026d000cda18c491198491000cdc10632124626124632100055a000ce00008400001d80890e1000c880002d80006000042e3144321000000000bfe000b3020d4c12094c12194c12214c10014e30016c3145261000b8c000000000c680c14910001ba01031d0001140003901413111013112013110002dc0002a0000b44150311110311000b6a0000000100ed01031d0001140001000001160004fa000c6800039001091d00600700a0f300a00726631126691100e0071413111013112013112019110003cc00d6930002a0000176000c920000000001ba,
  0x1023111c29110007ac0007b000015600d99300d39300db13000b7a000000000c68000cd82013111013111413112014910c14910001ba000c6c0004fa01031d00011400039001049d01026d0100ed000100000116000cea00099c000cf219a491000cf600639300633300636300006600005400004600d393000cf818c4910044e3000b40000cda0007680003920894e108d4e10854e10042e30952610006000012e31543111503111443212212610005461482610002fc000363000000000b4a000b6a154311150311000b32000000000c682013111013111413112014910c14910001ba0004fa01031d00011400039001092d01049d01026d0100ed000cf40044e3000b40000cda0007680008400894e108d4e10854e1000a720042e30952610012e31c69211543112212610001560009a214426114826100db1300d9930002e3000b7a14c391000000000c681013111413111814910c14910001ba0004fa000ce800006625639126639125239100d3932623910026930009c00000b60002dc00d693000cf00000000100ed01031d000114000100000116000c681013111413112014911814910c14910001ba000c6c00039000073600017600d693000cf00044e3000cda000520000000000c682013111013111413112014910c14910001ba000ce8000c9200006600d393000000000c681814910c14910001ba000cd80004fa01091d01049d01031d00006200041c000cec10231100074a242911000b36201911000ce800000000041c00004200009a000062000050000014000c68000cd82014910001ba000c6c0004fa01031d00011400039001092d,
  0x1413112014911814910c14910001ba000390000176000d0c000cf00044e3000d04000520000000000a2400d693000000000c68000cd820149100051e1814910c14910001ba0004fa01091d01049d01031d00006200041c000d0810231118249100074a000b36000d00000000000cfe00050e00041c00009a000062000020000b24000c68000cd82014910001e000051e0001ba01031d0001140003900104cd01049d01032d01026d0100ed000100000c72000ce4000116000cea000d060044e3000b40000d040008400001b619a4910005d80002762663112662612062610002b02013110042e31543111503110003f01482610002ba00036300000000041c0004fa000c6801091d01049d01031d000d0219a4910005d8266311266911000ce82019110000000001ba0044e3000b4000019a0001f0000000000c682014910004fa01091d01031d18c491000d002523112563110001da26631100a393002393000cf8222911000000000c6820149119849118c4911814910c14910001ba01031d000114000390101311000cde000176201591000000000cd80004fa01031d0001140003900104cd01049d01026d0100ed000cfc00849d00063a000c6a0000620000780000ce0000dc00003600009a00002a00041c000ce40460e124626101627326649125a491000cbe00a4d30024d30005d82624910166c30164e300051e0003c8000ce0000b4018c491000000000b24000cd80004fa000c6801031d00011401091d0001ba0c149120149100051e0001e0000cee0080ed00826d00831d00832d0084cd00891d1413111013112013111c1911201911000cfa,
  0x12e30000000104cd01049d000cfe000d1800849d00063a00009a00041c26649125a4910024d300a4d32224c1000bfe000000000cd80004fa000c6801031d00011400039001091d01049d0001ba0c149118149120149100051e000d0a00831d00891d1413111013112013111c1911201911000d161023111824911c2911000d14000176000b5a000b4c00015c00db13000000000cd8000c68000d0a00891d20191100831d2013111013111413110084cd00832d00826d0080ed000b242014910001e000051e0001ba000cfe0004fa01031d00011400039001049d01026d0100ed000100000116000cea000d1000e0f300000e000d1219a491000d140044e3000b400007680001ea0003920001d20042e30850e1000a721543111503112062611442611482610003f00003630005e000d33300e3630002fc000046000000000c682013111013111413112014910c14910001ba18c491000ce8000cf800006600d3930000000100ed01031d000114000100000116000c681013111413112014911814910c14910001ba000390000176000d0c000cf00044e3000b400005200001ea0001d800000001031d000114000100000cea0100ed000116000cd8000c68000d0a00891d20191100831d2013111013111413110084cd00832d00826d0080ed20149100051e0001ba000cfe000b240004fa00039001049d01026d000d0e19a491000cf40044e3000b40000d040007680008400854e1000a720042e3206261154311150311144261148261000b200003630005e000d3330002fc00008201e3630000000100ed01031d000114000100000116000c68101311,
  0xb4a000b44000b6c00db1300015c000000000c6801091d24291120191101031d1023111814910c14910001ba01049d000d14000b36000000000c68000cd82014911814910c14910001ba000d1a0004fa01031d0001140104cd01049d0100ed000100000c72000116000cea2090e1000d2200831d00832d0084cd141311101311201311000d1e000d240040e30cc4910d8491000d262060e12220e100068019a49121a4c1000d0c000be0000b42154311114311004263004323000cc8000000000c6800891d20191100831d20131110131114131100832d00826d20d0e12050e12090e12210e10100ed0001160c14910001ba01031d00011400039000099c0009a00012e30005020009a6095261215261215321000ad0000b4a00d353000cc8000b62000b6814826100000001092d01026d0100ed000b640449210442610443210006000000820163632060e12220e1212921216261012363000000000cd8000d1a0100ed000c7220d0e12050e12090e12210e101031d000114000100000cea000116000c682014910001ba0004fa0003900104cd01049d01032d01026d00003600009a00004200002a00041c000ce4000d1c0040e30cc491000d1e000d2000099c0162730163630164e30012e319a4910005d8266311266261266321141311101311215261000600000b8c000cc80000e30000000104cd0100ed2060e12220e100050e000680000be021a4c100000020d0e12050e12090e12210e10014e30005c8000174000bfe00000000041c0000360100ed01031d00011400010000011600039001026d000b6400050e04426100099c000550215261,
  0xd3600891d20191100831d2013111013111413110084cd2014910c14910001ba0100ed000c720104cd18a4c104a0e100039001031d000b24000ca200051e000c6c000d12116311112311000d38000cf818c4910044e3000520000cda00000000d39300006801a3930000000100ed000c720104cd18a4c104a0e100039000002a00041c24a4c1000d3420a0e1000d1e0164e30000000104cd00041c24a4c101026d24a26100002a0000360000ce000c682014910001ba0100ed000c7218a4c104a0e101031d000114000390000b24000ca200051e0164e30166c3016273000d0418c491198491000ce00001740003920001f01884d108d0e10890e10850e1000c880005d00014e30a1261000000000cd801031d0001140003900104cd01049d0100ed000d1a000d3000849d00063a00000a00009a00002a00041c000100000c7226649125a491000ce40001162090e12050e100090a00a4d30005d80164e3000bfe0005c8000000000d1a000cd80004fa000c6801031d00011400039001091d01049d0001ba0c1491181491201491000d281023111824911c291100074a141311101311201311000d0c000176000d2c0080ed00826d00832d00891d2210e12090e12050e120d0e11c1911201911000d2e0040e30cc4910d8491000b42000b44114311000b6c00db1300015c0000000004fa000b64000d24044261000c5e2152610012e3000000000c681814910c14910001ba01049d18249100039001031d00011410231100074a10131100017620131114131101091d1c291120149100006200041c0002a02429111c1911201911000d2a0cc4910d8491,
  0x1031d000114000390000b6001e0f3000d4a20a4c100050e000bfe000bfc000c0e000296000000000b24000b60000d3c00849d00041c0000620000780000dc000cbe000d320104cd24a4c101049d25a49126649100002a0000360000ce0000c800008e0000200100ed000c7201031d00011400010018a4c104a0e1000cd80004fa00039001032d00099c0166c30162730164e3000d482624910024b31063210165c3000d3e0000000104cd00849d00041c24a4c101026d24a2610100ed04a0e1000d44145261149261155261000d4600d4931994c118d4c10002460014e30092e32214c1221261000c0e000c740000001552611492611452610004e60cd0e1000cac0092e30012e3000c0e000c742212610000000104cd00849d00041c24a4c101026d24a2610100ed04a0e1000390000d4000d4931994c118d4c11894c1000d42085261045261000ad00000000094e30014e32214c1221261000c0e000c740002a40001ee000470055261000000000b240004e60c90e10c50e10cd0e10d94c10014e30e14c1221261000c0e000c741442610002a4000470000b1a05526100d27300000001031d0001140004fa00849d00006200039001639301049d25a4912664910000b20000a800008e01092d01091d01032d262491000bfc0024b300269300259320d4c12094c12194c12214c11c69212463212469212563112529110014e30016c30015c30001560009a21553210c50e1000bb60000000100ed000c720104cd000d3218a4c104a0e1000cd80004fa000390000d360084cd000d3a20a0e1000d1e0000c60164e3000000000cd8000c680004fa000d32,
  0x11400010000011600073400039001032d01026d0164d300099c0005600163330054d30005500006b40a10e108d0e10890e10952610012e3000000000be6000b260104cd01026d0100ed0080ed0007820000000004fa000c6801031d00011400039001091d0104cd0100ed000cd8000d3204a0e118a4c1000d521023111c291100063a00074a000d2c0001ba0c14911814912014911413111013112013110080ed00826d00891d0001761c1911201911000d5420a0e12210e12090e12050e120d0e100099c0009a00001560012e300db13095261000b4c00d353000b3e000000000c6800063a000d2c00891d2019110084cd0080ed1814910c14910001ba01031d00074a10231100011400039001091d000b24000d4e000d140044e3000b40000b3800052000022000e4d300052400009e0000000104cd000d3218a4c10100ed04a0e1000cd80004fa00039001091d01049d01031d01026d000c72000d3c00849d00004a0000780000a80000ce00002a00041c26649125a49124a26124a4c1000d5020a0e12210e12090e12050e120d0e1000c6c00099c0166630166c30164e3000cce0014e30012e3000d1c0005c800079a1994c12152611552610552610040e3000bfe000bfc000be00d84c10cc4c10c84c100d66300d6c300d4d31442610006c300010a0001cc0046632523112563110001da25e91100259300021011431100ab13262911000b58000b6c000000000d4c000d4e0000000c40e1000b28000000000d3c00849d00041c0000620000780000dc000cbe000b24000d320104cd24a4c101026d24a26100000a0100ed000c7218a4c104a0e1,
  0x1140003900104cd01049d01026d0100ed000d622060e12220e121626100090a00067c266491226261000268000b7e21a4c10007b42264c10006800000fc00079a00071200010e0054e30005060004a20004ac1994c118d4c10014e3000000000d6000849d00002a00009a000036000020000d56000d580100ed01031d000114000100000116000be6000b260007340004fa000c680003900104cd01049d01026d00099c0005600164d30164e326649125a49100055000a4d30024d3000b7e00057c2624c100079a000cd00000fc00071200010e0054e30004a20004ac1994c118d4c10014e300000001031d000114000100000cea000d56000be6000b260004fa000c6800039001091d0104cd01049d01026d0100ed0001ba0c1491181491000d5e00831d00891d141311101311000c761c191100569300006601639301e393005b130000b62220e12162610126930009be19a49121a4c11d291121231121291100017608c4c10984c100015c000b4a000b44000b6c00000001031d000114000100000cea000d56000d58000be6000b260004fa000c680003900104cd01049d0000620000a800009a000d5c016393000560000d5a000c7619a49125231126631100259300a4d31a24c1000b7e00000000009a00003600000a0000ce0000b200008e000020000c681814910c14910001ba000d58000be6000b260104cd01026d0100ed2060e12220e100090a000784216261226261000b7e00067c0122730007400001ea00d4d30a10e108d0e10890e10850e10012e300000000009a000036000050000014000c681814910c14910001ba0100ed01031d,
  0x54e000a6c00015c202911202491000b7a000b4c000b6c0cc4910d8491000b44000000000d56000be6000b260004fa01031d0001140003900100ed000100000116000d58000d6c20a0e100099c000d742210e12090e12050e120d0e1000d680012e300826d2152610000000104cd18a4c10100ed20a0e1000736000c68000d7200831d00849d00010a1413110c14911814910056930000000003900100ed01031d00011400010000011620a0e100099c0104cd18a4c1000c6801026d00002000005000003600009a00004200002a0005600162730164d30164e324a26124a4c100079a000d6e000d700000fc00071200010e0054e30005060004a20005440004ac18d4c10012e30000000100ed01031d00011400010000011600073400039001032d01026d0007400007420054930050f31894c10610e10450e10006bc0000000001ba0c14911814910054d3000000000d56000d580100ed01031d000114000100000116000be6000b260004fa00039001026d000d662210e12090e12050e120d0e1000d6a00826d2152610012e30000240162e32060e12220e121626100067c000000000d56000d58000b26000d6620d0e12050e12090e12210e1000be60004fa01026d0100ed00000a000d682060e12220e121626100090a00067c2262610012e32152610000000000360100ed01031d00011400010000011600039001026d00099c0005600012e3000550215261000000000d560104cd01049d000d6000849d00009a000d6419a4910001f41a64910024d3000b7e1a24c1000000000d6000849d00000a000d56000d58000be6000b26000c6801031d,
  0x164e3000d6e00569308d0e10890e10850e10994c10002200014e30044e30a14c1000bfa1884c1000416000bfe000d840005500a12610000000044e318c49101031d000c681413112663110104cd24e4c10100ed08e0e104e0e100039001032d01026d1442610005d0000b1a0002b0000580000000000c6801031d00011400039001091d01049d0100ed0004fa000d7e0001e80001001023111824911c291100063a000d7a000d7c0001ba0c149118149120149100831d00891d1413111013112013111c1911201911000176000d80000b4c000b6c0003ba0003bc000b4400000000db1300015c0000000004fa00039001026d0100ed000d56000b26000be6000d76000d7a000d7c0080ed00826d2210e12090e12050e120d0e12152610012e3000024000c5e0162e32060e12220e121626100067c20a0e1000000000c6800063a000d7a2014911814910c14910001ba01091d1c291101049d18249101031d1023110001140003900000620003b82429112423111c1911101911201911141311201311000d2a0001760002a00cc4910d8491000b4a000b44000b6c00db1300015c000000000c6800063a1814910c14910001ba01091d1c291101049d18249101031d102311000114000390000d7800831d00891d141311101311000c761c1911005b130001760000660007b000054e00015c202911202491000b4c000b6c0003ba0003bc000b44000000000c6800063a1814910c14910001ba01091d1c291101049d18249101031d1023110001140003900000620003b82429112423111c1911101911141311000c760001760002a0005993005b130007b0,
  0x1091d01032d01031d01026d000c6c00073600073c000d6e15626115231111e91101ab13012b13162261162321122921000b74000d980000c60164e30000000084cd0994c10080ed0850e10890e108d0e1000b260002200014e3000c0e0a14c10000000100ed000d8208e0e104e0e1000c6801031d0001140003900104cd01049d00002a000d8c24e49124e0e10001ba0c1491181491000d9420e0e10007f8000000000d820100ed000d8c24e0e10104cd000b26000d4e000d9220e4c100050e0004d2000c0e000000000d4e000b26000b2401031d01049d000d820100ed000d8c24e491000d8a15231101026d15626114a261146261000c681814910c14910001ba0104cd24e4c124e0e100002a00004200003600008e18e49108e0e104e0e1000114000390000c6c0164b30164e3000d6e0054b308d0e10890e10850e10994c10002200014e30044e30a14c11884c1000416000d8e000d901442611443210006ae000000000b26000b2401026d15626114a26114626101032d000b1a00a2731662611663210005f80000000a136101a36300000000056000041c20e0e1000b2600000000002a00009a00000a01049d000d8218e4910100ed08e0e104e0e1000c6801031d0001140003900104cd0001ba0c1491181491000d8820e0e10064d30007f800071e000000000d820104cd0100ed000b26000d4e000c72000d8620e4c100050e0004d2000c0e000000000d820104cd000b2600041c24e4c10100ed08e0e104e0e1000cb8000c72000d4e000b24000c681814910c14910001ba00002a00003600002001049d18e49100039001026d000c6c000736,
  0x5693005b130055930000660000e40000ac000da420e0e100073600073c15626115231111e911012b13162261000be6000c6c000d6e00079a0000c60164e3000000000c68000d9600831d10131114131100010a0084cd00849d00832d00826d0080ed000d820104cd01031d01026d000b26000d9a20e4c1000bfe0003920850e1000d9e000da21622610006aa0005e20053330005aa00000001031d000d9e15231101026d1562610003900100ed000d8204e0e108e0e101049d18e491000d960104cd000d9a20e4c100831d00010a00849d0084cd000b26000bfe000392000d9c0080ed0890e1000d4e000b24000c6800891d1c1911101311141311005b130000e40c149100599300011401092d01091d01032d144261000da0162321222921104321000b741c492101ab13000b5611e9111de911000a6c00000001031d15231101026d156261146261000c6800831d10131114131100010a00832d00826d0005e20005e6000b760005f80000000003900100ed000d8204e0e108e0e101049d18e491000d960104cd000d9a20e4c100831d00010a00849d0084cd000b26000bfe000392000d9c0080ed0850e10890e1000d4e000b24000c6810131114131100832d00826d01032d01026d000c88000cb80042e31442611443212222612062612162612123210005e600533300047e0005aa000046000000000b26000d98000c0e000520000000000b26000c68000d9600849d0c149118149100831d00010a1013110055930000ac00891d1c1911141311005b130000e4000c7600006600569301049d000d8218e4910100ed08e0e104e0e100039001092d,
  0xc6801032d000d90000b1a00a2731663212663112213211413111013111043210005e4000b22000000000c680c14910001ba01031d000114000100000392000ad0000bfe0450e10490e104d0e12194c12214c10014e30000000100ed000d8208e0e104e0e1000724000b24000b26000d4e000b60000c72000da6000c6800039000099c000dac00826d00831d00849d00010a0c1491000db02052612092612152612212610012e304d0e108d0e100d0f3000000000c6800849d20149100831d00010a0084cd00826d000b2601049d18e4910100ed08e0e104e0e1000390000dae08d0e10890e10850e1000c88095261000c740012e3000d9c2214c1000000000c680c1491000b24000b26000d4e000b6001031d000114000100000392000ad000051c0552610004b60000000100ed000d8208e0e1000b26000c6c000c72000d4e000b24000da601049d18e49104e0e1000c6801031d0001140003900104cd01026d0000200000ce00003600002a000d8c0166c30162730164e324e49124e4c10001ba201491000d36000cda18c491198491000da80001740003920001d81884d108d0e10890e10850e10002d80014e3000daa0005500a126100000001049d24e4910001ba0104cd24e4c1000392000d4e000b26000b240100ed08e0e104e0e100039001026d0005d0144261000c880002b60002b0000b1a26626100a273000000000b30000ce0266261000b8a00000001049d000d8218e4910100ed08e0e104e0e1000c6800039001091d01031d01026d000d960080ed00831d00849d0084cd00891d00010a141311101311000c760c14911814911c1911,
  0x100ed000d8204e0e108e0e101049d18e491000b26000c72000dbe0104cd20e4c1000dc0000bfe0001ea0084cd00831d00010a000c6800849d0c1491000524000d9c0850e10890e110131114131100832d00826d000b2401032d000da0000dbc1623211043210000000003900100ed000d8204e0e108e0e101049d18e491000b26000c72000dbe0104cd20e4c1000dc0000bfe0001ea0084cd00831d00010a000c6800849d0c1491000524000d9c0890e1000da600891d20191100832d00826d000d4e000b2401032d01031d01026d000ca2000c88000d120042e3000c74116311112311106321144321222261000600000082012363000000000d4e000b2600050e0004d2000c0e000000000b24000b26000d4e000b600100ed000c72000da601049d000d8218e49108e0e104e0e1000c6800039001031d01026d000db214626114a261156261152311000db800826d00831d00832d00849d0084cd00010a141311101311000dba000db408d0e10890e10850e10994c1000d980014e3221321104321000dbc144321000000000b26000b24000b220043630005e40002fc00008201a3630000000000c60164e300000001031d000db215231101026d15626114a261146261000b24000b26000d4e000b600100ed000c72000da601049d000d8218e49108e0e104e0e10003900104cd00003600004200002a000d8c0164e324e49124e4c1000db408d0e10890e10850e10994c10002200014e32214c1000d8e000c0e000db614426100055022126100000001049d000d8224e4910001ba01031d15231101026d15626114a261146261000b26000b24000da6,
  0xb2400091d00031d00026d00039001092d0104cd01049d0004fa000dce000c8800d9930002d60042e300032e000d98000d9c15426100003019a49118a4c100030801a4e3000cea14c3911c6921000b7a000d800000000100ed01031d0001140001000001160001e8000dcc0000ed000b2600034000831d00010a00849d0004cd000bfe0084cd000392000c6800891d1c191110131114131100826d000d4e000b2400091d00031d00026d00039001092d0104cd01049d0004fa000c880002d60042e300032e000d98000d9c15426100003019a49118a4c100030801a4e3000cea14c3911c6921000d80000a6c000b7a000000000c6801031d00011400039001091d01049d000d8218e491000dca1023111423111c291100063a000d7a000d7c0001ba0c149118149120149100831d00891d1413111013112013111c1911201911000176000d80000b4c000b6c0003ba0003bc000b4400000001049d000d8218e4910100ed08e0e104e0e1000390000da6000dc620e0e1000dba000dc80005600080ed00831d00849d0084cd2090e12050e100079a00010a000d1e0005c8000392000b7e0000000104cd01049d0100ed24e49124e0e124e4c10001ba2090e12050e100079a000d1e0005c8000392000b7e000000000da601049d000d8218e4910100ed08e0e104e0e1000c680003900104cd01031d01026d000b26000c72000dbe20e4c1000bfe0001ea000dc000831d00832d00849d0084cd00010a0c14910005240890e1000d9c000dc2000dc41442611443211622610006000005e200000001031d000dc215231101026d15626114a261146261000390,
  0xde2000de0000524000000000dda000de20002a4000000000dd80890e1000000000dd82090e1000000000dd400001e000000000dd4000098000000000dd4000034000000000dd4000006000000000dd40000cc000000000dd4000028000000000dd400005e000000000dd400001c000000000dd40000c4000000000dd4000096000000000dd4000040000000000de40000fa000000000dd82050e1000000000de0201491000000000dde000600000000000de0000dd80004d6000000000ddc00010a000000000dd60084cd000000000dd600849d000000000dd600832d000000000dd600831d000000000dd600826d000000000dd60080ed000000000dd4000aae00000001031d01049d01091d000390000114000c68000dcc0000ed00031d00049d0004cd00091d000b26000d4e000bfe00034000831d00849d00891d00010a1413111013110c14911814911c1911000dd21023111423111824911c2911000176000d80000b4c000b6c000b5a000b58000000000c68000dcc0000ed000b2600034000891d1c191100849d0c149100831d10131114131100010a0084cd00826d0004cd000bfe000d4e00092d00032d00026d01031d00011400039001091d01049d01026d0100ed0001000003920001e8000116000dd018e491000d9c0002d6000b741043211c4921000c8800db1300007e000b5615626115231101ab1300d99311e9111de911000a6c0000000100ed01031d0001140001000001160001e8000dcc0000ed000b2600034000831d00010a00849d0004cd000bfe0084cd000392000c6800891d1c19110c149110131114131100826d000d4e,
  0xe38000e3a000df4000000000e36000e32000e26000e1a000000000e36000e24000e2a000e2c00032e000000000e34000e2c000e240002d6000000000e32000e04000e0a000000000e2e000e30000e0c000000000e2e000e02000000000e28000e22000000000e26000b26000000000e26000b24000000000e240004cd000000000e240000ed000000000dfa000df2000e1c000e20000e06000dec000e12000e0e000e0c000e22000000000b7e000bfe000000000e1c000df0000df6000dfa000b24000b26000d4e000e1e000e08000e1a000e0a000de81443210042e3000000000d4e000b26000e1c000df2000e00000dfc000dfa000e14000e0c000dea0003c8000b40000e1818c491000000000df8000dfe000e16000e10000dee000000000dd6000d98000000000dda000de2000de4000ce0000000000de0000ddc000c76000000000de6000de0000de2000c4e000000000de2000dd800079a000000000de4000dd80006f6000000000de2000dd80005c8000000000de6000de4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ms_ok : ∀ I : Fin 256, ms.testBit I.val = true →
    ((∀ a ∈ toSet I.val, ∀ b ∈ toSet I.val, ¬ adj a b) ∧
      (∀ u : Fin 8, u ∉ toSet I.val → ∃ a ∈ toSet I.val, adj u a)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prog_ok : check ms 200 prog = true := by decide +kernel

end PEqualNP.Outside.L_meta_138225

open PEqualNP.Outside.L_meta_138225 in
theorem PEqualNP.Outside.L_meta_138225 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro h
  obtain ⟨C, _, hsz, H⟩ := h
  refine core (pOf C (flC C)) ms (sym_link C) ?_ ?_ 200 prog prog_ok
  · intro U hU hms
    rw [← eval_link C (flC C) hsz U]
    exact (H (toSet U) (ms_ok ⟨U, hU⟩ hms)).1
  · intro U u hU hu hms hUu
    rw [← eval_link C (flC C) hsz (U ||| 2^u), ← insert_toSet U u hu]
    refine (H (toSet U) (ms_ok ⟨U, hU⟩ hms)).2 ⟨u, hu⟩ ?_
    rw [mem_toSet]; simp [hUu]
