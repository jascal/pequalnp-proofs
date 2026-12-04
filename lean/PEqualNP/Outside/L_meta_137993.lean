import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137993
open PEqualNP.AndCount

-- Lower bound by a kernel-checked resolution refutation. A circuit with at most 3 AND gates is encoded as a
-- parameter mask; the constraints (false on every maximal independent set, true on every one-vertex extension)
-- become clauses over the parameter bits and the gate values at each point; a SAT solver found the refutation,
-- which the checker below replays by resolution (each lemma is a chain of resolutions on base clauses and
-- earlier lemmas). The two sides of each gate are put in a fixed order first, which shortens the refutation.
-- Nothing is trusted but the checker, whose soundness is proved here.
/-- A number with prescribed low bits. -/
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

/-- Value of side `sd` of gate `i` at the point `U`, for the parameter mask `p` and gate values `G`. -/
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

/-- The final gate values satisfy the gate equation. -/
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

/-! ### The extended assignment: parameter bits, gate values at every point, and the equal-start bits -/

/-- Bit `t` of side `sd` of gate `i`: the eight vertex bits, then the gate bits. -/
def idx (i sd t : Nat) : Nat := if t < 8 then 16*i+8*sd+t else 48+6*i+3*sd+(t-8)

theorem idx_lt (i sd t : Nat) (hi : i < 3) (hsd : sd < 2) (ht : t < 8+i) : idx i sd t < 77 := by
  unfold idx; split <;> omega

/-- The two sides of gate `i` agree on their first `t` bits. -/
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

/-- A clause `(pos, neg)` holds at `q`. -/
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

/-- Resolution on the variable with mask `a` (a power of two): `c0` has it positively, `c1` negatively. -/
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

/-- Resolve the current clause `c` with a hint clause `h` on their clashing variable. -/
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

/-! ### The clause store: a binary trie indexed by the bits of the lemma number -/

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

/-! ### Base clauses -/

theorem testBit_shl_add (x off v : Nat) : (x <<< off).testBit (off+v) = x.testBit v := by
  simp [Nat.testBit_shiftLeft]

/-- A reason for side `sd` of gate `i` to be true at `U`: vertex `r < 8`, or gate `r - 8`. -/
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

/-! ### The same clauses computed with the primitive operations (fast in the kernel) -/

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

/-! The base clause with code `code`: tag in bits 0-2, point in bits 3-10, further fields above. -/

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

/-! ### The proof checker -/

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

/-- No parameter mask with ordered sides is false on every maximal independent set and true on every
one-vertex extension, once the checker accepts a resolution refutation. -/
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

/-! ### From a circuit to a parameter mask -/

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

/-- Side `sd` of gate `i` of the mask is side `fx fl i sd` of the circuit (the two sides may be swapped). -/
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

/-- The value of side `sd` (0 = left, 1 = right) of gate `i` of the circuit. -/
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

/-- Bit `t` of side `s` of gate `i` of the circuit. -/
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

/-! ### Ordering the two sides of every gate -/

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
/-- Swap the sides of gate `i` when they are in the wrong order. -/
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

def adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance adjDec : DecidableRel adj := fun a b => by unfold adj; infer_instance

/-- The maximal independent sets, as a 256-bit mask over vertex-set masks. -/
def ms : Nat := 680564733841876927258790612622732558400

/-- The resolution refutation: 200 tokens of 24 bits per number. -/
def prog : List Nat := [
  0x11b01818b02011b03311f00000000011b01818b02011b02b11f00000000011b01818b02011b02311f00000000011b01006b02011b02a11f00000000011b01006b02011b02211f00000000011b01006b02011b01a11f00000000011b01006b02011b01211f00000000011b01006b02011b00a11f00000000011b00806b02011b03911f00000000011b00806b02011b03111f00000000011b00806b02011b02911f00000000011b00806b02011b02111f00000000011b00806b02011b01911f00000000011b00806b02011b01111f00000000011b00806b02011b00111f00000000806b01006b03041b03606f00000000806b01006b03041b02e06f00000000806b01006b03041b02606f00000000806b01006b02823b03506f00000000806b01006b02823b02d06f00000000806b01006b02823b02506f00000000806b01006b02823b01506f00000000806b01006b02011b03406f00000000806b01006b02011b02c06f00000000806b01006b02011b02406f00000000806b01006b02011b01406f00000000806b01006b02011b00c06f00000000806b01006b01818b03b06f00000000806b01006b01818b03306f00000000806b01006b01818b02b06f00000000806b01006b01818b02306f00000000806b01006b01818b01306f00000000011b00806b01006b03806f00000000011b00806b01006b03006f00000000011b00806b01006b02806f00000000011b00806b01006b02006f00000000011b00806b01006b01806f00000000011b00806b01006b01006f00000000011b00806b01006b00806f00000000011b00806b01006b00006f,
  0x806b01818b02823b00b23f00000000011b00806b01006b02823b02223f00000001818b02011b03881b02718f00000001818b02011b02823b02518f00000001006b01818b02011b03a18f00000001006b01818b02011b03218f00000000806b01818b02011b03118f00000000806b01818b02011b02118f00000000011b01818b02011b03818f00000000011b01818b02011b03018f00000001006b02011b03881b02714f00000001006b02011b03041b03e14f00000001006b02011b03041b03614f00000001006b02011b03041b02e14f00000001006b02011b03041b02614f00000001006b02011b02823b02514f00000001006b02011b02823b01d14f00000001006b01818b02011b03314f00000001006b01818b02011b02b14f00000001006b01818b02011b02314f00000000806b01006b02011b03914f00000000806b01006b02011b03114f00000000011b01006b02011b03814f00000000011b01006b02011b03014f00000000011b02011b03881b03f11f00000000011b02011b03881b02f11f00000000011b02011b03881b02711f00000000011b02011b03881b01f11f00000000011b02011b03881b00f11f00000000011b02011b03041b03e11f00000000011b02011b03041b03611f00000000011b02011b03041b02e11f00000000011b02011b03041b02611f00000000011b02011b03041b01e11f00000000011b02011b03041b01611f00000000011b02011b03041b00e11f00000000011b02011b02823b03d11f00000000011b02011b02823b02d11f00000000011b02011b02823b02511f00000000011b01818b02011b03b11f,
  0x2011b03041b03c44f00000001006b02011b03041b03444f00000001006b01818b03041b02b44f00000000806b01006b03041b03944f00000000806b01006b03041b03144f00000000011b03041b03881b02f41f00000000011b03041b03881b02741f00000000011b03041b03881b01f41f00000000011b02823b03041b03541f00000000011b02823b03041b02d41f00000000011b02823b03041b02541f00000000011b02011b03041b03c41f00000000011b02011b03041b03441f00000000011b01818b03041b02b41f00000000011b01006b03041b02a41f00000000011b01006b03041b02241f00000000011b00806b03041b03941f00000000011b00806b03041b03141f00000000011b00806b03041b02941f00000000011b00806b03041b02141f00000000011b00806b03041b01941f00000000011b00806b03041b01141f00000000806b01006b01818b02823b0322af00000000806b01006b01818b02823b0222af00000000011b00806b01818b02823b0382af00000000011b00806b01818b02823b0302af00000000011b00806b02823b03881b02723f00000000011b00806b02823b03041b03623f00000000011b00806b02823b03041b02e23f00000000011b00806b02823b03041b02623f00000000011b00806b02011b02823b02423f00000000011b00806b02011b02823b01423f00000000011b00806b01818b02823b03b23f00000000011b00806b01818b02823b02b23f00000000011b00806b01818b02823b02323f00000000011b00806b01818b02823b01b23f00000000011b00806b01818b02823b01323f00000000011b,
  0x19841108406100043300000008906108506100900500500700000001044d01041d00041300441321a41120241122241119844101245320a44100000000010000041100000001011d000132000128005c130058330000fe01ec1301e833004c1300483318041100011a00010200000001011d00013200012801023d00e15300613300012c20223100012a00000000010a00211100000000012801023d26623102623122623100613300000000010000010400000000012801006d08606100011800600700000000010a00010c00000001023d01006d04223100011600010a00010c00000001006d00011801018d01014d01011d10a14110e18100011400a00700e00500e00700000004506104123100500500010800000000010000011100000009114100011e00000008506108906100011c00000000002201e16300916300000000400504406100000000a00508a06100000000600504606100000001200511211100000001100511111100000000010600111100000000800508806100000005000b00200700000005000b00200500000004800b00100700000004800b00100500000004000b00000900000004000b00000700000004000b00000500000000011b03041b03881b03681f00000000011b02823b03881b02d81f00000000011b02011b03881b03481f00000000011b01818b03881b03b81f00000000011b01006b03881b03281f00000000011b01006b03881b02281f00000000011b00806b03881b03181f00000000011b00806b03881b02981f00000000011b00806b03881b02181f00000000011b00806b03881b01181f00000001006b,
  0x8a06109214100012c00012a1021111c281100016a0019130000fa01691300000000814d00811d21114111111109014100016300d16300007601a16300000000881d21d8112218110018530000f600814d00811d01011d00013200012801081d01014d0168531c28111de8111e281101285310a14100014c00016600115321114111111109014100d1630001630000000000720161530000000001600001620048331c081121d81122181100183300000000d8330098331dd8110000001c181120181100d8331c081100483300000000844d00814d0881410884412111411221412194410015430000e80125430000000001020040050008330048331dc81100000000011a00407308406100010e0040070000002014112012311984110442310044330000000102ad14e2a101018d0ce18101011d0001320001280000b801e2b300000001011d00013201081d01041d1824111c281101ec1300000001011d0001320001280000b80162b300000001011d00013201081d01041d1824111c2811016c130000000001280102ad01006d0860610c62a10160e30000000000760161630000000001280102ad01006d0a20610e22a10160e30000000102ad01006d2062a120e2a12162a12222a120a0610122e30000000002ad0000020000060000120000ec00806d00811d00814d00823d0082ad00881d0001100001240001442052a120d2a12212a10010e320906108914100013e00d0730000000058330050731c181100013c0001080000000001020004330040051984110044330000000442311442310c42a10042b300000000010200011a004433004073,
  0x1e19300000000991300007000844d00818d01011d0001320001280102ad01014d01e91311211110a1410001260060070c62a110616100018610d1810001880000e30cc1810048930098930000f801e89300000000d0e300001801e0e300000001011d00013201041d00d1630001820000e800018019a411000184009c1319954100d4630000e20001740000000000fe01ec1300000000d5430095431994410000000000e801a54300000001081d01011d1c281100017a0000000001760001721c081100811d01081d01014d01011d01006d08606108a06109214100012c00016a00012a1c281100017a0099130019130049132211111001110000001021110001320000fa01e91301691300491320211110011100000000d16301a16300007600000000844d00814d01044d01006d10914120914120944118944109014109844100016300046300054300d16300d46300d5430000760000e20000e800017408606108a06109a44101a46300000000012801041d01014d01011d01e16301e46311211110a14119a41101a54300000000881d22181121d81100818d00811d00012801081d01014d0018530000f600016c21e81120281122281100012a01285300012c10a14120a14109014100016300016e00d16310d18100017011111100000001014d0018530000f601285310a14100012a00012c01011d00013201018d0019130000fa0129130d21812121112121811001110011c300119300009601e1c300008e01e1930001c30041930cc18100000000007601e16300000000881d22181121d81101011d00013201081d01014d01006d000168086061,
  0xec0000f201e83300012800000000007601216300000000010600010800500500013c00d07300107300015a20906100000022123121523100012a0013330000ac0102ad0001280001980c62a10001260060070000000102ad0c62a101018d0d218101011d00013200012801023d22123100113300003e00019601613322223100000000003e01213300000000d16300016e00000000881d0082ad00814d00811d0001280102ad01011d0040730001600001640c52a11452a12052a12052312050611402310840610880610001760001721c081100483300d8331dd81100017c00019021114111111121111109014110011100016300413300d16300d13300016e00003e10211111211101a13300018e0c62a100000000017c0001760001721c081100818d01011d00013200012801081d0102ad01018d01014d00018c0011530019130000720000fa00017e00012a00018e0ce1810d21810c62a100e00500600700012600a00701615320a14109014100016300016e00d16310d18100119300008e01219322211110011100491301a91301e9131de81100000001011d00013200012801023d0001880000e30cc2a10042b300d2b30000b800015601e2b314623115623101a2b300000000017c0001760001721c081100844d00841d00818d00814d00811d01011d00013200012801081d01018d221111221141221181221441221411100111090141098441180411004913000163000463000543004c1300991300007000017e00012a00018a1de81101a9131121110d218100016e00018800d1630000e310d1810cc181004193009193000052,
  0x1e68111de81100a83300000001011d00013201081d0001a001a8331de8110000000082ad20d2a100806d00811d00011000823d00012400010800013c0442a10001b800d0730010730040732090610840610000000082ad20d2a10442a10c42a10cd2a101011d00013200012801006d00806d00811d00011000823d00012400013c00000e0001b60840610040730040e301e07300d0e308a06100001801a0e300000000000e0082ad0cd2a114d2a100811d00011000806d00823d00012420d2a11442a10442a10c42a10042b300d2b30000b800818d20d18101011d00013200012801023d01018d01006d00500700814d00013c0001a600406320a06122206120906101207310211114223101e2b30d218100019e0011632111410901410881410001b400431310c1810001c300d1c300009601a1c300000000d31300005801e31300000000002c01226300000000000e01011d00013200012801006d08406100015a0040e301e07300d0e308a06100001801a0e300000001011d00013200012801006d08606120606101e07300015a0000000102ad0c62a101023d14623101011d0001320001280000b801e2b300000020a0612220612090610010e30000180120e300000000000e00010201011d00013200012801018d01014d01006d00811d00011000806d00823d00012408406100015a01e07308606108a06109214100017800416310814110c1810001930001c300d19300d1c300008e00009601a1c301e1930ce18100000000011210d1811091410090070001a400000000d00700d0050000000001060001080050050000020000ec00881d000164,
  0x15011211112211119a41101251300000001011d00013200012801041d0102ad01023d1462310c62a10001d200000a00000e00806d00811d00823d0082ad00841d00881d04906120906108906100d0732060710001520060e30000180001d40001d600407300012200041100081100023120111121111122111121941121d811205231001133001433001513001c1300003e0161330000c80164330000d20000fe00015011211112211119a4110125130000000402310440610480612012312052312152312212310012b30cd2a120d2a100d0e304c2a10000e300000000806d08906120906104906108406108806100017600000001011d0001320001280102ad01023d01006d00607300e0732060612062312062a11402310002310402310040730840610880610001d000806d0490610890610001760000000102ad0c62a101023d14623101011d0001320001280000140000a600e0e300e2b30000e30042b30cc2a100000000010600011000123100811d24623100000a0060730000000001000001020001ca00607300000a00000e00806d04906120906108906100d07300015a00000000010000010224623124606100012420906108906100015a00d07300000e01e07300000000001e00014c00012800000000012a00012c01011d00013200012801081d01023d2018110001c400607326623125e81126281100283300000021e81122281122681100283300000001081d0001c02018310048330001641c081121e81122281122681100283300000001011d00013200012801081d0001bc0001640001be00e83326681125e81100a833000000,
  0x40730001920840610880610000f22058310001bc00018e0c62a100000000811d00011000806d00823d00012401011d00013200012800d07300000e01e0730000000840610c42a10040e30000000ce18100e00500000000814d20914110914100806d08906100811d00011000823d0001240082ad01011d0001320001280102ad01023d01014d01006d0001da0001e014023104023100426300407300d07300000e01607308606108a06109214100017801a0730041631021111422311001111081411101410001de2011112111112211110001630011330c52a11452a12052a100d26300014000002c00d2b301a2630001520d62a10000000001da00814d10914100806d08906100811d00011000823d00012400818d01011d00013201018d01014d01006d2012312052312212310001dc0001de00d1330011330d118121118121111110011100413300415304406104806100d15300016608606108a0610921410001780001630d01810041930041c300d19300d1c300008e01e1930000960ce18101a1c300000001011d00013200012800003e01613300000000823d2212312152312052312012310001da00806d08906100811d0001100001240082ad01011d0001320001280102ad01023d00012610211100012a00012c0060071462310c62a10001520012b30cd2a10001882090e10001d600407300d07300000e01e07300000000881d00841d00823d00811d01011d00013200012801041d00012200041100081100023120111121111122111121941121d811205231001133001433001513001c1300003e0161330000c80164330000d20000fe,
  0x1f60002000002020002041101110009131dc831004c1319843100054300051310814100d5131221410000d20125130000000049130045431dc811198431000c1300000000018000954300000000dc130000fe01ac1300000011011101000510c1810001fc00000000c00700c00500000004423100400500000001014d10a14101011d11211100844d00012801041d08844100015e21944119a4110014630000e201646300000000d9130000fa01a91300000000811d00011000823d00012a00012c0001e804023100806d0001240002310001920000f214023100881d01011d00013201081d01023d0001f22011111c18111011112018112018310001c21001111c08110001a01462310043130049131de8110001b400d9131121110000fa01a91300000000023100012a00012c0001e80402310040730001d414023100811d00011000806d00823d00012400818d00814d0001280102ad01014d01006d0001080050070001a60090070001ec0001ee0901410001f00881410840610001630001940001260060072062a100018e0cd18100d00500000020a06122206120606122106100107300000e01207300000021114122114120a14121214122214100115300007201215300000000811d00011000823d00012a00012c0001e804023100806d0001240002310001920000f20040730001d40001280102ad01018d01006d0c62a10001e40060070001bc00a00700483320a0611c081108406108806100017200000000806d2050610082ad2052a11452a10c52a104023100023114023100811d00011000823d0001240102ad00012a00012c0001e8,
  0xe13324211126611100012a00a15300012c24a06124a14101e07300012000d07300000000021810111100811d00003400004800004c01011d01014d01018d10211111211112611110a14110e18100a15300020e00415300000000407300021601011d00021411211100000004123100123100000200003600811d00d13320111100013300413311011100000004123100123101006d01011d01014d01018d01023d01041d01044d01081d00012800012600013210211110e18100012a00012c00600700020600000a00004800004c0000600000c40000ee01e07300e07300d0730001ca00021219a41125a41118141120141100014200d43301e43300000010a14110211100013204123100123100020a00021000415300a1532668112661412664112664411c181120181109114118141120141109944100015c00020200014200d83301e8331de8110001f600020000020400000010211100013204123100123100020e26681126611126641100020c1c181120181120111118141100015c11011100d83301e8331de8110001f6000200000913004c131dc81100000010a14110211100a15300219312211112214111011110814100015300000026611126641120111120141111011119841100051300000000a51300020826641118141100000000d51301a51300000001011d10211100012a00012c01014d10a14100013200012801081d01041d04123100123100806d00811d00814d00841d00844d00881d0001e82011111814112014111c181120181108906109114109944100014200015c00d43300d8330000c80001a001e4331de81119a411,
  0xcd2a120d2a100d2b300014000000018443101041d00010000023200000a00003a00004800004c00007a0002360005131984110001582624110000002012311442310001000001020001fa04123114123100012801011d1101110041330002340001de00d13310111124211125211100012a00022400012c00014c00000001011d00013200012801023d01018d01014d01006d00010000012610211111211110a14110e18112214112218100012a0901410d018100012c0060070041530041c30041930042b30001ca00a15301a1c301a1930001ac26618100022e00d2b30091c30cd1810000002012311442310001000001020001fa04123114123101011d0001320001280102ad01023d01018d01014d01006d00806d00811d00818d00841d10111100015800051311011100413300d13300003e01613310211111211112214112218100012a01a1330901410d018100012c1462310c62a10001ca0040730042b30040e30001520001e800d2b30850610cd1810090e300001800014e0000000091c30011c30001c31081412211412621410000000d118111118100d19300000026218120d1812211812111810011c30000000102ad01023d1622a114623115623114e2a100014000a2b300000001018d01014d01011d10e18100020e00000020181126281100000001011d26211111011100021c08406109014100022200000001014d01006d26206126214120506120906122106111114100116300000020a06122206100215300000010815111015100016300000000407300811d01011d00013200012801014d01006d004133004153004163,
  0x11011100d13300015200013300d2b300014000000000010000010200015a00d07300011a01011d00013210d18120d18100d1330001b41101810003130001330d42a100014000023a0001b00001560000000011930011c300008e0161930000960121c30ce18100000000014d00024e00024800011000025401006d01011d01014d01018d01023d0001de26606108a0610001320921410a214126618126623100012400513310111111114112114110914110d1810011930011c300008e0161930000960121c30ce18100000000014d00024e0002480001100001c800025200025401006d01011d01023d0001de26606100013226623100012400016600513310111111114112114110914100115300000000000e0160730000000000020000060000ec00806d00823d00881d00012400014400000000014d00024e00024800011000010000010200024c00025000000200000600806d00823d00012408506120506100d07300015a00000000024800011000010000010201006d01011d01023d00012826606100013226623100012408506120506100015a0001e800d07300000a01e07300000000814d26614100003401014d00000022114121114120914100116300000010814111014100015300000000811d26611100003401011d00000000011010111100d15300000000811d24211100003401011d0000000c52a120506100d0e30001e60000002211412111412091410011530000000011c30090e32210612212a10001e600000000010000023a1442310001020001fa00d2b300d1930042b30001400001930cc1812052a12212a12111810011a3,
  0x1dc811000c1300000000024a00014d00024e00024800011000026200026800025401006d01011d01014d01023d01041d01044d00012826606100013210211111211110a14112214126623126644100012400012a00012c0002560050730890610850610994410911410a11410015430014630000e80125430000e201646319a41100000000024a00026200014d00024e00024800011000010000010222114121114120914100026401006d01011d01014d01018d01023d0102ad01044d00012800012626606100013210211111211110a14112214110e1812662312662a126644100012400012a00012c0060070002500002561462310c62a10010730001522011111412312012311101110001fa00015300026600021a00023a0011c30000960121c300000001011d10211100012a00012c01014d10a14111211100012801041d0001f808844100002e00008421944100154300146301254301646319a41100000000014d00010000010200000200000600001e00806d00823d00024c00012408506120506100d07300015a00000000014d00024e00024800011000010000010200025800025a00026000000200000600001e00806d00823d00024c00012408506120506100d07300015a00000000014d00024e00025800025a20914121114122114100024800011000010001006d01011d01014d01018d01023d0102ad0001de00012c26606108606108a0610001320921410a21412661812662312662a100012a00012400019e14223100024c0850611452310c52a12050612052312052a100025e0011c300025c0000960121c32011111011110ce181,
  0x1452310c52a10050730052630050e300000e00026e0001b200001801207300019e0d62a10120e310211120211100516320e18111011110111112114110d18110c18100119300019300008e01e19300000000014d00025401014d20a14122214121214100012400027200027800026e00019e0002740051630890710a114100116300000000014d00025401014d20a14122214121214100012400027201011d00013200012801044d01041d0102ad01023d01018d0001000001020050730890610994410a11410010730015430011631412311814110000e800019e0054330125432062312062a10000c819a41121a41121a4410001fa01e4330044330001421884410001400001430001ac1101810052b320e1810cd1810011c30000960121c300000001014d21214122214120a14101011d00013200012800014d00000e00026e01e07300019e0002740051630890710a107100116300000012114110914100116300000000025400010000010211118109114100516300507300019e00000e0001ae00000000014d00011000025401014d21214122214120a14100012801011d00012610211100012a00600700026e0050730890610a114100026c09114100000000010000010200000e0001ae00000000010000010200011000025401023d00012600012801011d10211100012a0060072062310001fa01006d20606100013201081d01041d0050730001440010730994410000f21011111814111c1811001543005433005c130059130000e80125430000c80000fe0000fa19a41121a41101291301e4331de81121e81100443300013601ec13198411,
  0x14d01044d00028620914122114109944100028800216300019e00002000024c00806d08506100000001044d0015430000e801254321a44108844109a44101023d01006d2062312460610001fa08506100028400000000844d25a44100008400254300000000012801044d01041d0015430014630000e80000e201254319a41121a44101e46318844100446300000000024a00014d00010000010200024800011000024e00026a00027c22114121114120914100026401006d01014d01023d01041d01044d00012826606120a14122214121214126623126644100012400028008606120623120606100026e0002500001fa00015a00019c00d0732011110994411101110015430014630001530000e80000e208806101254319a41121a44101e46318844100446300000000024a00014d00024800011000024e00026a00027c00026401023d26623101006d2660610001240102ad2662a101018d26618101014d21214122214120a14101011d00013220914121114122114100010000010200019e00025200024c00012c0850611452310c52a12050612052312052a100012a00011a10211114223120211111011100015308806100027e0001b40003131542310d42a10042b30040e300d2b300d0e300015600001801a0e300000010111110d1810011930011c300008e0000960121c30ce18120e18101e19310c18100019300000000014d00024e00024800011000025401006d01011d01014d01018d01023d0102ad01041d01044d26606100013220a1412221412121412661812662312662a126641126644100012400027200027a085061,
  0x22e21118111011100019310c18100000000024a0002a001011d0001320102ad01018d01014d00028200014d20a14121214122214100029a00029e00011021111111111121114111011100814d00002000004800004c00007a0021630002280021c30c62a120e18124e18110c1810d118100019300d19301e19300000000014d00000200811d00814d00011000026400000000028200024a00014d00010000010200029a00011000029c00814d0000340000200000480000840000c401006d01011d01023d01041d01044d0001280021630021530025430001320860612062312060612460610001ca24623100026e18241120211124241121a4410001fa00015a00012411011100d07300015308506118844100907300443318141100d43301e43300000000014d00029a00011000029800026400000000811d00024400004800215300000000014d01044d00028601011d20914100214300010000010200011000029400029600028a0001431101112021112011110001ee00000001011d00014d00029000028e00014300028c11011100012c20211100012a00000001023d01006d00029224606124623100012400000000014d00216300019e00002000024c00806d04506100000001044d20914122114100014d00010000010200028e00216300019e00028c00002000024c09a44100806d20506100254300246300011a08806100008800003200154319944121944100d46318844100446300000001006d00010000010220606100026e00015a00d07300000000014d00010000010200216300019e00002000024c00806d0001e820506100015a,
  0x2560001c800024c08506120506104506100d07300015a0000002091412111412211410002a001011d00013201018d00014d0002ae0002ac11011111018120111120d18100024000025c00007201215310211100000000818d24e18100007a0021c30000000002a000011000029420914121114122114101011d00013201023d00014d0002aa0021c300007a00007e00806d0082ad0011c310d1810cd2a114d2a120d2a120d18110c18100019300d19300008e0121931021111422310001de0002a80001b400d13300002424616100031300013300024c0020e30542a10850610000180002420000000002a000011000029420914121114122114101011d0001320102ad01018d00014d0001000ce18114e2a110e18124e2a10001520001de0002a800002000002424616100806d00823d00024c0850611452310c52a12050612052312052a100d2b300025e00014000025c00013310111100d1330000000002a000029401011d00013200012801006d00014d00010000010200216308606124606100025601616300024c08506120506100d07300015a0000000002a200024a0002a001011d00013200012801044d01041d0102ad01023d01018d01014d01006d00028200014d00010000010200814d26214124a14125214100002000002e00004800004c00007a00029a0002860021630021530002280021c30001100860610c62a12460610001ca24623118241101619324e1810002560001240164630002a400114322106122111122144100015a00011a11011100d073000153099441085061088061188441009463004463000000000110211111,
  0x25600811d00002000000a2521110102ad01006d0001000001020002b20002a826211100d11300022200015a00a0732462a12460610452a10002bc0000000002a001011d00013200012801023d01014d01006d00014d0001000001020001100002b20002b81221410a21410002560001c800016600024c0002402011111011111101110002be04123104506100823d24623124223126206100000a00a07300015a0000000001de01041d01023d01006d00010000010200d1330001330002bc00806d24606126206100000a00015a00011a00a0731422311824112422312424111452312052311814111442310002ba00000000010000010208506120506100d07300015a00000001011d0001320001280001000000600000b001651301663300d51300d6330002380046330000000001100002b22091412111412211410002a001011d0001320102ad01023d01018d01014d01006d00014d0001000002b01121110921410d21810001de0001c800016600024c0002402011111011111101110002b614523120523104523100d1330002b400013308506100806d24606100000a00001400007a0020730020e30161c314223124e2a10011c300015200023a00000000823d24623124223100000a00207300000001011d0001320001280002560001de0102ad01023d01006d00010000010200d13300d07300013300015a20506100806d24606100000a00001400007a0020730020e30161c314223124223124e2a10011c300015214523120523100023a0000000002a001011d00013200012801014d01006d00014d00010000010208a06124a06110a141,
  0x115300000000014d00025401023d0002b601011d00013200012800025601006d0002d00001de0001c80002d200806d2460610000200021630000000001240002ca00513300027400000000014d00025401023d0002b60001280102ad01018d01011d01006d00012610211110e18100012a0021c300219300600700007e0000502462a12460610001240002ca0050730890610a11410010730011c31011110cd2a100519300000001011d00013201014d00014d00007200016610211111211110a14112214101215300000000014d0002c600025401011d00013200012801006d00010000010200811d00511300024425211100000a00004800004c11114100012a00022800012c0001c80002560002740002ca24a06124606100a07300029a00015a26206100000008506104506100507300000000010025a41126241100a43300a51300443300051319841100000000010000010200010600011000141100123100811d00024400003400003a0000600000c401011d01023d01041d25211124623125a41100213300a43300a5132621112622312624111101110001fa00051300443319841100000000028200024a00014d0001000001020002a001011d01023d01081d0001280001320002a20002a62211412111410002c000811d00111325211100024400000a00003a00004800004c0000ee00006c00012a00022800012c0001c800024c0002c20052310001ce0018110001c600213325e81126211126223100a91300a8331101110001fa0009130048331dc81100000000014d0002a000024400012a00012c0001c800024c01011d000132000128,
  0x20a1412221410002b601044d21214100028601011d00013200012801041d01006d0001000001020000200000480000840000c400216300215300254320623120606124606100026e18241120211124241121a4410001fa00015a0001240002ca00507311011108944100015300907318844118141100443300543301e43300000000014d0002c600025401011d00013200012801081d01023d01014d01006d0002e000814d26214124a1412521410000200000480000ee0002b60021530021631c281124281108606124606101683300025600012400014400000000014d0002c600025401011d00013201044d01023d01018d01014d01006d0002cc0002de00012c08a0610a214109a44109214100012a0002b60025430002ae1021110000840001de00806d00012400513310111111114112114110914110d18100025c00000000014d0002540002ce0002dc11111109114100515300000000014d0002540002ce01011d00013200012800025601014d01006d0002d60051530a11410891410002da24a06110a1410002ca0001c800116300000000014d0002540002ce0002d60051530891410a114100115301011d00013200012800025601023d01014d01006d0001000001020002d81221410001de0001c80051330011630412310002ca00823d24223124623126206100000a00a07300015a00000000014d0002540002ce0002d60051530a114101011d00013200012800025601044d01023d01006d0002b60002d41121110001de0001c80002d200806d24606100002e00246325a441005133041231089441001153000000101111121141109141,
  0x2740000000001100002ca0002fe0490610050050610610001080011631011110911410051530000000050730051330911410002740000000001240050730002d20911410000000001320001000001021021112022311824112021112024110001fa00e51300e43311011100051300443319841100000001011d00013200012801041d00010000010200015a00011a00e07300012c00012a10211118241120211120241100e51300e43311011100051300443319841100000000010000010208606120606100e07300015a00000000811d00814d00823d0001100002ec0000000002f000811d00814d0001100002ee00000000014d00003401006d01011d01014d00012800013220a1412121412221410002ea00000000014d00025401006d01011d01014d00012800013220a1412121412221410002ea00823d0002ec0000000002e800806d00000000010000010200000a00002000216308606120606100e07300015a00000000012400014d00025401014d22214121214120a14101011d00013201018d00811d00818d00841d00844d00027200027a0002ca08506100000e00026e01207300019e10211120211100516311011112114110914100027e00000000024a00014d0002820002c40002c600025401011d01014d01018d01023d01044d0001320002e220a14121214122214100029a0002860002ae0002b60002e400806d00814d00841d00012400027a0002720002ca08506100000e00026e01207300019e10211120211100516311011112114110914100027e00000000024a00014d0002820002c40002c600025401023d0002e201014d,
  0x8606108a0610a214109214100012a00019e10211114223118241100024c1452312052310850612050610c52a12052a10001fa00030c20211111011100015300027e0880610001b40003131542a10d42a10042b30040e300d2b300d0e30001560000180120e300000000011001011d00013200012801018d0001000001de00643300651300025e0000c800006400025c20111110111118141111011100d13300d51300d43300013300051300015800000000014d00030400030601006d01011d01014d01018d01081d0001280003080001321021111c28110001de00613300683300003a0000f200806d00811d00814d00818d00823d00881d00011000012400014400513300025610111111114112114110914110d18108a0610a214109214100025c00000000014d00030600012801041d01014d01011d00010a00012a00012c0060730002560002ce00000a00806d00811d00814d00823d00841d00844d0001100001240002ca0050730911410891410a11410994410002d600115300116300146318141100014c0000e201646300551311211112214119a4110000d201251300000000000200025400811d00011000000000014d0001000001020002f20002f400003400000a0000480000600000c40000ee00006c01006d01011d01014d01023d01041d01081d00012800013220a1412121412221412261410002f600019e0002f80002fa00012a0121530120730001960060070001262260610003002261111101110003020001060018110012312268111e681122623100e83300e9130001fa0048330009131dc8110000000002ca005113111141,
  0x41930d42a10cc1810002b300000001011d00013201018d00011000806d00823d00012400818d00814d00014d0001de00513310111111114112114110914110d18100025c00000000823d00814d00806d00024c2052312050610001fa08406100010e00400700000000024a0002e600031800811d00031400000000030a0002a001011d00013200012800014d00000a00003a00031600613300607310211100012c00012a00000000014d0000c400006000000a00030a0002a001011d00013200012801014d01006d20a1412121412221410002ea0002f60002f822614100019e22606100024c20506100000000011000024a0002e600030a0002a001011d0001320001280102ad01023d01014d00014d00010000010200806d00814d00823d0082ad00844d22114121114120914100012400030e00031000024c00031200014c00025611211110a14112214100107300019e2011112012311412311462310c62a11101110001fa0060e30001520001530000180002660010e300021a00023a00000000814d00024a0002e600030a00014d0002a000030e00031000024c00011000806d00823d00012420914121114122114100844d01014d01006d00010000010220a14121214122214100019e20606100026e00028e00107309944100011a20111111011100015308806100028400000000806d0001000001020850612050610001e800015a00000000011000806d00823d00012400024a0002e600030a00814d20914121114122114100841d0082ad00818d0002a001011d00013201041d01023d01018d01014d01006d00014d00010000010200012c,
  0x1221412221410001c80001de0002560002fc00000001011d00013200012801014d00823d00814d00806d00014d1121112121410001c80001de0002560002fc00000001011d00013200012801014d00823d00814d00806d00014d20a14110a1410002560001c80001de0002fc00000001023d01006d00014d00010000010200032800032600019e2062312060610001fa08406100010e00400700000001011d00030800031e10211100000000012801023d01011d00011000806d00823d00012400881d00844d00841d00818d00814d00014d00027200032400032200012610211100027000012a0002ca00600700026e00000000823d00814d00806d00014d2062312022310001960002d200000e01207300000000014d00011000818d00806d00823d00012400814d00027200032001011d00013200012801018d0082ad0001000001020001fa00413300e13300003e0002d200513300000e00027601e07310111112114110914110d1811452310850610c52a100015a0011c30011930052b30052e30000960121c300008e0001560000be0001480ce18120e18100014000e1930040070000730041930080090cc18100c00500000001011d0001320001280102ad01023d01018d01014d01006d00011000806d00823d0001240082ad00818d00814d00014d00010000010200012c08606108a0610a214109214100012a00019e10211100031c00031e0002722022310001fa00413300e13300003e00513310111112114110914110d1810002740011c30011931452310c52a10000960121c300008e0052b30ce18120e18120e2a100015600e193000140,
  0x600700026e00000000011000032e00032c00806d00823d00012400881d00814d01011d00013200012801081d00014d0002560002ce00031e0001440050731021110000f20911410891410a11410168330002d60011531de8111c18110059130000fa01291300000000011000033801014d1221410a21412221410002580002de00000000033801014d00010000010200031c00033e0a214100033200000000010000010200031c00814d20914121114122114100033801014d01011d00014d00033a0002b200033c1121110921410001c800000000806d00823d00012400844d0082ad01011d0001320001280102ad01023d01018d01006d00010000010200019e0860611462310c62a100031000025600014c00015200107310e1810002662012311412310080050001fa00400700023a0011c30000960121c300000001023d01014d01006d00014d20a14121214100019e2062312060610001fa08406100010e00400700000000014d0002540002a000000000814d00011000014d00010000010201006d01014d01023d00032000033022114121114120914100031c00031000033200033420a14121214100019e2062312060610001fa08406100010e00400700000001011d0001320001280102ad01023d01014d00806d00823d00012400844d0082ad00025600014c00107311211110a14100026620123114123100019e0080050001fa1462310c62a10040070001520060e300023a0000180010e300000000014d1221412221410001c800000000032001011d00013200012801014d00823d00814d00806d00011000014d00032c00032e00032a,
  0x26e01207300000000034200011000012400033801011d00013200012801044d01041d0102ad01023d01018d01014d01006d00014d24241100035000025620a14121214120223100026e0001b20021632562a126618100034800000008606108a06109214109a44101246301254300546300154319941100000000011000033801011d0001320102ad01023d01018d01014d01006d00014d00010000010200806d00814d00818d00823d0082ad00012400033600034000034200034a00012c08606108a06109214100012a00019e10211100031e0002722022310001fa00413300034c00513310111112114110914110d1810002740011c30011931452310c52a100009600008e0052b30121c30ce18120e18120e2a100015601e1930001400041930d42a10cc1810002b300000001011d00013200012800003e01e13300000000814d00011000033800033600034000034200806d00823d00012400881d00844d00841d0082ad00818d01011d00013200012801023d00014d00010000010200032c00032e00034400027200033a0003240001fa0041330003460003480002fc00003e01e13300000000011000012400033801011d0001320001280102ad01023d01018d00014d00010000010200000e00026e00027601e0730120731452310850610c52a100015a1422310052630051630050e30052b30052e30001b210111112114110d1810000180000b80000be0001480d62a10011930120e301e2b300008e01e19320e1810001400041930d42a10cc1810002b300000000011000033800012801011d00014d00012610211100027000012a0002ca,
  0x24606100216300000001011d00013200012801006d00010000010200012a00215300012c26606122606100e07300015a00000000011000033801011d00013200012801023d01014d00010000010200036820a14121214122214100036a00215326623122623100e1330001fa00413300000024223120223100e1330001fa00413300000000011000033801011d00013200012801023d00613300035c24223100000000011000033801041d00010000010200036400035c00036218241100000001014d22214100033a00000000011000033801011d00013201014d01006d00014d0065130001c800034208606108a06109214100019e00000000011000012400033801011d00013200012801081d01041d01023d00014d0001000001020003540041330001fa00035e1422311824111c28112022310063130168330001de0165130164332424112428110058330051330054331c181111114112114119941100151300000000011000033801014d00035c20a14122214100035a00000000011000033800012a00012c0003080002de00025800000000011000033800012a00012c01011d00013200012801014d01006d00014d0003580060730002f62121410120730001960002fc00000000011000033800012a00012c01023d0003562062310002de00025800000000033800012a00012c01014d00014d0020730120730002580002fc21214100019600000000011000012400033801011d00013200012801014d00014d00034c00e1330051330002fc00034211114112114110914100027414523108506100526300035200012a00012c00025620a141,
  0x1fa22106120123100107300000000011000d13310111111111100913300000001011d00013200012800607300613300012c10211100012a00000012214126214100613300000000014d00034e0000ee00004800003a00002000000a00011000033801011d00013200012801081d01023d01014d01006d00010000010200037600037800037e00038000037c12214126214100613300000008a06124a14100607300000000024e0a614100607300000000013200037a0020730021631021112521410061330000000860610060730002562462312460612521410001240021531c281124281101683300014400000020a1412121412221412261410021632062312060610001fa08406100010e00400700000000014d00034e00004c00004800002800000a00011000033801011d0001320001280102ad01023d01018d01014d01006d00010000010200037200012610211111211110a14112214110e18100012a01215300215301219300012c0060071462310003742062312060610001fa08406100010e00400700000000011000014d0060730002560162632660612662312662a10002ca0001240050730911410891410a11410002d60012630051930d52a100000000014d00034e0000ee0000c400008400006000005400004800003a00002e00002000000a00011000033801011d00013200012801044d01006d00036600036c00036000037000613326606100034224606124a0610024630002de09a44100000001011d00013200012801023d01014d01006d00010000010220a14121214122214100036e2022310001fa00413300e133266061,
  0x11000033801011d00013200012801044d0102ad01023d01018d01014d01006d0001000001020003860002b200039400012610211111211112214110e18100012a0021530121530121c300012c0060070002502660612662312662a12664410002400011c31462310c62a10001240002662012311412310162b30080050001fa00023a00400700000000011000038200038a00033800014d00034e00000a00003a0003860002b220914121114122114100002001011d00013201023d01014d01006d0001000001020001de0003902660610010630003922052310452310001fa00413300d1330002d60001660a21410921410002a80000002460612660610001000001022422310002b600a07326206100015a00000000011000038200038a00033800014d00034e00000a00003a0003860002b201023d01014d00010000010200038e2662312462312422310002b600a0730a214100015a00033220506100024c00000000011000038200038a00033800014d00034e00000a00003a0003860002b220914122114101011d00013200012801014d01006d00010000010200038c0002560860610a214109214100019e00024c2052312050610001fa08406100010e0040070000000001100001240001000001020002bc0010730003882012310041330001fa00000000038200014d00034e00004800003a00002000000a00011000033801011d00013200012801023d01014d01006d00010000010200037800037e0003800003840003860002b62521410021630021530860610001ca2460611021110002560001240001de0002bc00038800413300011a,
  0x26611100024425211100012a00012c0002560003aa0003ac00030200038000038400037c00000000014d00811d00003400000a00003a00038600024400012a00012c01011d25211126611100012801014d00014c00033210a14100029a0000000001060001ce00123100213300a1332622310041330001fa00000000039800039e00014d00811d00003401011d00013200012801023d01014d01006d00003a00002000000a20a14121214122214100033a00037820606100216300024812611100e1330041330001fa2262312022310001960120730003a60000000002fc00010600123100000000010000010200039800039e00014d00811d00003401023d01014d01006d0000202050610003a222214100033a00037800024c00000000014d00811d00003401014d00003a00000a00038600024400012a00012c0003a026214100033200024c00000000014d00811d00003400000a00003a00038600024400012a00012c01011d25211126611100013200012801023d01014d00004800215300213310a14124a1410001ce0002c200000000014d00811d00003401014d01011d01006d00004800003a00002000000a00039c00038626606100024425211124a06126206100215300000020a14121214122214120606122606100216300000000014d00010000010200039800011000033801006d01014d00034e00002000038200038a00039620a14121214122214100033a00024c20506120606122606100216300000000011a08406100010e00400700000000038200038a20914121114122114100014d00034e0000a600007a00004800003a00000a,
  0x2661112421112521110003c80168331de8111e28111c081100491300006e00a9130000000003c400003a00006c0003c60003b624623126223100a13304023100413300000025e81126281100a9131c081100491300000000023d00081d1402311c081100431300491300005600a31300006e25623100a9130003b625e81100000009014108814100811d0003be01011d0001320003c001081d0003bc0068330000000000ee0000f000023d00081d0402311c081100483300000000000200001c0000a000023d0002ad00016300014000000000811d0881410901411c28111e281100012a1c081100491300006801011d01041d00012c00607300000a00006d00041d00044d08406118041109844100016300046300451300002200e16300003000e46300006212611111211119a41100a51300000000811d0881410901410003b200006d00023d00081d0840611402310402311c081100016300431300413300483300491300001c00005600003c0000f000006e01011d01023d01081d0001280001320003b80061330068331261111021111121111de8110029130000000001322661112421112521110029130023131de81125e8112562310168330003b60000000003b400010600181100000000014400012400000000811d00003400000a00003a01011d01014d00038626611125211124a14100029a00000000010000031a0041530003ae09014108814100015300000000010000010200039800014d00039a00811d00003400000a00002000003a0000480000ee01006d01011d01014d01023d01081d00012800013200039e0003a40003a8000386,
  0x18041104023100046300451300413300003000e4630000620003d619a41112611111211100a51300000009014108814100811d0003be00012801023d01011d0001320003c001081d01044d01041d01014d01006d0003ca0003ce0003d400012a00012c0003dc22206122244122241122223108406109844118041104023100046300451300413300003000e4630000620003d619a41112611111211100a5130000000003be01081d0003c001011d00013201023d0001280003d401014d0003d81261410003d600413304023100023d22623120623100006c0003da1c081100491300e9131de8111e68110128330003b600000021e8110001c40128330003b60000000003be01081d0003c001011d00013201023d0001280003d400012a00012c0102ad0003d21121110003d600413304023100023d2062312162310000200000a60022b300e16320e2a10001630442a100000000003c00e1330000001c281120223120281100e8330402311c08110048330000000003be00012801023d01011d00013201018d01014d0003d004023100413300003c00e13310a14110e1810021530021c300219300004800007c00004e00018d0001c30041930cc18100000000023d20623100003a00213300000000013200811d0003c026611124211125211124a1410003cc00029a00023d00081d0003c40402311c081100483300491301e83300006e1de81100a9130000000003c02228112222310003c81c081104023100491300483300006e01e83300a9131de81100000009014108814100811d0003be00012801023d01011d0001320003c001081d0003ba0003c2,
  0x41d00081d0840610402311804111c0811000163004433004513004c1300491300002200a1630000c600006200a5130000e000006e00a91324623119a41125a4111de81125e811016433016c130168330003e60001240054330058331814111994111dd811009c130000000003de09014108814100811d0003be00012801023d01011d0001320003c001081d01044d01041d01014d01006d0003e226611124211125211124a1410003e82220612224412224112228112222310840610984411804111c0811040231000163000543004433004c1300491300483300002200a16300008600a5430000c60000e000006e00a91324623119a41125a4110003c61de81101e43301ec130003e601e8330001240054330058331814111994111dd811009c1300000000811d0003be01014d24a14101011d25211124211126611100012801023d00013201081d01044d01041d01018d0003d000029a14023104023100018d00041d00081d0043131804111c081100005600a3130044330045130049132562310000c600006200a51300006e00a91319a41125a44125e81101e4330003e424e1810003e60051130001240054331111811894410091430000000001060018110000000021c300219300007c00004e0001c30041930cc18100000009014108814100811d0003be00012801023d01011d0001320003c001081d01044d01041d01014d01006d0003d400012a00012c0003e00003d81261410003d600413304023100023d20623100000a00002001207300e16320a06100016308406100000000013200811d222061222441222411222231084061098441,
  0x11630050730a106100000000811d08814109014124606124a0610003f800016308406100006d26206100029a00000009014108814100811d0003be01011d01006d0003ee0003f626606125211124606124a0610003f800016308406100006d26206100029a00000000002200a16300000009014108814100811d0003be00012801011d0001320003c001081d0003f20003f40003c20068330003b21c28111de81100023d00041d00081d0402311804111c0811004133004c130003d60000e000ac1312611100000009014108814100811d0003be00012801023d01011d0001320003c001081d01044d01041d01014d01006d0003d400012a00012c0003e00003d812614122606108406100016300002200e16300000009014108814100811d0003be00012801023d01011d0001320003c001081d01044d01041d01014d01006d19a41109a4410003f021a4410003d40003e00984410003d800054312614100008600e54300000009014108814100811d0003be01044d09a44101041d19a4110001280003c20064630003b200003000006d00044d08406109844100046300000009014108814100811d0003be00012801011d0001320003c001081d01041d0003ea0003ec0003c20068330003b21c281100006d00023d00041d00044d00012a08406104023118041109844100012c0041330045130004630003d600006200003000e46312611111211100251319a4110000000003ea0003de09014108814100811d0003be00012801023d01011d0001320003c001081d01041d01014d26611124211125211124a14100012a00012c00025600006d00023d,
  0x413304023100023d00000a0060730003d80003e00000000001321021111c28110003d400691300000009014108814100811d0003be00012801023d01044d01041d01011d01006d00012a00012c0004100003c20003e000000000040c0003be00012801011d0001320003c001081d0003d80029130068331de8110000000003fa00811d00040c0901410881410003be00012801023d01011d0001320003c001081d01006d00411326611124211125211100012a00012c0003fc00040424623100040604023100040a0029131de81125e8110003e60051130001241111410091131c181100583301683301e83321e8110048331c081100000000006c00006e00081d0049131c081100000000811d0003c00041130003c60003e60051130001241111410091131c181100583300040801683301e8332228110048331c08110000001de8111e281100a9131c081100491300000025211124211126611100013200811d0003c000023d20623100005400006c0002560003b80003c80168331de8111e281100a9131c081100491300000009014108814100811d0003be01006d01011d2661112521110003fc24211100012a00012c0003fa00012801023d00013201081d0060070001260003fe08406100016300012000040200413304023100023d00003a00040000213300000000003c00a13300000000003a00006c00a1330003c60041330003e604023126223122223100012400025600507300000000811d00006d00003a00004800006c00213300a1330002200003c60041330002560001c80003e60402310051130002ca262231111141109141000124,
  0x14023104023100431300413300005600a31300040225623120606108406100041e0003c60004082224412224112228110003e60984411804111c0811000124000463004513004c1300483300003000006200a5130000e001e83319a41125a41100016000d83300016401e46301ec131dd81108506100d463009c1319941100000000811d0003be0102ad01023d01011d26611124211125211100041c14023100431300005600a3132162a12562312562a10d62a104023100012a00012c00040c0001280001320003c001081d01018d01014d0041130029131de81125e81121e8110003e61c081100d11300012400483301e8330001600001640091130850611452a10c52a111114111118100018e24a14124e18100018d0003e40000002222310003d000000000041800811d00040c0901410881410003be00012801023d01011d0001320003c001081d01006d00041400041600012a12611100012c0003d600413304023100023d00000a00002000003a00607300e1630001300001632052312012310840612260612090610001f000000000811d00040c0901410881410003be00012801023d01011d0001320003c001081d01044d01041d01006d00040e00041400012a00012c0004161261110003d600413304023100023d00000a00002000003a00607300e1630001300003e020623100016308406122606120a0610120730003da1c081100491300e9131de8111e68110128330003b600000009014108814100811d0003be01011d01081d0003c001023d00012800040c00041400012a00012c00013201044d01041d01006d0004121121110003d6,
  0x1018d01081d01023d00040c00041800041a26611124211125211100042000042404023100023d00004c00007a0004262622310003c62012310003e600911300d11311118111114124e18126218124a14100a19300a1c30041930001c30cc18100000000811d00023d00004c00003a01011d24211100012a00012c25211126611100012801023d0001320102ad01018d0021330021931462310c62a12462310001ce24e18100015220523120123121523122123100d11310d1810012b300000000042009014108814100811d0003be01011d00041a24211100012a00012c01006d2661112521110003fc00041800040c00012801023d0001320003c001081d0102ad01018d01014d0041130041330004020c62a12462312462a10004220029131de81125e8110168330003e600d1130001240001600001640091132050610850612052a12052311452a10c52a111114111118108406114023100018e24a14124e18100018d0003e40000000102ad0041330004022462a101023d2462310c62a114623100012a00012c00040c00012801011d0001320003c001081d01044d01041d0003c60004080003e60168330001240001600001642050610850612052a12052311452a10c52a108406114023100018e00041d00081d1804111c0811004513004613004c1300483300006200a5130000d80000e000d83319a41125a4411dd811016613016c13009c1300d61319944100000009014108814100811d0003be01011d00041a24211100012a00012c01006d2661112521110003fc00041800040c00012801023d0001320003c001081d01044d01041d00041c,
  0x1d600000000012a00012c00012801014d00600700213300012625214100019410914100000024606124a06100207300000000012a0901410881410003be00012c00010a00012804023100023d0002560000ae00007a00004c01023d01018d01014d01011d00042800011026223116223100042e1121110d21812521412521810001660001de0161930163330161c300043420523120123121523122123100133311111109114100022e2111810d118100419300d1c30cc1810001c300000000011000043200010800043000507300513309114108914110d1810011530091930091c31211810041930001c30cc1810000000001101011110412310051330000000452310050050000000402310901410881410003be01023d16223100012a00012c00010a00012800023d0002560000b60000a600005400001401081d01006d00040c0003c00004280003c6000408016833016a3300042c0003c824606124a0612620610003f808406100016300000004023101023d16223126223100012a00012c00010a00012800023d0002560102ad01006d000110205231201231215231221231001073000108001a330050051dd81121d8111c081100491300042a11111100d9130169130001260060070c62a12460612462a100014e0162b32090610890610001d600000000012a00012c00010a00012804023100023d00025601023d2622312012312212312052310010732152311622310102ad01006d00019a0013130160e30162b30163130001260060072460612462a12090610890610001d600000000411308814109014100811d0003be01011d01014d,
  0x10a00012800025601081d01023d01014d01011d0001100881410901410004480002ca08906100044c0003880001630050050840610001080a106100044e00000000012a0901410881410003be00012c00012801081d01023d01014d01011d01006d0003c000010a00042800011004023100023d00000a0000480002560004360004380004460002ca00044800044c0001630840610a106100045008906100107300044e00000001014d01011d11211110a14100215300000001023d01014d0001c80001de0011630004320911410002b624a14100000000000a00043800004800003a00002000044a00215300037c11211100012000000010a14124a1410001200000000001100002ca0050730001240050050002b600010810a14110111100016600515300000001006d04023100023d00000a00043800012a00012c00010a0001280002560000a600003a0000280000140102ad01023d01018d01014d08814109014100043c00043e0060070021330001260d21812521410001c80160e30004402562310022b324e2a10004440004422210612212a108406104c2a10001630000e300012000011c0090e311111104d2a10001940000002050610850610450612052a10c52a108406100d0e304c2a10000e30000000011630010e311111109114104d2a120d2a10001940442a100016300000020523120123122123100107300000014623124623101626320523121523122123100126300000004023100023d0001280102ad01023d00010a08814109014104906120906108906108406100016300043a1462310c62a12462312462a100014e0162b3,
  0x11004506100d1331011111111110004620028331de81125e81101683301691300d8330099131dd8110000000450610850610001280102ad01023d1462310c62a12462312462a11452310c52a10004600042b30cc1810000e300001600d0e300014e0000000000a801e2b300d2b300000000045200413300012a0901410881410003be00012c0001280102ad01023d01018d01014d01006d00040c0003c000042800011000000a0000480004380004500001de00045400045600045820506104506108406100d13300016310111111111100045a20523114523114023100045c0c62a12462a12052a10c52a100018e00000000010a00012a0003be00012c00004800045000016600007a00004c00003c01018d00040200043a0d21812521810011530161c301619310d1812211810091930091c30041930001c30cc1810000000001630003be0000480004500001de01006d00000a00043804506100d13300010a00012a00012c0001660000a600007a00003c0102ad01023d01018d24623125623100040200043a0022b30d218125218100115324e2a10161c310d1812212a11452a10c52a10091c300018e0001c314c2a100000001006d00043801081d01023d00010a0001100003880001240050052462310001080028331011110001c61de81125e8111c08110169131c181100491300d9130000000000a600007a0000140001100890610850610003880001242462312562310002b60004020022b324a14100044a0d218124e2a10911410001630160e30161c304d2a100023e0000000000480004500001de01006d00000a00043800012a00012c,
  0x199411009c130000001091410001a600900500000000041d00006d0003980001021804110044330000c600011d10011100413300003c00081d1c081100483300491300451300040c08406100044d0984410004630000300800710003c000014d0901410002ad00018d00012801081d0102ad01018d01006d00011000010a00046c01613300046a00046e0001080004720004020028330d21812521811de81125e8110168330169130004740050050450610452a124a06124e2a100047000000000011000513300d8331111111dd81100991300000001023d01006d0001102462312460610004300004620003880000000043130102ad01023d00010a0020e30000160000e30cc1810042b30041930000a800004e01e19300022e0022b30091931562312562a110d18114d2a10001b400000001081d01023d00011000010a1011110004322462310028331de81125e8110169131c18110059130000000003be01018d01014d01011d11211110a14110e1810003e400000000006200413300003c00012801041d00040c0003c000010a00011001613300046800038800045800500500010810111120107124a07124607100246319a41125a41101651318141100d51300000000012800010a00003c01613300006201081d01044d01041d0102ad01023d01006d0003c000046424606124a0610028330024331de81125e81119a41125a4410168330165130004660452310452a125623124e2a10022630022b300002a0000a80002630042b30d42a100000000011000d13300d06300016011111109944100951300000000012800010a00003c01613301081d,
  0x4906108906100513300507300048e00413310011100011d0004900001de00000000010a00012800048e00413310011100011d01011d01006d20606122211100048c00000000003c01e13300000000012a00012c00012801014d01011d00010a00000a00004800019400034c01e07300413300407310011108406108806121211100016300215309014120a14100000000012a00012c00012801044d01041d01011d01006d00010a0004820004881804110045130044331001110000c600a43300011d19a41125a44100000a01e43308944118944100515300543300048004906122211100043800000000012801041d00010a00041d00003a0000c400048604906100513301613321a41122241100243300000000041d00004800003a00000a00012a00012c00012801041d01014d01006d00010a24a06100043800a0732224112620610040730161530840610880610051530891412521410003840003f809014100016300000000041d2224110002b600000000010a1805110000620044330000c600a43319a41125a44101e51318944100551300000000010a01615300016600004a00011d00041d0003b01804111001110045130044330000620000c600a43319a41125a44101651318944100551300000000900508914100000000040c0003c001014d00413300040225214100012a00012c01081d01041d00010a1c091100483300a8331de81125e8110169130059131dd81100991300047a09114100451300515318041100016600041d00000000010a180511000062004433004c130000c600a4330000e019a41125a411016513016c13005513,
  0x8814109014100d13314023101a13300048e1462310c62a110e1810004600042b30cc1810001c300007c01a1c300d1c300000001a91301ac1300d913009c131dd81100000001041d18241100012a00012c01044d18a44119a41101011d00013201081d00081d22181121d8110000cc0000f40014530018530124532228111e281101685300000018043104043100040c0003c00001080050050001640004a41c08312218310010730014530004a600000001011d00013200012801081d2668111e681100e8330068330048332268111c081100000000010800500518043104043100040c0003c001041d18241100012a00012c01011d00013200012801081d0001640004a20004a41c081100081d22281100025600000001041d19a41118241101011d00013200012801081d004913004833004c1301e8330000e01de81101a91301ac1300d913009c131dd81100000018043104043100040c0003c001044d18a44101041d19a41118241101011d00013200012801081d0124530000cc00081d1c0811004913004833004c1301e8330000e01de811012913012c1300d913009c131dd81100000001011d00013200012801e07300000c00000000008601a5430000002664411a644100e6330000000051630055430054630001740000000003c000012800025601683300006d00023d00081d0058330840611402311c08111c18111dd81100046200483300983300000000004a00a15300000000012a00012c01014d01006d00010a0004920003b000004a01e15300515308906108914124a06125214100a15300000000012801006d00010a00048a246061,
  0x1a4330004a826606126623126641100d4330002ca19941100025600951300081d0004c01c08111de811004833004913004c1301a8330004740000e011d91101ac13009c1300000000010600513311111100413300038800012a00012c00006201011d00013200012801041d01014d01e51319a41101a5132521411091410004be0003b01805110044330003c00004bc01683300583300000000004a00915301e1530000000000c600012801011d00013201683300413300012a00012c01006d00040c0169130004ba00a4330004a82660610003b61dd81100025600991300081d0049131c081100000000010600010801011d00013200012801006d2460610002ca0004a000025600407300006d00018d00023d08806108406114023100047200000001011d00013200012801041d01023d10211124211118241124241124223101e13300011001e51301e43300043200010800043000513300d43311111119941100951300000022223120623122623101213300043000513300000000491300006801041d18241100451300006219a41100a51300012a00012c01044d18a44101011d00013200012801023d0003c00003e60004b000443304023100023d00000a0004b222223120623122623101207300044000000000023d00683300025626623100044000000001041d18241119a41100006201a51300951300a5130004ac0008110003c001044d18a44101011d0001320001280102ad01023d01018d01014d01006d0404310004aa00483300413300e83300003c2661412660612662312661812111410911410001241452312052310d1181211181,
  0x12a00012c0004be0003b00001280102ad01023d01006d0001080004d400041c14023104023100431300413300005600a31300003c01e1330091330004021562310d62a12562a12162a12460612060611452a10c52a10452a100013c08406100046000018e0042b300018d0cc1810000e300001600d0e301e0e300000001011d00013201018d2521810004d010d18100000011111100014d21214122214120a1410002d60000480121530000000d21812121810004ce0001c30cc18100419300004e01e19300919300000000007c01e1c30091c30000000003c011111100010600010801011d00013200012801081d01023d0004ca10011100413300040c0004c80003d61c28112428112422310168330169130004300058331dd8110019130099131e18110049131c081100000011111100011d12111100016600115300000011111100010600010801011d00013200012801023d01018d00413300003c0003d601e1330091330004ba0004c600043000500926623100047800040225218100000011111101011d00013200012800413300003c01e1330091330003d600010601041d01006d0004c400443318041100041d00000a0000c40002560001660002ca0011532660610004381a24112624110164331a141100543300000001011d0001320001280041330003d611111100010601041d0000c61804310045130000620004c219a41125a41101e43301e51300d4330095131994110000001804310045130000c600413301011d0001320001280003d600003c01e1331111110091330004ba0003c000010601081d01041d01023d01006d00a433,
  0x600000b00165130166330015130056331994110000002620610003b60004402090610000000004f201014d01011d10a1411121110004f00000000000020003be00041d0001380000001021110004960003b00004ee0001221001110003be01018d10e1810004ec0004ea0041930004e60cc1810001c300000010211100011d12211100004800215300000000018d12218100004800215300000000a19300004e0000000004d800012a0001280102ad01018d01014d01011d0004e20001430004280001101011110004e400012611211110a14110e1810060072062a10004e60001c30cc2a100419300a19300004e00000000007c00a1c30000000004e20004e00004da00000001014d01006d08814108806100014d21214100022000004800000001011d0001320001280102ad01023d01014d01006d10914124a14125214100041c0004960003b00004d81402310402310004dc10011100431300413300005600a31300003c01e1330004021562310d62a12562a12562312162a12460612060610890610840610004de08806100000000413300012a00012c01011d0001320001280001430004280001101011110001080091330004301452a10c52a100018e00046000018d0042b30cc1810000e300001600d0e301e0e300000000011d22211100004800215300000000012a00012c01011d0001320102ad01018d0004be0003b00004d80004d610011100011d22211121211100004c0000540023130021930d62a120e18124e18110c18110d1810001c30004ce00000001023d01011d0001220002312221112121110003d000000001011d000132,
  0x2090610001e200000001215300007200000021111120111122111100012600012801011d10211100012a00600700013201023d00011d0001ce11211101018d10e18101014d10a14101041d01006d00000a00004800004c00006000007a0000c40004ee0060730121530121930121c31261411261812664110011530011932091411091410891410001ca0cd18120d18100d1c300050200411310c1811101411081410001c300000001011d11211110211100013200012801041d00013800023121941120523100143300151301643301251319a41100000000011d01011d00013200012800025601081d0004fc0001100004fa1021111121110004fe00806d00881d0003b60001240000f20168330050731de81100013c0001081011111c18110059130000fa01291300000000011d0004fc0004fa00012600012801011d10211100012a00600711211101014d10a14100011000013200025601081d01006d0004ee00000a0000ee00006c0060732460612668110003b60001240168330050731de81100013c0129130001081011111c181100591300000001011d00013200012800025601081d01023d01006d00811d00000a0000540000ee00006c0060730002482421110003b800043800000000011d0001de01011d00013200012800025601081d01023d01014d01006d0001100004320001080004300051330050730004ca00013c10914100806d00000a00002000003a0000480000ee00037e00038000037c00000000011000011d0001de01011d00013200012800043200010800043000513300507311111112111100013c00113300806d145231,
  0x12801011d10211100012a0060070c62a101023d14623100012c00013201006d00010200015a00039800000c0004a000426300e07300002a01e2632460612462a100012400d07300013c0890610850610001080092631412310d52a10004600001400042b30cc2a10d42a10002b300000001014d1261410045130046330044330000620000b201011d00013201023d00012600012810211100012a00600714623101044d00049c0000c6000510004c130000e000491300040c0003c00004a811211101081d01041d00051219a4111a64110002081814111994110004b40004ae1de8110000000000c60000b20102ad00012600012801011d10211100012a0060070c62a101023d14623111211101018d10e18101014d10a14100013201041d01006d00e63301e4332460612462a126641100012400d43318141119941100010800943300013c1452310c52a10004600042b30cc2a10001c300007c01a1c300d1c300000001023d00012600012801011d10211100012a00600714623111211100013201041d01006d10914118944100020819a41100e63301e43324606100d43300012400000000012200219300049600004c0003b000006d00014d1001110041530880610901410004f400000000012211211110211100811d12611100219300049600004c0003b000014d10011100415300042800000001011d11211101014d10a14100050800811d1261110004ee00000001014d10a14101011d10211111211100011d00050600012600012800012a00600700013201023d0001ce01006d22111120111121111100050400806d0011530001d40001cc,
  0x440000c00000a200003400806d00823d0082ad00841d00013c00d1530003b00005420001a20001220001382211112194110014330000000402310001d600044020906100000000011d0005260001220003b000053a00004200053800806d00013c00000000053400053c0000340000420005260003b000000000814d00818d00047800000000006d00052600015a00010200000000d07300000800000000010800500700053200053011951112151100143300053400005c0000c200006d00011d00041d00052600012200013e00d07300000800000001014d01018d12614112618100047800000000013c00047e00806d12614101014d00005c0000420005260003b000000000052e00005c0005260003b000004600d15300000000012a00010a01011d01014d01041d00012800012c10a14100052801251312211100012200052c0003b01001110005260045131804111a24112224110002560050732215112195110014330000c801643300000000d15300052a00000001a1530000740000000000641225110005260003b000d15300007401215300000000011d00012200041d10011118041100451300000000011d00012200023d0404310001fa00010200000000051c00051e00047800d51300005e01011d10211111211100052000000001a5130000d400000000814d12614100005a01014d00000000818d12618100005a01018d00000000011010111100047800010800500700000000012600012801011d10211100012a00600710616100012c0911410994410091630094630095430001740000000002ad00006d0042330102ad000126,
  0x54000054400025400000000010800500700052200053e00010a00012a00053600551300054401014d01041d01044d00012800012600012c10a14112614100600700047e00052c0003b000052600054c00000a0000cc00055200055400055626644100055800054a00107320914120944100055a00055c00056010814118844100451300000000055e09014109844100054300000000415300445311014119844100054300000000d45301a45300000000049e00d54300000000012200013822111121111121941100151300000000052600012801023d0001d800607300107320623100054a00023100000026641100d4130060732264110000000000140102ad0c62a100012a00012c00012801023d01006d00010a0001080050070004a00002562090712210712062312060612062a10090070002311402310402310040730840610880610001d02462a124623100054e00055000018e15523114d2a10012b30000000cd2a100d0050000000102ad0c62a10001280001ac0042b320d2b10cc2a10010e30000e301e0e30000000005260102ad00012a0001280001260060070c62a101014d10a14100012c01006d00010a00823d0082ad00841d0001e80005460005481402310402310040730001d400900700054a00015e0010730002562060612062a10001f408406115523114d2a10012b300d0050001ac0001880042b30000e30cc2a100000022111122141110011118041100451300000000823d00806d00012801023d2062310002560004400001d42090610001e200000001023d0002310001da206231000000000108000540000006000012,
  0x3b000010000010200006d00044d00011a00443300413319844111015100051300000000010600010800500500012801011d00013210211100058201044d0a644101006d0a606108a06108606101041d18241101023d1422310102ad0001000001020005840005860001fa00011a00400500023d2022312090610a20610442a100058a00823d0082ad21523120d2a10012630012b30001b20001520d62a100000000023d01011d0001320102ad00006000003a0065130001302662a121523120d2a10012630012b30001b20001520d62a100000000818d0e618126618100009c0069830000001824110003b000010000443300413311015100051319844119841100044d2194412024110014330000c801643300000000010000010222111122106122144100011a00443319844100413300051311011100000000038800058000000001e13300004000000000d4330000ca01e43300000000010600010800500500013c00010000010200019c00d07322106100015a00000001014d01011d00012a00012c00057811211110a14112614100052c00047e00000001011d00013200056a00013c00d15300057600000001e1530000740000000001220005582221110000d201251300000020623122223100019600000000d15300007201e15300000000056c20907122107100106300010000010200053a00015a0002560001f000000001e07300001000000001011d00013201006d00806d26606100004a00e15300000000012204023110011100413300000000010800500700052200053e00056401011d102111112111000562000000000108,
  0x12801041d0005a200057e00059419944119941100844d2424110000c600e4330000000003b000010000010600010800500500059200d11300056400012801011d0001320050070005960005a010211100058200413311015100051301041d00443300058e1984112024110001de00513300059800844d0000600000c400651301643324241121941122141100143300000001011d00013201044d01014d00012a00012c00059c00059e00d15300057600007411211110a14101a15300000000900508944100000000013200844d00004a00059a11211110a14100a15300000000844d00004a00057600e15300d15324a44100047e00a1532521410000000001000044330003b000413311015100051319844101011d00013200012801041d22144100058600000000010600010800500500059200d11300056401011d00013200012801044d01041d01023d01014d01006d0050070003b000010000010200059000057a10211118241100057800058208606108a0610921410a60610a644100013c19944100059400058c00058e0051330051630001de00019e2022312224410001fa00443300413319844111015100051300000001011d0001320001280094330000ca01e4330000000003b00001000041130001131101510000000001060001080050050050070003b000010000010200056401006d01011d01014d01023d01041d01044d00012800013200057a10211118241100057808606108a0610921410a606100013c00057e00058200058c00513300516300058e0001de00019e2022312224410001fa004433004133198441110151000513,
  0x1041d18241101023d0003b00001000001022424112422311994111a14112212310005940001fa00443300413319841111015100051300000001041d18241101011d00013200012801023d0001060001080050050050070005aa0005ac0003b00001000001022024112022312025110001fa00413311015100051319841100443300057e0005940000c61994110002fa24241100000001041d18241101011d1021110001320001280001060001080050050050070005aa0005ac0001de00058e00057e0005940000c619941100643324241100000000811d00053c0000000001060001080050050050070005920003b000010000010200d11300056401006d01011d01023d0102ad01041d0001320005960005a01021111422311824110005a40001fa00011a0040050442a100023d2022310001de0051330005a800806d00823d0082ad00013c20906122106121523120d2a10005700012630012b308606108a0610a20610001b20001520d62a100000000010600010800500500010000010200059200d11300056401041d0003b00050070005960005a01824110005a40001fa00023d01011d10211101023d2022310001de00513301081d1c28110001320001280000600000c40000ee00006c0000de0065130164330168330169130001502424112428112422312212310014330018332194111994111dd81121d81100d91300dc130005a6198411000513000c131101111dc8110049130000000003b0000100004513004c131101511dc8110009130000000003b000010600010800500500500700059200d1130005640005960005a001011d000132,
  0x2428110005820005b00005b40005ae0164330011330054331994111a141100059400058e0000ee00006c0000de0168330169130001500058331dd8111e1811009913009c130005a6198411000513000c131101111dc8110049130000000003b00001060001080050050050070005aa0005ac00004201011d00013200012801041d0005c21021111824110005820005b00005b40064330000000005ac00004201011d00013201014d00004a00012a00012c00e15300053e11211110a1410004960000000003b00001060001080050050050070005aa0005ac00004201011d00013200012801014d01006d00004a0005b800012a00012c00056e00057c0005bc0005be00e15300053e11211110a1410004960000000005ac0005bc00004201018d01014d01006d00004a26606124a06100a15325214125218100047800000000004200012a00012c01011d00013201006d00004a0005ba00e15300056a25211124a06100049600000000004201014d01011d12611111211110a1410004960000000001060001080050050050070005aa0005ac01011d01041d0001280001321021111824110005b62421110003d60005b00005b400643300000001041d18241101011d10211100013200012801023d0001060001080050050050070005aa0005ac0003b00001000001021111110005820005b00005ae0011330005b40064332424112422310005b222141122123100057e0001fa0044330041331984111101510005130000000000c40000c600058e0000000005aa11111100010600010800500501011d1021110001280001320005820005b00005ae001133,
  0x1041d18241100643300818d10211100e51300006600841d00d5131994110095130d118100059401006d00007400e15308a06108606100058201018d00814d0001000001022111412111810005d400006d0002ad00041d00011a0001420041330001e60002a400d0e300001a21119101a0e30000900ce18100619300000000806d00057c0001060001080050050005ce0005d00003b000500700053c00013c00d15300004600012801011d00013200058200881d00823d0001000001020000c80000f200143300016222181122123122106100015c0001fa0041330001a811015100000000006200005a01011d01041d00013210211118241100e5130000000001060005920003b000811d00d11300911300006200005a11114101011d01041d0005ca0001320005cc10211118241100e5130000000001060001080050050050070005920003b00005aa0005ac00004201011d01041d0001280001320005c80091131111410005ca0005cc1021111824110003d60005b00005b400643300000000004201011d00013200004a00012a0005ba00012c00e15300000000004201014d01011d26611124211125211124a1410004960000000005c00003b00001060001080050050050070005aa0005ac00004201011d00013200012801006d0001000001020005c40005c600012a0005be00012c00013c00507300056c00053a00015a00000a00025620606122206120a0610120730000000005c40005aa1111110005c00003b00001060001080050050050070005ac00004201011d00013200012801081d01041d0005920001001021111824111c2811242411,
  0x13c00d15300000000012a00010a00004600057600012c00000000005a00004a00012c00e15300000000010a00009001e1930ce1810d218101a1930000000005ce0005d00001060001080050050050070003b00001000001020005d200806d00818d00841d00053c00013c00d15300004600007401006d01011d01014d01018d01023d01041d00012800013210211118241100e15300058200e51308a06109214100006600d5131994110095130005940d11810005d82024112022310001420001fa0041331101511081510005dc2111810002a410c1812111910001c300009001e19300d1c300009801a1c30ce1810000000003b010815111015100014300818d0d118100d15300004601014d09214101006d08a06108606101011d00013201018d00814d0001000050730050e30051930005da0002720a20612221810001a80000000003b011015100006d00018d0002ad10c1810001e600019300001a00009001a0e301e1930ce1810000000005ce0005d200818d0003b00005d000010600010800500500500700053c00806d00013c00d15300004601011d00013210211101041d18241100e51300006600841d00d5131994110095130d118100059401006d00007400e15308a06108606100012800058201018d0001000001020005d60051330050e30051930001de00006d00018d0002ad00041d00011a0001420041330001e611015110c18100001a00019301a0e30000900ce1810061930000000003b00005ce0005d00001060001080050050050070005d200053c00806d00013c00d15300004601011d00013201081d1c2811000128006833,
  0x25214124a14100060410d1810001a401023d2422310001000001020004be0090090006060041330001fa00023d2022310001de00025600113300507322123100000000005a01011d00013201044d0003b011015110815111851100060000000000005a01081d2428111c281101041d18241101011d00013200012801044d01023d01018d01006d0003b00001000001020005fe0006020041331081511185110006001101510000002422310001fa00011a00023d2022310000ee0002ae0002560168330004f60000000005430004530005fa0000ce25a44101e45300059e00d45300000000005a01044d01018d01006d0003b000010000010209a4410005f80005fa0041331101511081511185110005430000000005d00005ac00005a01014d01018d0005f601011d00013201044d01006d1111110003b00001000001020004781091412521810004be08a06109a4410005f80041331081511185110005fa11015100054300000000008600a54300000008a0612521810001fa00011a00023d0a20610002ae00000026614126618100047800000000010600010800012a0005ea0005ac11111100005a01011d01014d01018d00012c0005f226614126618100047800000000010a0005f00004be10914125214124a14100049600000011211110a1410004960000000005ce0005d00001060001080050050050070003b00005de0005ec0000000005e60005ea0005ac00005a01011d01014d00053411211110a1410004960000000005e800005a00004600806d00d15300013c00000000057a0005a000000000012a00010a0005e200806d00053c0005e4,
  0x57c0002a421118121119100009001619310c1810001a80ce1810001c30a20610021c300d1c300007e00000001041d18241101011d10211100013200012801023d00010600010800500500023d2022310001de0051332212310014330000c801643300000001006d08a06108606101023d14223101011d1021110102ad0001060001080050050001fa00011a0040050442a100023d2022310a20610001de00513320906122123121523120d2a10012630012b30001b20001520d62a100000000060c0003b00001060001080050050050070005ce0005d00005ee0005f400010000010200005a01006d01011d01014d01044d00012800013210211100058200060e00057600d15300013c00047e00900508944124a06125214125a4410005fa0006100041330001fa00011a00023d26206100028600000011015110815111851100054300000000005a01044d01014d01006d0003b000010000010208a06109214109a44100060a0005fa0041331101511081511185110005430000000003b00001060001080050050050070005ce0005d00005ee0005f40001000001020005ac00005a01006d01011d01014d01018d01044d0001280001321021110005820005f60005fc25214124a14100060809a4410005fa00060a0041331101511081511185110005430000000860610001fa00011a00023d0a20610000200021630000000005ce0005d00001120001060001080050050050070005ee0003b00005f40005ac00005a00012801011d00013210211100058201041d24241111111100006218241101e51300951319941101014d01018d0005f60005fc,
  0x1011d00013201006d00057608606108a0610006200051330005dc0001de0000000d11810003b011015100006d00018d0002ad10c1810001e600019300022e00d0e30005da0000000000d401e51300000000060c0003b00001060001080050050050070005ce0005d00005ee0005f400010000010200061200806d00823d0082ad00844d00013c00d15300004601006d01011d01014d01018d01044d00012800013210211100058200057608606108a06109214109a44100061400413311015100061000013300a54300008a00d54318944100900700055000061a00006d00018d0002ad10c1810001e600019300d0e300d1930005da0000000006120082ad00010600010800500500806d00013c00500700844d0003b00005ce0005d000060c00d15300004600012801011d0001320005ee0005f410211100058200010000010200823d00057600061400413300061001014d09214101044d09a44101006d08a06100a54300008a00d54318944100900700055000841d19941100954311015110815100014300013308606101018d00818d0006180005dc00057c0002a42111812111910000900001a801e1932210610ce1810001ba0001aa0000000006120082ad00010600010800500500806d00013c00500700844d0003b00005ce0005d000060c00d15300004600012801011d0001320005ee0005f410211100058200010000010200823d00057600061400413300061001014d09214101044d09a44101006d08a06100a54300008a00d54318944100900700055000841d19941100954311015110815100014300013301018d00818d0001de005133,
  0x54332662310004400000000003b000059200d11300062800062c0005e400024601041d00010a0000d401e51319a41100052001014d00012a0005e225214108914109114101018d2521810d218101044d18a44100012c01023d1101511081511185110004530000ce00a45326623100062e10c1810001930001c30005e00004ce00d1930cd18100000000012801018d00018d21218100014c0001de00116300043222118100000000062a18141100d51300005e01023d01041d18241100223100061e00000000841d00005a0005d201041d2424110000000003b00001000001020001060001080050050050070005ce0005d00005ee0005f400060c00061c00062400005a01006d01011d01014d01018d01023d0102ad01041d0001282660610001321021112661812422312662a118241124241100013c00058200057800061e08606108a06109214100061400d51300413319941111015110815100951300013300062000004c00007a00062610c1812111810051330051630001de00019e2221810000000d11810001930001c300022e01e19300d1c30ce18101a1c300000000060c0003b00001060001080050050050070005ce0005d00005ee0005f400010000010200806d00818d00823d0082ad00841d00013c00d15300004601006d01011d01014d01018d01041d00012800013210211118241100058200057608a06109214100061400413311015110815100013300061e00d5131994110095130d11810006220002a421118121119100009010c18101e1930001c30ce18100d1c300009801a1c300000000818d0003b000d15300004601018d,
  0x10c18100063c00049324e2a10000d000a49300000004123101023d01006d0001fa00011a00023d20123100002e0051330001de20623122223120a06100246300000000062800062c00012a00012c00012801041d01023d01018d0003b000059200d1130005e400024600010a00010000010200d5130000d401e51319a4110005200d218100063800806d00814d00818d00823d0082ad00012408906109114114123100062e00058200063a00063c0041330001fa2012310051330056130001de0000da22223121623101261300000000012a00012c01018d0003b011015110815110c1810001930001c30005e000d1930cd2a10091c300009801e1c300000000012a00012c00012801018d0003b000010000010200006d0002ad00011a00413311015110c1810001330001930001e60005e000d1930cd2a10090e300001a01e0e300000000062800062c00d51301041d00010a0000d401e51319a41100052001044d18a44101023d01014d0003b000059200d1130005e400024600012a0001000001020005e225214109114108914100063000063404123126623124623100063600006d00015a00000c00a07300000001023d00062804123124623126623100012a00012c00012801006d00010000010200000a0002b600039200a07300015a06106122206100116300014c00000000012a00012c00012801023d01006d0006280003b000059200d1130005e400024608107100010a0001000001020005820041330001fa00011a00023d0000c400000a00063200014c0001de0011630051330a1061000440000392000000206231222231012433002433,
  0x1fa00011a2022312062312222312162310a106120a06100012a0005720001b200012c00062e0012630d01810d52a10041930051930005e000000000841d18141100823d00806d00012400814d00059200d1130003b000004600024608107108906109114100065000065200030600513300058e00003800000000823d00806d00012400841d1814110006501412310082ad0005920003b00001000004402014110001420001461442310001580001400005130000a409015111011100d2b30043430d52a10000800093430000000000c200d43300000000062800064c00005a00005e00841d00d5131814110000000003b000059200d11300062800062c0005e400024600012a00010a00010000010201014d01023d01041d01044d00012800012c00063e18141100841d0000620005e225a41126641100020a25214109114108914100011c0006422462312562310006440006480001fa00416309015108815100039800016300006d1442310000b000a63300064a0046331985110000000004530005430000ce00a45318a44124a44100064609944100000024623100023d2622310000c400243300000000008600954301e5430000000003b000010a00012a0005e21081511185110006100004530000860000ce00a45318a44124a44101e5430994410095430000000003b000059200d11300062800062c0005e400024600010a00012a00063e18141100841d0005e201014d01041d00006225a41100020a25214108914109114101018d2521810d218126641100012c0001280102ad00010000010204123100062e000582000640004133118511,
  0x21218122218101251300000000823d00806d00012400059200d11300062800064e00065401011d00013200012800058200881d1c181100841d18141100814d00058e00065e00066009114100065c0890610000000059130000fa0058330000f2005c130000fe0051330001de01011d00013201081d01041d01014d01006d0003b000010000d1530005700005e408606108a0610921410824511824111c281100516300545300019e00015401e91300013a2028110a20610005a60001361984111dc811000c130000000003b00001000001022012312014110001fa00014200413300015811015100051300000000823d00806d00012400059200d11300062800064e00065401011d00013200012800058200844d00841d0003b000010008107100065a20141120113100058400014200038c00015811015100051300000000064e00823d00806d00012400059200d11300062800065401011d00013200012800058200058e01041d01018d00841d1814110082ad00818d0001000001020051330054330055130001de0000d20006560005130006580001fa00443300413319841120241122241121a41100012a01251300012c0d218100062e00063c0000000000c800062800064e0006540001de01041d01023d01018d0082ad00823d00818d00059200d11300010020223120623122223100012a00057201243300012c0d218100062e21a41100063c19841100451300000000062800064e00065400823d00806d0001240051330001de00059200d11301011d00013200012800058201023d01018d01006d0082ad00818d000100000102110111004133,
  0x12a00012c01011d00013200012801044d01041d01023d01018d00062800067200067000067625218121218122118100014c00116300000000067400231300251325623125a41100065e00000026641126623100065e00000001018d01014d09114121118125214126614124a1410002ae00000000066e25218121218122118100014c00116300000000066c22118120d1810011630011c30001c820e1810021930121c326641126623118a44118141104123100057e00000024e18126618100219300000000022c2221810161c300000000064e00059200d1130006280003b000010000010200806d00814d00818d00823d0082ad00841d00844d00012418141100065401011d01018d0102ad01041d01044d00012800013200058200066200d43300057e0000ca18241119a41118a44100012a0005e401a43300012c0002460c62a10890610911410994410006660006642012310001fa00413300063c00062e2211810011630015430001c80000e801254322218100000000806d0003b000059200d11300062800064e00065401041d00823d00012400841d18141100012801011d00013200066200057e1824110005e40002460890610102ad00d4330000ca19a41101a4330c62a10005820082ad00018d00063a00000000062800841d18141100551300823d00806d00012400513300814d0003b000059200d11300064e00065401041d00012801011d00013200066200057e1824110005e40002460911410890610102ad00d4330000ca19a41101a4330c62a100058201018d0082ad0001000006560001de0000d200051305843100413300063c,
  0x68a0001340065130001fa0002fa00413300000018241124241124223118141104123100065e00057e0000000006680000a60003b000004201011d0001320001280102ad01023d00004a00059200d11300062800010000010200012a0005e400012c00024600e15300067e09114100011c0006862462a124e2a12562a12662a100a2b30022b300067c2622a10001fa00014000413300021e0000000003b000059200d1130006280005e400024600066800004201011d00013200004a00012a00012c00e15300067e09114100064e00006000004c00005400007a00067a0005b400012801023d01018d01006d0001000001020006800006840d218100063c0041330001fa00011a0040052012310442a12662310002b62212a120a06100116300014c00000001011d00013200012801041d01023d00067600068200231300251325623119a41125a41104123100057e18141100000001011d00013200012801041d0102ad01023d00010000010226641126623118141104123120123100057e00d4330001fa19a41100413301243300063c0c62a10000000003b000059200d1130005e400024600004201011d00013200004a00012a00012c00e15300067e09114100012801044d01041d01023d01018d01014d00010000010200067c0001fa00413311015110815110c1810001930001c30005e000d1930cd2a100023000063c0ce1810d21810004ea01a1c326641126623100067418a44118141104123100057e00000000004201014d25214126614124a14100049600000026223120123100000000012a00012c01018d0006780e218100066a000000,
  0x11630094630a14410044631984410000000003b000004201011d00013200012801023d01014d0006280001000001020005820003d60412312662312462312422310004020005e400067e09214100024609114108914100011c00069c00069e00011a0003980041630000000003b000004201023d00062804123124223100067e08914109114101006d00006d00063624a06100069a00000010413100021e00000000012801006d20a0610a106100014c0011630000000003b000066800004201011d00013200012801041d01023d00004a00064e00059200d1130006280001000001020005b400069400069600e15300068e00012c00058e00012a00006000003a0061330001340002fa0001fa0041330000000003b000004201011d00013200012801041d01023d00068a0005e400067e00024608914100000000064e0006680005b40003b000004201011d00013200012801041d0102ad01023d01018d00062800010000068c00018d00023d0002ad00058e00052400413311015110815110c1810001330001930001c300014000007c0000a800068e00068a00069000069200063a0ce1810d21810004ea0000002462a124e2a12562a100a2b30000000003b000059200d11300004201023d01041d00012801011d0001320005b400068e00068a0005e400024600067e0911410102ad2662a100068200068000000000004201011d00013200012801041d00004a00e15300e43300012c18241100012a00000000064e0006680005b40003b000004201011d00013200012801041d01023d00004a00062800010000010200006000003a000688182411,
  0x63c1984110d62a100461301a61300000019a41121a41101e4331984110044330000000003b000059200d11300062800066800004201011d00013200057600024600004a00e1530006a000069800012801023d0001000001020001fa00011a00023d00069e00003a0051330161330005720000000003b000059200d11300062800066800004201011d00013200057600024600004a00e1530006a00006980102ad01023d01018d01006d0001000001020d21812521810006a60051330006aa00006d0040630000140000a600000a0001de0001fa00400520a0612060612220612162310442a100207320e2a12660612662310122b30120e30a10611412310010e30052b30cd18100000000059200d1130006680006a00006980003b000004201018d0d21810006a600513300012800011c00062801011d00013200057600024600004a00e15301044d0102ad00064e00010000010200015a00011a00000c00413311015100021e0005130006a80001de21218100063c2462a12662a100a07324a4410006a40000000003b00000420102ad00010000018d00023d0002ad00063c0001402662a10000a80006920000000006680003b000004200012800011c00059200d11300062801011d00013200057600024600004a00e1530006a001044d0102ad01023d00064e00010000010204123100069e26623124623100015a00011a00000c00413300a07311015100021e24a4410005130006a400018d00023d0002ad00063c0001400000a800069200000009944118a44100002e0006a220a44119844100446301e46300946300000009944100014c016463,
  0x2460006bc00067e0006be09114100000000062800064e0003b000066800004200059200d1130006a00005b400069801011d00013200004a00e1530006bc0005760002460001280102ad01018d01006d0001000001020006ba09015108815100039800013300800500006d00069e00400900003a00000a00513300413301613320a0612060612220610001960020730d21812121812662a100063c00000001011d00013200012801081d01041d01023d0003b00001000001021824111c28112424112422312428111814110412311c181100543300057e005c1300591301643300058e0000fe0001540000fa01e9132024112028112022310005a60001fa1984110041330005131101510000000006680003b000004200012800011c01011d00013200004a00e15300059200d1130006a001044d01041d0102ad01023d01018d00064e00062800010000012a0006ac0006ae00413300021e0006b800023d0002ad00058e0006a80001400ce1810001e40d62a10c62a10000a800a2b300600726641126623100a00718141104123118a44100057e00000000064e0003b000059200d1130006680006a00001000006ac0006ae00413311015100051300004200012800011c00021e00062801011d00013200057600024600004a00e1530006980005b401044d0000600000d60006b40006360004960051330006b60001de00000000513301023d0006b200057214423100000024a4410006a400000001011d00013200012801041d0102ad01023d01018d0001002664112662312662a11814111412310055130054330056130006b0012513222181222411,
  0x2622a10000000001000001020006280006ca0006c410111100811d0003b00000420006cc0005bc01011d0005cc2661112521110004960005ca1091411111410006ce00012a00012c00012801023d00059200023d00423300014c1442a10011630006d000042600067c00000000811d00023d0000a601011d0001320001280102ad01023d0004fc2622a11622310e22a10e12a10612a11612a10162b30052b300000000012a00012c01011d00013200012801023d0001fa00011a00023d00041c00069a00025600014c0011630610612210610050730000000003b000811d00004201011d00013200012801041d01023d0001000001022421111824110005d20003d60005b40064332025112022310002fa0001fa0041330000000003b000010000010200011000141100123100811d00004201011d01023d01041d0001280001320006c824211100062a1824110003d60005b40064332025112021310002fa00036a0000000003b000011000811d00004201041d01023d01011d0001000001020005cc26611125211125a4112462310006480004020001fa0041330002c60006c600006200a5130000000005b400058e00a4330000000006280005920003b000d11300064e00066800004200004a01011d0001320006a00005b40006980006c200012a0005e400012c00024600e1530006c000067e08914100000001011d00013200012801041d01023d0001000001021824110006bc0064332025112022310002fa0001fa00413300000000059200d1130006680006a000069800064e0005b40003b000004201011d00013200004a00062800057600e153,
  0x6e000413300416300040200039824623120606100006d00069a04123100025600014c0050730011632210610000000006280006ca0006c40003b010111100811d0006cc0005cc0005ca11114110914100004201011d25211126611101018d0006de10c18100018d00004c0006dc22218120e1810021930000000003b010815111015100004200012a00012c01018d0001930001c30004ea0ce18124e1810004ce10d1810000000003b01081511101510001000001020006280006ca0006c410111100811d0000420006cc0005bc01011d0005cc2661112521110004960005ca1091411111410006ce01044d18a44100012a00012c0001320001280000cc00025600014c0164530011630006d80004fc0006da00507300069a0006d60003980000000006280006ca0006c410111100811d0000c40000600003b01081511101510001000001020000420006cc0005bc01011d0005cc2661112521110004960005ca1091411111410006ce00012a00012c00012801044d01041d01023d0412310610612462310003980002c80006d61814110054530000000006280006ca0006c40003b010111100811d0006cc0005cc0005ca11114110914100004200012800012a00012c00014c00116301011d0001320002560000a600002800003a00011c00021e0006d21442311081511101510001000001020005bc2661112521110004960006ce01044d0102ad01023d22106100015a0003980042630006d600d07304123124623100213300022a0006d40162630001400092630006920552a100000024a44118a4410006b40994410005430006460000002212a1,
  0x30601011d00013200012801081d01023d01014d01006d00814d00004800002000003a0000ee00000a00038400037e00038000037c0000000003b00006e200004201011d1021110005ba00062801014d10a14100004a11211101a15300024609944108107104123118141110111100011000012600012800012a00600701018d10e18101044d0102ad01006d00010000010200001400002e00004c00007a0000840000c40000ee00006c0000de0006e82060612062a10003980006ea0006ee0c42a10cc2a100400700c0050080071884412224410a144100026c00021a0000000041c30041930006ec01a1930cd18100d19300000001a1c30091c30000000041630044630045430005180000000006280810710102ad0006e200012600012801011d10211100012a0060070c62a101023d1462311c181114123104123101018d10e18101014d10a14111211100013201081d01041d00010000010200015200014e0006e40003980006e60059130003b6005433005c130052b30168330164330cd1811de81119a4110090e30010e301291301ac1301a9130002020040e30e12a11a24111e28110002040c42a10001420000000006281412310412310006e200010020123100021a00023a00023e0010e301a1c30a11c10000000006281412310412310003b00001000040630a10610881510010e30000630cd1810052b320123100023a0000000006280003b00001000001020006ca0006c410111100811d00004201006d01011d01023d0001280001320006cc00012a0005bc0005cc00012c2661112521110005ca00049610914111114100011c0006ce,
  0x13200003a00000a00038600012801041d01023d0006f600012a00012c00025600070a1221111a24112622311622312624110004f800000000011d00003401011d00013200012800070800003a00000a0003860006f600012a00012c0002560007020006fa01023d01014d0000480005002662310004480004500890610a106100044e00000000011d00003400003a00000a00038601011d24211100070600012a00012c00000000011d00003400000a00003a00038601011d2621110004fc00000000013218241110211124241101651300055800000000011d00003400000a00003a00038601006d2620610006f800000000011d20111100030601023d01014d0001100006f210111100004800003a00000a0003860006f600012a00012c0002ce0051530891410911410a11410011630001c800033200045000050026623100000000011d00811d00003401006d01011d20a0612021112121112261110004dc00000000011d0006f400011010111120111100030601006d01011d01014d01018d0001280001320006fa00806d00823d0082ad0002ca0004320c52a10002560001de0051930921410a206110211110e18100008e01219300000000011d20111100030601011d00013200012801006d00011000003a00000a0003860006f600012a00012c0002560002ca0006f826206100000000011d00030600012a00012c01023d01006d00050026623100043800000000030601023d01011d1021112422310001de00043200000000011d00811d00039e00003400003a00000a20506101011d0003862621112421110004fc00012a00012c000000,
  0x11530000000001220006fe00011d0001380000340000ee00000a01006d01011d01023d01041d01081d20a06120606122206120211121211121a41121e8110004dc0001c40120730128332262312264112260610003b600057420111100000000012200011d00023100071600806d00811d00814d00818d00823d00841d00071a0001da20111100055800005c00000000011000012400011d00030601006d01011d01014d01018d00012800013200071800010800013c00507300025600012c08606108a0610921410a206100012a00019e10211100516311111112111110914110d18100025c00000000011d00030601011d00013200012801041d0001101011110004321814110001de0055130054331221111021111121110000d20125130000c801643319a41100000000012200011d00003400006000003a00002800000a01006d01011d01023d01041d00012800038600013200071000071220111122111100070400012a00012c00025600071420506120906100107300000026606126206100043800000000011d26211126611124211125211100029a00043800213308a06120906100043e00000000012200011d00003401011d00013200012800013800070800011000070c00010800070e00012a00070200012c0002560002ca00500500507300013c00000000012200070800011000010800011d00003401011d00013200003a00000a00038600012801041d01023d0000c40000600001381824111021112424112422310165130164330001de0004300054330051331994111a141111111100151300000000070800011d00003401011d,
  0x1011d01041d00000a00003a00038600070400012a00012c22111121111100072e20523100050a0011330001de00000000012220111100011d00006000003401011d01041d00000a00003a00038600070400013201023d00004826623100064800045019a41125a41101651300055800000000013200011d26211126611124211125211100029a00291300213300251318a44125e81114623124623125a41101663320181122181120523121523121941100163300000000012200011d00003401011d00013200000a00003a00038600012801023d01014d00013800070800011000072800010800070e00012a00012c0002560007260006f80005000002ca26623100500500044800013c00000000070800011000011d00003401011d00013200000a00003a0003860001280006f600012a00012c0002560007260006f80007240002ca00416300070011014100000000070800011d00003400000a00003a00038601041d01023d01011d1221111a24112622311622312624110004f800000000011d00003401011d00013200012800012a00012c00025600070800011000000a00003a00038601081d01023d01014d01006d0000ee00050026623100044800044c00000000012200011d00023100081100051100012e00011a0442a100071c0006fe00011000071e00806d00814d00818d00823d0082ad00012400072022106120506120906120111121523120d2a100051a0005640012e30000be0001480000000006fe00011000011d00030601006d01011d01023d20a061222061202111212111000572000506005133000432111111121111109141,
  0x11d00072200073600073a00806d00811d00814d00818d00823d0082ad00841d00011000012400073c20111121111122111120523121941100055800113300051a00005c01011d01023d00061621211100057200000000011000012400011d00030600072001011d01018d01023d0102ad00012820211121211122211100057200012a00513300043200012c11111112111100051a10d1810002ca0850710c52a100119300008e0121930ce18120e2a10001880001e600000000012200011d00023100081100013800003400006000003a0000c40000ee01011d01023d01041d01081d20211121211122211120623121a4110004d80001c40125130124332264112261110003e600073820111100057400000022623100011d0005720004320001080004300004b600543311111112111119941100151300000000072200012200011d00023100081100012e00071c00039800073200806d00811d00814d00818d00823d0082ad00841d0007340001da20111100005c00055800000000011000012400011d00030600071801006d01011d01014d01018d0102ad00012800010800013200013c00507300025600012c08606108a06109214100012a1021110001de00513311111112111100051a10914110d1810c52a100119300025c0050e300008e0161930000180ce1810e22a101a0e30001e600000000012200011d00013800003400006000003a0000b000006c00000a01011d01023d01041d01044d01081d00012800038600013200072a00072c2011110007301221111a241126241101651300055800000000012200011d000034201111000060,
  0x12801081d01023d1c28111021112428112422310006f60168330169130001de0001080004300051330058331111111dd8110019130099131e18110049131c081100000010011100040c01011d00013200012801081d01023d0003c000074c00006d00023d00041d00081d0005260480610840610005681804111c081100006200415300407300003c00443300491300000c0003860000c60004b826611125211100012a0005bc00a13300a91300012c2462311de81125e8110160730003b601683300000000040c01011d00013200012801081d01023d01006d0003c000003a00000a00038626611124211125211100012a00012c0002560004fc0004080168330003c80005bc2620610041530840610000000004ca10914100000000011d01011d00013200012800012a00012c00025600011001023d01014d0006f80005000002ca26623100500500044800013c00000001011d00013200012801041d01023d01014d01006d1422311824111021112424112422310004f800056c08606108a06109214100025a0a214100216300000000011000011d01011d00013200012801006d00074200012a00071400012c0002560002ca00500500507300013c00000000011d01011d00013200012801041d01023d01014d01006d1422311824111021112424112422310004f800025608606108a0610921410a206100025a00216300000000011d00000a00003a00038600070800011001011d00013200012801006d0006f600070000012a0006fc00012c0480610840610002560040730002ca26606124606124a06100a073000000000122000138000231,
  0x21c0005ba0000002050612210612090610010e300000001023d00042600067c00000001011d24211100012a00012c2521112661110102ad01018d0041132621111101411101810003b200045000213300066c21114122114120914120d1810c62a10011c30161c300000000005a00003400000400053a00000000000c00004a00013224623126623100a0730005f024a06100044a0161530002460000000002ca00500500507300013c00000000000a00013224623126623100a0730005f024a06100044a00057000000010111101011d00013200012800012a00012c00025600011001081d01023d01006d00075a0004a82662312660611c18110003b600043200591301683300034c1de81111211101291300000000045000046e0001de00000001011d00013200012800012a00012c00025600011001014d01006d0040630007140881410007540006f20002ce1221410003320001de00030000000001011d00013200012800012a00012c0002560001100102ad01023d01006d0402310440610442a10007140002ca00075426223116223100014a2622a10e22a10412311412310001520050730052b30a10610890610cd2a10010e300000010111101011d00013200012800012a00012c00025600011001018d01014d0007520004320412310001de00507311211110a14110e1810004501261410a106108914109114100066c0121930121c30011c30051930cd18100000001011d00013200012800012a00012c0002560001100002ca01023d01014d2662310002b600044800045024a1410a106100044e08914100000000011001011d000132,
  0x22123100113300143311111119941121941100d51318041100451300000010011100011000076400000a00003a00038600006c0000c400008400002e00001400004801011d00013200012801044d01041d0102ad01023d01014d01006d0003c010111100077200012a00077404023100056800077604123114123100d13300034c00012611211110a1410060071462310c62a12460612462a100014e00015200023a00076a0840610041530005f000067e00052c2664112664410891410850610001580006ea18043100000000012a01011d00013200012801081d01023d2462312662310060070001c60001261c081100483300491300a8331de81125e8110169131c181100d91300000001011d00013201081d01023d20123100067c2462312662310004500001c60028331c08111de81125e8110049130169131c181100d91300000018241124241124223101643318141100015804123100d43300000000011000038601011d00013200012801014d01006d00411320111121111122111111014100076e00012a00012c0002ce00024026614100038400038025214100215300000000010801011d00013200012801041d01023d1824111021112424112422310164330165130001de00043000151300113319941121941120523100d43318041104023100443300000010011100076400000a00003a00038601011d24211100012a00012c2521112661110000140000480001320001280102ad01023d01006d0007680402310005680004021462310c62a12460612462a12462310001ce00014e00015204123114123100023a00076a084061004153,
  0x64330004320051330000640000c81111110054331994110095130015130045131a141118041100000001011d00013200012801081d00011000012400012a00012c0002560002ca0003b600076000051a0000f20001080051330168331c18110001de1de8110059131121110001f60000fa0049130129131c08111e281100000001011d0001320001280102ad01023d01018d01006d0001100001241422311021110006f60001de00010800513300076000013c00051a0002561452310c52a108606108a0610052b30050e30000b80162b30000180ce1810120e301a0e30a20610e22a10480610001e600000000071a04806100073400000000067e00000c24623126623100040200a0730005f025218124a0610005e40005e000012000022e00d1530005f200000000076400012800000c01011d00013200012a00012c01607300003c00038600415300067e00011000419300004e0041c300007c01023d01018d01014d01006d10111100076204123100d13300d07300048e08914109114111211110a14110e1810005f00006ee26618100000000005600407300000c00415300004a00076401081d01023d01011d2661112421112521110005bc0005ba00a31300a91325623125e8110003e600021c00012400000000011026623100075e1111110005f200000000071420906120506122106100107300000000011000010810011101011d00013200012801041d01023d1824111021112424112422310164330165130001de00043000077a04023100056800d13311111100076e00054a19051100951300443319941100d433000000000110205231,
  0x76401011d00013200012801081d01023d0003c02421110003d400000000076401014d01011d0041132021112121112261111101410004dc20a14100000000013200806d00823d00811d00011000012400841d18241110211100057e00061e00058018141119941100d13300951311111100000001011d00013200012801041d00806d00823d00811d00011000012400841d00818d00814d00079a00012a00012c00056c0002ca00076000051a00058200010811211118141100551300057e00052019a41100000000013200806d00823d00811d00011000012400841d18241110211100057e00061e0005801814111994110051330095131111110000000002400002ce00000010011101011d00013200012801023d01006d00806d00823d00811d0001100001240082ad1422311021110001de00079200010800013c0007940041330005822052311452312050612052a10c52a10840610001e600014000024200407300d2b30001560000180001e80001ac01a0e308a06100000001011d00013200012801018d01006d0402310440610442a120523121523122123120906120d2a10010730010e30012b300025600001800014a0000b80162b308606108a0610120e30ce18100000000806d00823d00811d00011000012410111120123100d13300056800000001011d00013201018d01014d01006d00411320111121111122111111014111018120914100024020d1810002ce00012c08a0610921410a214100012a00025c10211100000001011d00013200012801041d00011000012400078810011100078c18241110211100078a0001de006513,
  0x7a42052312090610001f00000000007a200076401011d0007a60007b60007b80840610041530005ba0005cc2661112521110007ba00021c04123100000001023d0007aa14023100431325623100a31300000001044d01006d00406320a0612220612060612050612210612090610884410004e222644121944121a4410014630124630000000402310007a42012310000001001110000200007b000000a0007a200076401023d01006d0007b200010600010800d1130007600007ae04023104406120623122223120a0610120730000001001110000200007b000009e00000a0000a60007a20007640007a600d1130007a80007ae0000000007a200076401014d01006d0005bc00415300042808806100039c0000000007640007a200012a00012c01011d0001320001280007ac0840610041530040730041630005ba0005cc00067e00056c00016e1111411091410002ca00916300000000000a0000200007a200076401014d01006d00406320a0612220612060610004280004e20120732121412261410003020121630000000102ad01023d0042332062312222312162312262311442a10022b320e2a10000000102ad01023d01006d0402310440610442a10007a420623122223121623120a06120e2a10412311412310020730001b20120730122b30050732260612262a10052b30890610850610a10610d52a10012630000000007a200076401023d01011d0003c00003e60012310007a40041330004a80004e20041530005cc25211124623100040200000001023d01006d04023104406120623122223121623122623120a061002273000000,
  0x11000012801044d01014d01011d1011110007d811211110a1410005f000052c2664410891410850610005180000000005e400012000024600000026606124606124a06100a0730000000005e400012000515300000001023d01006d0402310440610007be20623122223120a06122606100207300000000000a0007640003c001011d01023d01041d01081d0001280007c400012a00012c00011000013201006d0007ce0041330007ca08406100407300056c00e07300076026606124606124a06100a07300000004023104406120623122223120a06101207300207300076022606100000000002e00002001014d01006d0040630007b808814100039c00000000000a00003a00002000004801014d01006d00406320a0612220612060610881410004e201207321214100039c22614101215301a13301216300030000000000007a00004c00004800011000076401018d01014d01011d00411321211122211111014111018120a14120e1810004dc0121530121930121c32261412261810004d20007c62011110002400000000051530051930a11410891410911410cd1810011c30000000001100001322021111824111021112024112022310003d424241124223110011118041104023100056800451300443300058000061e0007c200010800043000d13300057e11111119941100951300000000011010111100062c0000000007a210011100076400004800002000003a00002e0000540000a600000a00009e0007b00007b40007bc00010600911300d1131111410007be0007b80840610041530005cc00067e00000001006d040231044061,
  0x1683300683324281101023d2422312421110001100007ea0402310007ec00004800006000003a0000c400000a00077c00077000000004123100016000000000076401023d01011d0001320003c000012801081d1c281100683324223124211100023d20123100004800006000003a0000c400000a00077c00077000000000806d00811d00011000823d00012400010800013c00012a00012c01014d01006d00814d0001e800407308806108814120a0612220612121410005060002400051531111110002d600000000413300012a00012c01011d00013200012801041d0102ad01023d01014d01006d00011000012410111114123118141100d13300058000012611211110a1410060072062312060612062a10840610001e600014000415300052c0891410850610007e400041d00052618041100d51300443300052000057e19a4110000000102ad0c62a10001280001ac00d2b30cd2a10090e300001801e0e30000000001101011111814110055130054330000d20125130000c80006b000000004023100023d0007600007ce00000e00000000012a00012801023d20623100600700012600023d22223101006d20a0612162310001b200012c01041d00811d00011000806d00823d00012400844d00841d00814d2012311412311814110004320052630054330005720891410911410a10610994410000c801243300032e00154319a41121a4110881410000e801e54318041100454300000001011d01023d01041d00012820211120223120241110011104023100056818041100451300443300079e00000000067e00003000008600012a00012c,
  0x7f20007640001280102ad01023d01014d01011d01006d0003c000004800006000003a0000140000540000c400006c00000a0007f400077000038610111110011100077600077400413304123114123114023100d1330043130001de00d31300012611211110a14101a3130060071562310d62a12562a124606100014e00015200023a00076a08406100415300407300416300067e00052c0007840891410850610c42a10010e32212a100000010011101011d00013201081d00811d00011000881d00823d1011111c18110007922018110007ec0001de1c08112018311121110049130001a00001f61de81100000000823d00806d04023104406100044020906100000004023100023d00078e0007942012310000000001100001080007f200073e0007640007f000012a00012c01011d00013200012801023d01014d01006d00004800006000003a0000c400000a00025600077000038610011100077e0840610041530040730041630007d600078000012400013c00d07300000000011000073e0007640007f000012a00012c01011d00013200012801006d0003c004023104406100023d00004800006000003a0000c400006c00000a00025600077000038610011100077e10111100077400000000076401011d00013200012801081d01041d01023d0003c01824111c28110168330068332421112428112424112422310001100007ea0402310007ec0001080004300007ee00041d00081d1804111c0811004433004c1300483300057e0000e000015400d833199411009c131dd8110000000007640001280003c001011d00013201081d1c2811,
  0x23100011d00003400006000003a00000a01011d01041d00038600013200080a00080e0008100008120007301221112624111a241100055801651300000000011000081000010800011d00003400012801011d00013200012a00012c00025600003a00000a00038600072600074800000000011d00003400012801011d00013200012a00012c00025600003a00000a00038601023d0000ee00006c00004820111100072600050000075a26623100000000012200011d00003400003a00000a00038601041d01011d00006000080c00070e00070400000000011d2011110006f600000000011d00003400003a00000a00038600012801081d01044d01041d01023d01011d00006c0000b000006000070800072c0000000007ca0007cc00000000e0730007d600000010111100080000000a00076401081d01011d01023d01041d0003c00001280007c400012a00012c0001320001100102ad01014d01006d0008020007cc08406100415300407300416300e07300075e00067e0007d80005f02664112662a10007e600000010111100080000413300000a00076401081d01011d01023d01041d0003c00001280007c400012a00012c0001320001100102ad01014d01006d0007ca08406100415300407300416300056c00e07300075e0002ca00067e0412310005820005f02664112662a10007e600000000009e00000a0000a600076401081d01011d01023d01041d0003c00001280007c400011001006d04023104406120623122223120a0610020732260610007fe0001080007be0007d00000000007b60007a800000000011000073e0007f000012a,
  0x76400012a00012c01011d00013200012801014d01006d00011d00411300004800003a00000a10814100038600082420111100079800037e00038025214100038400215300000000076400011d00003a00000a00038600411310814100012801011d00013200012a00012c00025600002000011001006d00074000010800074400076004806108406100080600407300000000011000081400076401011d00013200012801081d01041d01023d0003c01021111824111c281100683324241124223100081c00082000006d00023d00041d0005260480610005681804110000620007c201e51300058000443300010800043000d13300057e11111119941100951300000000081410011100040c00076401023d01011d0001320001280003c001081d1c281100683324223101041d2424112428110168331824111021110001100000600000c40007500001de01651301643300081e00010800077a00043004023100056800d13311111100076e00054a18051100951300443319941100057e0000002012310007ec04023100000000081400076401011d0001320001280003c001081d1c281100683300011000011d00080c0000600000200000c400000a00081a21111122111100076e00000000011000080c0001080041131081410007440007460480610840610040730000001001110008140007640003c001011d01081d00012800081600012a00012c00013201006d00003a00000a00025600076c00038600010600911300077e00d11308406111114100415300067e0000000001321c2811242111006833000000000122000138000811,
  0x12a00012c00011000013201014d01006d00000a00080000413300080808406100415300407300416300056c00080600e07300080400010800078000043000013c00d07300000000011000076401018d01014d01011d00011d00411321211122211100004c00007a10814110c18120a14120e1810004dc0005060121c30121932261412261810004d20007c620111100024000000000073a0007a20008361001110007c000040c00006d00023d00081d0480610840611402310005681c081100415300431300003c0049130005cc00078200000000076401014d01011d0041132121112261111081410004dc20a14100000000806d00811d00814d00818d00823d0082ad00841d00082800083000012a00012c00083201011d00013200012800011000012400881d00078e0002560007f80007fa00010800079800013c0881410001e800407300000000411300078810814120111100079800000000082800811d00011000806d00823d00012400841d0082ad00818d00814d00082c00082e00006d00023d04806108406100056800407300003800038800053808506100000000811d00011000806d00823d00012400881d00814d0003060000440000060000360000ec0007920002400007f800016408814108506100407300053800000000011d00411300078800004410814120111100024000000000082800881d00841d0082ad00823d00818d00814d00811d00806d00078e00079600000000811d00011000806d00823d00012400841d0082ad00818d00814d00012200013800051100023100011d0007882014112052310001da00056400051a,
  0x12800010a00012a00012c00025600011001006d04406100071400084e00010800077e00076000000004023100011010111100075600077400000000081400084600084a00006d00011d00023d00081d0480610840611001111402310005681c081100415300040c00431300003c0049130005cc00078200000000081400076400084600084800074e00081800000000081400076401011d00000a00003a00038626611125211100006c00012a00012c00012801081d01023d0003c000010a0041130007082621111081410003b20021330029130007982462310001ce1de81125e81100081e01683300000000084200806d00811d00814d00818d00823d0082ad00841d00881d00082800083001011d01023d01041d0001281422310007f600084400011d00023d00041d00052600056818041100079e0044330000000008420082ad00806d00811d00814d00818d00823d00881d00841d00083000082801023d1422310007f601011d10211101006d00011000012400082a00078e0001de00083220111121111122111100113308606108a0611452310850610c52a12052312050612052a10002420001e600014000001801a0e300d2b30001560000000008140008220003c000076401011d01081d00012800081600000000011d00411300030600004410814120111100024000000000011000012400012200013800023100072200011d00073c20111121111122111121941120523100055800113300051a00005c00061601011d01023d21211100057200000000073a00076401081d01011d01023d01041d0003c00001280008380007c4,
  0x18041100407300416300454300446300056c00d0730891410911410850610994410091630095430094630000780000ea00085c0000000001740000e400000000084600012a00010a00081400076401006d01011d01014d01018d01023d00012800012c00084c00011000082610011100085800006d00023d0002ad0480610840610005680c42a100415300407300416300419300000c00056c00080600e07300078400078600010800012400013c00d07300000000081400084600084c00082610011100040c00011000012a00076400012c00012801023d01014d01011d01006d0003c000010a00004800003a00001400004c00007a00000a00025600038600085000085600085400010800076000077e08406100415300407300416300078000012400013c00d07300000000010a00080600071400407308406100000000084c1011110008140008460008261001110003c000076400040c00004800001400004c00007a00000a00003a0003860008500041330001100001280102ad01023d01014d01011d00012a00085200077400077600012414123100d1330001de00012611211110a1410060071462310c62a12462a100014e00015200023a00076a08406100415300407300416300067e00052c0007840891410850610c42a10010e32212a100000000084c1011110008460008140003c000076400082610011100040c00004800001400004c00007a00000a00003a00038600085000011000012a00012c00012801023d01018d01014d01011d01006d00075808406100415300407300416300067e00075e0007d80005f01261810004a800078c,
  0x85e00073a00083800076400011001006d01011d01014d01018d01023d00012800012c00086a00006d00011d00023d0002ad00041d0480610840611001110005680c42a118041100415300407300416300419300454300446300000c00056c00080600e0730007da00010800078600012400013c00d07300000000086200012a00085e00073a00076400012c00012801081d01023d01014d01011d01006d0003c000083800010a00004800006c00000a00083c10011110814121211122211120a1410021530005062261410004d20008640004a80008680008062260610040730840610000000001100008660001080002400007600051530890710911410a114100115300000000011000010a2011111c18110051530059130810710129131de81121e8111c08110048330001a000e8330003b626623100000000085e00073a00076401014d00083c10814101011d10011121211100004800086220a14122211100215322614100050600009e00000a0000a600002001023d01006d0008380001100402310440610007fe20623100057200039c0007be01207300019e00030000000000085e00086000806d00811d00814d00818d00823d0082ad00841d00011000012400083e0007dc00084000082e00006d00023d04806108406100056800407300003800053800038808506100000000085e00073a0008380003c000076401011d01023d01041d01081d0001280007c400000000084600010a00012a00085a00806d00811d00814d00823d00844d00082800083000083400011000012400012800012c00006d00011d00041d048061084061100111,
  0x40c00058000483300491300010801691300043000d13300d8331111111dd81100991300000001023d01011d00013200012801081d1c28110008140003c000683324223101041d2424110008160001101824111021110000600000c40008200001de01651301643300080c00010800043000087a00513300543311111112111119941100151300000001011d00013200012801081d1c28110008140003c000683300081600082000080c0000c400006000011021111122111100076e00000000085e00086c00806d00811d00814d00818d00823d0082ad00841d00011000012400083e00087600084000082e00006d00023d04806108406100056800407300003800053800038808506100000000085e00086c00806d00811d00814d00818d00823d0082ad00841d00083e00011000012400086200012a00010a00012800012c00087400006d00011d0480610840611001110040730007e600056c00d07300010800013c00000000086200012a00012c01014d01011d01006d00085e00086c00806d00811d00814d00818d00823d0082ad00841d00083e00011000844d0008720007e81011110007e610011110814121211122211120111120a1410005060051530004320891410911410850610a114109944100019600028420606108806100000001023d01014d01006d00085e00086c00806d00811d00814d00818d00823d0082ad00841d00083e0001100001240008620402310440610008701001110007de0001080007e02052312090610001f000000000411300072010814120111100086e0000000001ee20914100000000086200012a00010a,
  0x41d00052604406100012200056818041100079e00443300000000087e00806d00823d00811d0001100001240082ad01023d14223101011d1021110001320001280102ad01018d01006d0001de00088000088400088a1001110007960041330003881452310002ca0850610c52a10002560050e30052b308606108a0610000180000b80162b30ce18101a0e30120e30a20610e22a10001e600000000806d00823d00811d00011000012400841d0082ad00818d00814d01006d00088600010800013c0008880840610007340040732111112211110001e800113308606108a0611452312052312052a10c52a10001e600014000024200d2b300001801a0e300015600000000088600841d00823d00818d00814d00811d00806d00071a21111122111120506100113300000000823d00811d00043220111100000000087e00088001011d1021110001de00806d00823d00811d0001100001240082ad00818d00814d01023d1422310001320001280102ad01006d04406100088200079600043200513300010800051a00013c0007601452310c52a10002560052630052b308606108a0610a20610001b20000b80162b30d62a100000004406100087e00841d0082ad00823d00818d00814d00811d00806d01023d14223100071a20111100079400000000841d0082ad00823d00818d00814d00811d00806d00012200072200071c0001da00073400000001081d1c281101011d10211100013200012801023d0008140003c000081601683300683300011024281124223100087c00006d00011d00023d00081d0005260440611001110005681c08110007c2,
  0x12400d07300013c00000000000a2662312462310004f400a07300016624a14100115308914104906100d07300000001006d00012800012a00012c00000a00003a0003860008560041130001100000a600007a00004c00002800004801011d0001320002560007600002ca00010800070010111111014100089a08406100089c0005000004321221110001de00000000407300000a00003a00038600012a00012c01011d00013200012801044d01023d01014d2662312462310004f400a07300016600049424a1410051530911410006d600000000011000012801011d00013200012a00012c0002560007600001081011110002ca0102ad01023d0007541221110001660001de0051530004320051330890610a106126623126223100022a0162630012630552a10006922622a100014000000000089400000a00003a00038600012801011d00013200088e00012a00012c00025601006d04406100089620111100077e00000000088e00000a01006d00003a00038604406100071400089400011000007a00004c00001400004800012801011d00013200012a00012c00025600076000075600010800000000081400089210011100081800074c00000000000a00003a00038601011d2661112521110000ee00006c00001400081400088e00012a00012c00013200012801081d0102ad01023d01006d0007082621110004380021330029131462310001ce00014e2462a12462311de81125e81100012401683300081e00010800079400013c0001640008900000000002422052a100000000012801041d01011d00087e00088c00006d00011d00023d,
  0x8a80007fc0008a210011100081400088e0000ee00000a00003a00038600006c00004800001400004c00007a00085000413301006d00012800012a00012c00085600011000005401011d0001320002560102ad01023d00087800077e20506110111100077400077614023100012414123100431300058200d3130001261121110004f401a3130060072662a11562310d62a100014e00015200076a00023a0000000008a210011100081400088e0000ee00089400000a00003a00038600006c00004800001400004c00007a00085000413301006d00012800012a00012c00085600011001011d00013200025601023d01018d01014d00087800076000010810111100075c0008a608406100415300407300416300067e0007d400075e0005f00004a826618100078c00000000011000012801011d00013200012a00012c0002560007600001080002ca00000a00003a0003860000140102ad01023d01018d01014d0040630008a40001241412310050730005820890610a10610001261221410060070901411462310c62a100014e0004f40001520010e32661810052b30cd18100000000011000012801011d00013200012a00012c0002560007600001081011110002ca00000a00003a00038601023d01014d26623124623100600700a13300012625214100014c00016600049400058200515306106109114100116300000000089400011000000a00003a00038600081400012801011d00013200088e00012a00012c00025601023d01014d01006d00087800089800085600089e0007fc20111121111122111100010800077e0840610040730008a0,
  0x12a00012c0008b600011d00012200006d04406108406100407300056c10011100081d1c081100491300041d1804110044630045430002ad0c42a100419300023d14023100431300416300415300056801023d01018d01014d01006d00040c00003c00000c0003860007820008560001100007da00010800078600012400d07300013c00000000088e00012a00012c01011d0001320001280002560008ae00806d00811d00814d00818d00823d00841d00881d0008800001100001240008b00008b20008b40007fa00010800013c0001e80040730840610001d420506122106100107300000000823d01011d00088a0001de12211100050a00000000011000012400012801011d00013200012a00012c00025600076000078c0001081001110007180000000008ae00088000881d00841d00823d00818d00814d00811d00806d00012801011d00013200088e00012a00012c0002560440610007f800071a00078c10011100000000012801011d00013200088e00012a00012c00025601023d01014d01006d00081400004800003a00001400004c00007a00006c00000a0000ee0003860008940001100008a21001110008500008560008aa0840610041530040730041630008ac00010800078000012400d07300013c00000000000a00003a00038600088e0008a21001110008140008aa08406100415300067e0000ee00089400006c00004800001400004c00007a0008500041630008a80007fc01006d00012800012a00012c00085601041d01014d01011d0008780007780007d80005430005f00007da266411004463201411180411000000000894,
  0xe0731c081125e8110048330003e60001a00001240003b600016400d07308506100000000012a00012c01011d0001320001280008c20007aa1402310008c61001110043330008c808406100407300e0732521112661110007ba00000000012a01011d00013200012801023d01006d20a06122206120606100600700207300012626611116623100e33300000000012a00012c01011d00013200012801023d0006fe22611121211122211108406100231300407325623100e0730000000008c200073a0007a200009e00000a01023d01014d01011d01006d0402310440610007a42062312222310006fe20a0610020730120731001112661110005cc00415300042821214122614100057200019e0005060003a60002400007b60000000008ba0008bc00806d00811d00823d0001100001240008be0008c000006d00011d00023d0440610840610005680040730000380003880005380850610000000008be0008ba0008bc00811d00011000806d00823d00012400881d0082ad0003060000060000120000ec0007f80001640850610008900000000008ba0008bc00841d0082ad00823d00818d00814d00811d00806d00012200072200071c00011d00073400005c20111100055800000000081400076400000001011d00012800013200088e00012a00012c0008b600006d00011d00041d04406108406100012210011118041100407300416300454300446300056c0008b800806d00811d00814d00823d00844d00011000012400d0730890610850610911410994410091630095430094630000780000ea00085c00000001011d00013200012800088e,
  0x56c0001100102ad01023d2121112221110008de00012400d0730890610850610090732011111412310004320005720121332062a12462a10001e60001400007e400000026623124623125623100233300000000073a01081d01011d01023d00012801041d0003c00007c400012a00011000000a00013201006d20a0612220612060610120730060070020730001260008da1011110008d81001110041330003d600058026623100d1330001240000000001080007602090612050610001f000000001006d22206100073a01081d01011d01023d00012801041d0003c00007c420a06121211100050600000a2060610020730004a800006c10111100086600000001023d01006d0008c20402310440610007fe20623122223120a0610001080007d201207300076000000000000a0008c200073a01011d00013200012801006d0007a200012a00012c0008d00008060008d200407308406120a06122206120606122606100207300000001023d01006d0008c204023104406120623122223120a0612260610020730000000008c200073a0007a200012a00012c00000a00006c0000a60000540000ae00003a01011d00013200012801081d01023d0008c40008ca0008cc1001110041330008ce08406100407300e07325211126611100041c1402310043130007820049131c081122281121e81100291300000000012a01011d00013200012801006d20a0612220612060610060070020730001262661110003d600000000012a00012c01011d00013200012801081d0008c20006fe2261112121112221110840610029130040731de81121e81100056c,
  0x82ad00841d00083e0007dc00012a00011000012400881d01011d00013200012801081d01023d01006d04023104406120623122223121623120a0610060070001b20001260008ec0007e00007200001081001111011111412311c18110052630058330059130810710000f20128330000fa0003da1de8111c081101e9130049130000002052312012312090610001f000000001011d00013200012801081d01041d01023d01018d01014d01006d0008c200073a0003c00008e600006d00011d00023d0002ad00041d00081d0440610840611001111402310005680c42a11804111c081100407300415300416300431300003c00419300454300446300491300000c0008e80001100007c400012a00012c00056c00080600e0730007da00010800078600012400d07300013c00000000073a00415300040c0007a20005cc0007820000000008c200073a0003c001011d00013200012801081d01041d01023d01006d00000a0008d40007c400012a00012c0008e40008060008d200407308406120a0612220612060612260610020730000000008c200073a01081d01011d01023d00012801041d0003c00008d40007c400012a00012c00011000009e00000a0000a60000ae00003a0001320102ad01014d0008d60008dc08406100407300056c00e0730008e010011100415300416300067e0008e200012400d0730890610850610001200090730005f02664112662a10007e600000000000a00012800012a00012c01011d00013200e07300011001023d01014d01006d00078000075e10111100000001011d00013200012800012a00012c084061004073,
  0x9214109a44100012a1021110001de00513311111112111110914100051a10d1810c52a100025c0011930050e30a21410a244100008e0161930000180ce1810e22a101a0e30040e30cc2a10000e310814118844100454300446300020219941100d4630000e201a46300000000073a0008140000000008f60008f800076400806d00811d00823d0001100001240008fa00006d00011d00023d0440610840610005680040730000380003880005380850610000000008f60008f800076400811d00011000806d00823d00012400881d0082ad0003060000060000120000ec0007f80001640850610008900000000008c200073a00806d00811d00814d00818d00823d0082ad00841d00083e0000000008c201011d0001280001320008ea00806d00811d00814d00818d00823d0082ad00841d00011000012400083e0007dc00012a00012c0008f400006d00011d0440610840611001110040730007e600056c00010800d07300013c0000000008c20008ea00806d00811d00814d00818d00823d0082ad00841d00083e0007dc00012a00012c00011000012401011d0001320001280102ad01023d0008ee0008f20840610040730001e800056c0890610850610090731412310007e610011121211122211100088600003e0005720121332062a10001e60001400007e40000000008ee0008c20008ea00806d00811d00814d00818d00823d0082ad00841d00083e0007dc00011001011d01006d20a0612220612060610008f00008da0007e610011121211100088600019600000000000e0120730000000008c20008ea00806d00811d00814d00818d00823d,
  0x90e00090810011100090600076400000a00003a00038601011d26611125211100012800013200087c00012a00012c0002560000ae01023d01014d04023100090a00090c00d11300042600044010914100067e00038400415300045200000000090810011100090600076400000a00003a00038601011d26611125211100012800013200087c00012a00012c00025600006c01081d01023d0003c00004fc0004080003c80168330000000001060012310000002622310008de00000000090600076400000a00003a00038601011d26611125211100012800013200087c00012a00012c00025600006c00007a00004c0000140000ae00004801081d0102ad01023d0003c00008fc0008482621110007080003b20008de0004500021330029130007661462310c62a10001ce00014e2462a11de81125e8110001630001520001240168330001200005420001641452312052312052a10c52a114023100018e00000000012200013800081100023100011d0008fe00806d00811d00823d00841d00881d00011000012400090201011d01023d01041d01081d00090020211121211122211120623121a41121e8110005720008860005740051331111111211110009040019131dd8110058330000f20128330000000000fa01291300000000012200011d00030600005c20111100055800000000012e00071c0003980008fe00811d00011000806d00823d00012400841d0082ad00818d00814d0008fc00400500012200011d01006d01011d01014d01018d0102ad01044d0001280001da00013200071800010800076000013c00025600012c08606108a061,
  0x90600076401011d00013200087c00012a00012800000a00003a00038601023d2462310060070001260102ad0000a62562312662312622310022b314e2a101631300006001041d00064819a41101651324e2a101044d25a44101018d0000ae00090a25218101014d25214100012c00014c00091800011000025600006c0000480003c00008fc00411300091a00010800074a0007602111112211110007900007980015130013131081410994410552a100016300d16300000000075a20111100000000090600076400012801011d00013200087c00012a00012c00025600000a00003a00038600008c00006c0000820000ae01081d01023d01014d01006d0003c02521112661110009160005bc24606100043800600700040226211100012600056810011100090a1622310041530004080003c600413300090c01634300045201694301683300d1130003841211411111411091410013430019430004400552311dd81100583300000000090600076400000a00003a00038601011d26611125211100012800013200087c00012a00012c00025601023d01014d00090810011100091000413300a1330001ce24623100d11300012400091400010800911300013c11114100d0730003b200038400407300042800000000090600076400000a00003a00038601023d01011d25211126611100087c00090810011100091000413300a13324623100013200012800012a00012c0001ce00090e00006c01081d00091200a9130029130049130002261c081100000000090600076401011d00013200012801081d0003c01de81125e81101683300081e000000,
  0xcc2a100074a0000e300038000a0e30000000001101011112011110051530002ca00070011014110814100016300012000044a25214100a16300000000092200090600076400087c00012a00012800000a00003a00038601023d2462310060070001260001de26623100091800011001011d00013200012c00025600006c0000ae01014d0003c00008de25214100092410011100413300092600010800076000079800045800045e04506108506100407300d07300000000090600076400000a00003a00038601023d26623100091800011000087c00006c0000480003c010111100075a00077600000000005400090600076401011d00013200087c00012a00012800000a00003a00038601023d2462310060070001260102ad0000a62562312662310022b314e2a101631300006001044d00207318a44101651324e2a124a44101014d0000ae0008de25214101018d0d218100092200091800011000012c00025600006c0000480003c00008fc00411300091a00091c0001081402310007602111112211110007980015130013131081410994411552a12152a10552a10d52a100018e00000000090600076400087c00012a00012c01011d00013200012800000a00003a00038601023d2462310060070001260001662662310009180001100002560000ae01014d04023100090a26223125214100091c10011100091e00010800076000079800045200415300092000d1530890610911410004be0000001111110005f200000000091800011000090600076400000a00003a00038600087c00006c0000480003c010111100075a000774000000000054,
  0x10011100000a00003a00038600006c00004801011d00013200012801081d01018d01014d0003c000043200075a0001de00037e26681112618100078c00000001011d2011110004320005000001de12211100000000091800011000090600076400012801011d00013200087c00012a00012c00025600000a00003a00038600007a00004c01023d01018d01014d01006d2662312462310060070001260001de00092826223100092c10011100056800a1330d218125214125218101619300092e00010800076000077e00079800093000d13304506100500500000000076400012a00012c01018d01014d01011d11111110914100092010d18100066a0041530004ce0091930880610901410001c30041930cc18100000000007a00090600076400087c00012a00012800000a00003a00038601023d24623100600700012600012c01018d26623100092826223100092c00056800a1330d21810161c300004c01011d00013201619325218101014d25214110011100092200016600091800011000006c0003c00008fc1011110007760051530008a40007c600012000416308806109014100016300000000090600076401023d00000a00003a00038600092826223114023100092200087c00012a0001282462310060070001260001de00012c01011d0001320001662662310009180001100002560000c40000a60000140000200000600000480102ad01014d01006d0008fc00411300092a00010800076021111122111100077000077e00115300113308906104906100d07300d2330040731452a108806100069224e2a12622a10001630042b3000194,
  0x7640008fc11111110914100051a0004401051312052a11402310004de00000000090600076400087c00012a00012c00091800093200011000012400093e00012801011d00013200025600010800076000013c00004800000a00003a00038600094000094200079801014d00045000045e00016600415300092000d15300000000079801011d0001320001280008fc10011111014110814100050a00016300074a00019400000001011d00013200012801014d01006d00037e00038025214100215300000000091800011000093200012400090600076400087c00012a00012c00000a00003a00038600006c00004801081d01011d0003c010111100093410011100093800093c0007740009120002260005681c081100d1330049130001de1121110001f600a9131c181126681100000000090600076400087c00012a00012c00091800093200093410011100000a00003a00038601011d00013200012801081d01018d01014d0004320001de00093a00037e26681112618100078c00000000090600076401011d0009180009320004320001de11211100093800087c00012a00012c00093410011100012800013200025600000a00003a00038600006c01081d01023d0003c00004080003c801683300000000090600076400087c00012a00012c00091800093200093410011110111100011000012400000a00003a00038600006c00004801081d01011d0003c000093600077400091200056800d1330001de1121110004500009042668111c181120181100d9131c081100491300000000090600076400087c00012a00012c000918000932000934,
  0x90600076400012801011d00013200087c00012a00012c00025600093e00010800013c00d07301006d00000a00003a00038600076000077e00004801044d01041d0102ad01018d0008fc0009400007980009420009442664112661812662a126644100095000014c0001660001de00095200413300407300058200d1330801510804510880611452312052312052a10c52a111111110914114023100018e0011530001e40c62a122141122144100600718041100056000a00700443318a44100057e0006461994110000000001100009060008fc04023104806120523100500700051a0005e800d16300415300016309014100000000090600076401044d00000a00003a0003860009442664410102ad2662a101018d26618101041d26641101081d26681100087c00012a00012c00091800093200011000012400093e00012801011d00013200025600010800076000013c00004800094000094200079800d07301006d00077e00002e00002800001401023d0008fc0001260060071462310c62a100014e0001520001d600407308806109014100094600094814023100094a00094e0010732212a12218112214111c081118041100051400000000011000012801041d18944120944100056609844119a41100046301646300d4630000000009060008fc00022e0d118121118100419300d0e30cc1810000e300000000012a00012c0009060008fc1452312052a10c52a100018e00000001044d26644100011000012801041d01023d00043e20523118944120944100056609844119a41100046301646300d46300000000090600011000d073004073,
  0x18041100051400000001011d0001320001280008fc10011111014110814112211100074a00016300014c00d16300000000095400091800011000093200012400090600076400012801011d00013200087c00012a00012c00025600093e00010800013c00d07301006d00000a00003a00038600076000077e0000c40000a600007a00005400004c00001400002000006000004801018d01014d0009561001110009580001de00095a00413300407300d1330880610004220d218125214125218101619300079800093000000000090600076400004800006000002000003a0000140000540000a60000c400000a00087c00091800093200011000012400093e00012801011d00013200012a00012c00025600010800076000013c00095400095610011100038601014d04023100042a2052311111110050070005e800415300045200038421114100000000090600076400004800006000002000003a0000140000540000a60000c400000a00087c00091800093200011000012400093e00012801011d00013200012a00012c00025600010800076000013c00095400095610011101006d00038600077e0000b600006c01081d01023d01014d0001261121110005f00060070004080003c6004153146231016a3300042c08806100042200000000011000012801011d00013200012a00012c00025600d07301006d00038600077e0102ad01014d0009060008fc21111122111100077012211100042a0001de00407300113308806120523100016314023100019400074a00038025214100a1630c62a12462a100094a000000000918000110000932000124,
  0x13200016624a06101023d01014d0008fc25623126223100a2731402310402310042730880610009660009681091410004cc00000000513300515300500500047e0050090000002521410006f20003f809014100016300000000090600076400012a00012801006d24606100600700012624a0612660610001100102ad01023d0008fc10111100043200513325623126223100a27300a2631402310402310042730004940880610090630002630452a10006922622a10042b30d42a100000000091800011000090600076400012801011d00013200087c00012a00012c00025600000a00003a00038601044d01041d0102ad01018d01014d01006d00093200012400093e00010800076000013c00077e00d07300095400095c00037e2664112661812662a126644100079800095e00096000014c0001660001de00095200413300407300058200d13308015108045108806120523111111110914114023100115300094a2214112214410001e40c62a118041100056000600700443300a00718a44100057e00064619941100000000090600076400087c00012a00012c00091800011000093200012400093e00010800013c00095401014d00012801011d00013200000a00095c00037e00025600076000079800095e01044d00003a0003862664410102ad2662a101018d26618101041d26641101081d26681100d07301006d00077e00002e00002800001401023d0003c00008fc0001260060071462310c62a100014e0001520001d600407308806100094809014114023100094600094a00016400094e0168330010731e28110006d42214111c0811,
  0x4023126223100044000043020523100d06300042a0050070894410891411111110005a025a44126244125214100038400a4530005fa00056000000001011d0001320001660003860009060008fc10011121111122111100077000115300119300097200000008806104806100407300000001011d00013201018d01014d00016300a16325214125218108914100074a0cd18120d18100d1c310c1810001c300000000096e00090600076400087c00012a00012800000a00003a00038601006d0009622460610060070001260001de26606100043800091800011000006c01023d0003c010111120111100067c10011104023100056800077600d13304123100000000090600076400087c00012a00012800000a00003a00038601006d0009622460610060070001260001de00012c01011d00013200016600071426606100043824a06100091800011000009e0000a600002801014d0008fc00096400010800096a00043000d06300513311111100092000096c0041530880610009660891410002d60004c600045200000000091800011000090600076400087c00012a00012800000a00003a00038601006d0009622460610060070001260001de0000280000a600009e26606100043800071400096400010800096a00043000513324a06100012c01011d00013201014d0008fc10011100074a2521410006f20003f81101411081410001630000000009180001100000280000a600009e00090600076400087c00000a00003a00038600096201006d26606100043800071400012a0001282460610060070001260001de00096400010800012c01011d,
  0x43224623100a8331de81125e8110169131c181100591300000000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00012c00011010011100081d1c081100491300040c00018d00006d00013201081d01014d0003c00001261121110005f000600700a9130041532462311de81125e81108806104123101683300049800014400000000011000003c0000620001320005d210211118241100062a2422310161330007c201651300010800043000d13300057e11111119941100951300000000090600097a00011d10011100081d1c081100491300023d00056800003c14023100431300040c04023100014d00076400012801081d01011d0003c00008160004280041530007820005cc00000000090600076401011d0001320001280102ad01023d01018d01014d01006d0008fc00004800006000002000003a00002800004c00007a0000a60000c400000a00087c00038600012a00012c00091800011000096200080626606124606124a06100043800071400600700012600a0070001de0001e40161930161c300096e00097000010800097400097600097800413300a13325214125218100079800093000d1330004300050050452a12562312622310006922622a100a2631402310002630042b30d42a100000000090600076401006d00012801011d00013200087c00012a00012c00000a00096200080600003a00038600071400097400091800011000097000010800096e26606100043824a0610002560000cc0000a600005400001401044d01023d01014d,
  0x40c0002ad00018d0003c000012611211100600700046200016200051a00049a0005121994110004a400000000098600090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00012c00011000003c00013201006d00098801613300098a2460612462310004ba00012400058200000000098800098600090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00012c00011010011100081d1c081100491300003c01014d00a13300047c2521411091410004cc00000000097c00011000098600010800090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097e00012a00012c10011100081d1c081100491300040c00018d00006d00013201081d01014d01006d0001261121110005f000600700a9130041532460612462311de81125e81108806100076000012400049800000000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00011000013210111100098426623126641100043204123118141100048e00551300057e11211100052019a41100000000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00081d1c081100483300003c10011100040c00013201081d01006d0003c0000982000126000980006007246061000000101111000110016133,
  0x90600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a10011100006d01018d01014d01006d00012611211110a14110e1810005f000600700050e00415324606108806100042200000000099000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00011000003c10011100040c14023100006d0001320003c010111100099201613300d13304123104107100077600000c00097400407326207100047600000000099000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00011010011100081d1c081100491300040c00012611211100600700a91324623100091200000000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00012c00011000003c10011100013201006d00098600098c26606126623100012400098e0161330004c40051330000000008fc00090600097a00006d00076401011d00013200012801023d01041d00052600011d00023d00056804023100041d18041100443300097c00097e00012a00012c00011000098600010801006d00098c26606100076000056c00097400044d00407309844100046300003000014d09014100016300002208015108045100056000008626623100012400013c01018d26618126641101014d26614101081d26681100081d1c0811004833140231004633100111,
  0x56804023100041d18041100443300097e00012a00012c00081d1c08111402311001110002ad00018d00014d00006d0001320008fc0001261121110060070009a000010800013c0009a200097400407300046209014100051a00051400000001011d00013200012800056c00d07300000000090600076401023d00099e26623101081d26681100099001011d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00011010011100081d1c081100491300040c1011111c181100091200d91301a91300000000099000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00011000081d1c0811004c130000e00000c610011100491300483300003c00040c00006200006d00013201081d01044d01018d01014d01006d0003c000099400010800099601613300099c24606100a13300a83300a4332521412521811de81125e81119a41125a44125a41101683301691301ec1301651300046600500500500900047800d91300d5131dd811199411009c1300000000090600076400012801011d00013200097a00011d00023d00056800003c00099601613300097c00011000099400010801023d01041d00052604023100041d18041100443300097e00012a00012c0000c600006214023110011100018d00006d01014d0008fc00099a00d13311111100092000415308806100047200a43319a41125a41101651300099800000000500504506100000001011d00013200012800913300951304506119941100057e000000000990,
  0x4023114023100012a00012c00012801018d01014d0008fc00011d0008362621110007a00004dc00004c00066c00016324a14111118100044a10914100011c00018e0c52a10000000009060009aa0007a200076401023d01011d25211126611100041c01081d0003c00003e600123125e8112462310028330004022221110005680000000009060009aa0007a200076401018d01014d01011d0005ba10a14110e1810004ee00050c10011122214100415300042800000000090600076401011d00013200012801041d0102ad01023d0008fc00097a00006d00011d00023d0002ad00041d00052614023104023100056818041100003c00443300097c00097e00012a00012c0009a800613300038600012600000c0060070009741462310c62a10062630062b300002a0000a80002630042b30d42a100000000090600076401011d01023d01041d00012800097a00052600011d00023d00056804023100041d18041100443300097c00097e00012a00012c00011000003c00006214023110011100018d00014d00006d00013201044d01018d01014d01006d0008fc00099e2660612662312661412664112661810001240009a401613300058200d13308506110111111111110914110d1810009a20001080009740040730004720901410060070009a60001e400a00718a44101651300099800000000076401011d0001320004ce0001c30cc18100419300004e01e19300919300000000090600076401006d00099e26606100097c00011001023d26623100012401018d26618101014d26614100099001011d01041d00012800097a00052600011d00023d,
  0x60070004ea1001110041532060610041930880610d01810004f40000000009aa00090600076400012801023d01011d01006d0008fc0007a225211126611100012a00041c00012c0402310009ac0009b82460612060612462310009b600090c00012400010800013c0009a20009740040730009bc00011d0007a00009ba0001940001630000000009060009aa0007a200076401023d01011d25211126611100041c0402310009b824623100090c00012a00012c01006d2460610001240009b600010800013c0009a200407310011100056800042800003c00014d0009b200000000076401011d26611125211101018d00011d2621110007a000004c00066c0004e41111810000000009060009aa0007a200076401023d01011d25211126611100041c00040200056800011d26211100003a0021330000000009ae00090600076401011d2521112661110009ac0009aa0007a200012a00012c00012801023d01014d01006d0008fc2460612462310001240009b400d11300011d0008360007a00004dc00002000016300044a01e16300d16300000000090600076401023d24623114123101006d2460610009ae0001240102ad2462a10009aa2062a10c62a10007a201011d25211126611100041c0402311402311011312461310009b010011100040c0043130009b200014d00081d0004281c081100078200491300000000090600076401011d2521112661110009ac0009aa0007a201023d00041c04023101014d00004800000a00021c00042820a14122214100029a00000000090600076401011d2521112661110009ac0009aa0007a201023d00041c,
  0x1c181101011d00013201081d00090600081e2018112018311c08110001a00049131de8110001f60000000009aa00090600076401006d01081d01011d01023d00012801041d0003c00007c400012a00012600600720606108806108045108015111211101018d10e18100004c01219300007a01014d10a1410121c300050600008400002e2062310402311011110001100001320008fc0007e20051530007c60004430004630890610850610901410005600005180001630000000009aa00090600076401023d01081d01011d00012801041d0003c00007c400012a00012600600720623104023101014d10a14111211110111100011d12211100006c0005060008660000000009060009aa00076401081d01011d01023d00012801041d0003c00009be0007c40009c00009c20009c60009c410011100011d21211122211100003a0021330000000009aa00090600076401081d01023d0003c000283300a8332228112222311c081104023100483300000000090600040c0009be1011110001100009aa00076401011d00013201081d1de81121e81125e8111c08111c181100491300d91301e9130000000009060009aa00076401081d01011d01023d00012801041d0003c00009be0007c40009c010111100011000013201044d01006d1462312460612062312462311402310402310001241412310001b400431310011100011d2121112221110000600004dc00251318a44121a41125a41118041118141100443300057e00000000012a0009aa00090600076400012801018d01014d01011d01006d00012611211110a14110e1810004ee0004ec0005f0,
  0x4e40000000009060009aa00076401081d01011d01023d00012801041d0003c00009be0007c400011001006d1011110009c82668112660612662312664111c18110001241814110009d40009d80009da1001110005680009c40009d60000001011110009060009aa00076401081d01011d01023d00012801041d0003c00007c400011001006d00011d20111121211122211100006000003a0051330059130055130121330009040125132060611de81121e81119a41121a4111c081100013600000001011d00013200012800058000d13300000020623122223120123101283300583300000000090600076401041d0009c826641118141101006d2660610009be00011001023d26623100012401044d2664410102ad2662a101018d26618101014d26614101081d2668111011110009aa01011d0001280003c00007c400012a0001320001261121110060072062310402310009ca1001110009d200041d00052618041100006200020a00443319a41100057e0000000009aa00090600076401023d01081d01011d00012801041d0003c00007c400012a0001260060072062310402311402311462311121111412310001100001241c18111011110001320000b60009ce005a330009d02228111c0811004913004a330001f601ea331de81100000000004c0000280009aa00090600076401023d01081d01011d00012801041d0003c00007c400012a00012600600720623104023114023114623101018d10e18101014d10a14111211110111100012c0001100005060121930051530051930009cc0890610850610d52a100426300926301e263000000,
  0x1011d00012801041d0003c00007c40004d211111100012a00012c00013c0009a20008fc1462310c62a12062312060612062a114023104023100097400018e00407300011d0901411001110004de0000000009be0001100009dc0001080009060009aa00076401081d01011d01023d00012801041d0003c00007c400013201006d0009c00009de10011100040c0009e20009e400043000099a24623125623124a0610009c60004841de81121e81125e8111804111c0811004513004c130049130000e001e91300d9131dd8110009e60006481402310402310046330000b200a63300000001011d00013201041d19a41125a41100061e01ec1300d513009c131994110000000009e200090600076401014d0009aa01081d01011d01023d00012801041d0003c00009be0007c40009e00009de1001110009c00001100009dc00010800012a00012c00013201006d0008fc0009d800056800413300023d20623122223100000a00207300043820a06100013c04806100057000019400415300016309014100000000090600076401014d0009aa01081d01011d01023d00012801041d0003c00009be0007c40009e00009de1001110009dc00012a00012c1111110009200041530004e809014100000000014d20a1412121412221410000480021530000000009060009aa00076401081d01011d01023d00012801041d0003c00009be0007c40009c00001100009dc00010800012a00012c01014d01006d0008fc00011d0041130007c82121110004dc00002000041c24a06120a14104023100099a10814100013c0001630009a201e16300d163004073111111,
  0x10513126641101044d0000a60009f00041330009f22221812224110009a61804110001e400451300443300a00718a44100061e0009980000000009060009aa0009be00076401081d01011d01023d00012801041d0003c00007c40009dc01014d0009e82661410004d210914101018d26618110d18100012a0009ea0060070001260009ec1001110000a60009f000413300007a00004c00012c1111110001320004be0041530881410901410009ee0004d40102ad2662a100011000010801006d26606100099a00051a0c52a126623114523110513126641101044d0121930011930091931211810041930cc1810009a60001c30d62a10006ec0122b318a4410052b300054a18051100061e0009980044330000000009060009aa00076401081d01011d01023d00012801041d0003c00009be0007c400012a00012c0009dc11111101014d0009e826614110914101018d26618110d1810009ea0060070001260004d20009ec1001110001320004be0041530881410901410009ee0008fc00006300011000010801006d26606100099a00051a1051610102ad2662a10c52a126623114523100013c0402310009522222312162310052b30122b300000000076401018d0ce18120e1810009a600000011111100076400012a00012c01018d01011d00011d0041130007c821211122211112111100004c1081410011930121930ce18120e1810004ce10c1810001c30000000009060007640102ad0009e82662a101014d2661410009be0001100009dc00010801006d26606100099a01018d26618100051a0c52a101023d2662311452311051310009aa01081d,
  0x9060008fc00094c00022e01e0e30041930000e30cc2a10000000009f60009060007640009be0001100009aa01081d01011d01023d00012801041d0003c00007c400012a00012c0009dc00010801006d0009e826606100099a00013c0009a201014d0008fc10011100011d0007c82221110009f800019400016310814100097420a1412060610008da0008f000000000011d00004c0009aa00090600076401011d2221112121110009f60009be00011001081d01023d00012801041d0003c00007c400012a00012c0009dc00010801006d0009e826606100099a00013c0009a20102ad2662a101018d26618101014d0008fc00012610a14110e1810060070005060121930c62a12062312060612062a10051531402310402310009742111112211110011930cd18114d2a100018e0000000009be0001100009dc00010800090600076401006d0009e826606100099a01018d26618101041d26641101014d2661410009aa01081d01011d01023d0001280003c00007c400012a00012c00013201044d1111110004d200051a10914110d1811051310009ea0060070001260004be0009ec1001110041530881410901410009f400018d00023d00041d0005260009a60402310005681804110001e400443300a00718a44100061e0009980000000009aa00090600076401014d0009e826614101081d01011d01023d00012801041d0003c00009be0007c40004d21091410001320009dc11111100012a00012c0009ea0060070001260004be01018d26618110d1810009ec10011100415309014108814100011000010801006d26606100099a00051a,
  0x41d00044d00081d0005260901411804110984410005601c081100006200016300463300443300051400046300008600483300051200003000049a19a41119941101a5130004a40095130001620d11811452310050e30004600042b30cc2a10000e300001601e0e30000000009fa0009060009be0001100009f60009aa00076401081d01011d01023d00012801041d0003c00007c401014d10a1410009dc00010801006d0009e826606100099a00013c11211100052c00415308045100012a00012c0009a20001260060072060610009742062310402311402311061610102ad2062a10c62a100040c01044d26644101018d2661812664112661412662312668110008fc00006000002e0000840000b00000c4000a002228112224112224412221411c081118041109844100056009014100483300451300463300443300051400046300016300051000051200049a19a4111994110004a40002020001620d118114523100018e00000000004c00002e0000140009060007640009be0001100009aa01081d01011d01023d00012801041d0003c00007c400012a00012c0009dc00010801006d0009e826606100099a00013c0009a20001260060072060610009742062310402311402310009fa0009f601014d10a14111211100052c0041530102ad2062a10c62a101018d10e18101044d2664412662a12661812664112661412662312668110008fc00050601219300515300086e00094a0901410009fc0009fe00115300054a2218111805111c081100051400000000011000012801041d18944120944100056609844119a41100046301e46300d463,
  0x95130099131994111dd81100dc1300000000011010111118141100020800000000090600076401081d0003c001011d00013201023d0001280009aa000a080003d400012a00012c01018d01014d0008fc10011100011d000020000092000a0a0007c8000a0c00600700012600e16300016300083a1081410001a320a14100e1a300a0070001e4000000000a0800090600076400012801081d0003c001011d00013201023d0009aa0003d400012a00012c00000a00e0730102ad01006d0008fc2062312060612062a11402310402310009740001d000000000011d0000200009aa00090600076401011d21211101081d0003c000013201023d000128000a080003d400012a00012c0008fc0008362261110007a00009ac00016300e1630000000009aa00090600076400012801081d01041d01023d01014d01011d01006d0003c00008fc0009be0001100007c400012a00012c0009dc0001080009e826606126614100099a00013c0009a20009f60009fa004113000a040009d800057800056800415300023d20623122223100003a000194000a0600016309014121214100086e0004b600000008814100097420a1410008da0008f00000000009060009fa00040c0009f60007640009be0001100009aa01081d01011d01023d00012801041d0003c00007c400012a00012c0009dc00010801006d0009e826606100099a00013c0009a201018d2661812664112662312668110001320102ad01014d0008fc00012611211110a14100600700052c1462310c62a12062312060612062a1106161004153140231040231000974080451000a0200014d,
  0x4153000a18226231000a1a00090c212141226141000a1c00010800086e0004b60004d21111410091130000000009aa00090600076401023d000a0e00411300012801011d000132000a08000a140003d600056822223121623101081d0003c00003d400023d00005401014d0008fc00012a00012c00002000e16300004800e153004153000a1a212141012313000a1822623100090c000a16141231201231005313000000090141088141000163000000000a0e00090600076401011d00013201081d0003c001023d0001280009aa000a080003d400012a00012c000a140041130003d600056800023d00004800e15300415322223101014d0009e00004e20901410003d8000000000a0e00090600076401011d00013201081d0003c001023d0001280009aa000a080003d400012a00012c000a140041130003d600056800023d00004800e15300415320623100600700007a00004c00002022223101018d01014d10111100042820a1412121410009e00008f000019e00a0072262312261410001e400090c20123111114110914112114100e1930003020041930007b00001430d018120e1812261810121c310d1810011c3000000000906000a0e00040c00076401081d0003c001011d00013201023d0001280009aa000a080003d400012a01041d0001261121110009c0006007126111146231206231000a0c00011014023104023100041d00081d0005260004a81804111c0811000062004c13004633004913004a130000e00000b200e6330000fc00ea1319a4111a64111de81101a51301a91301ac13000a10000a121111110002080004ae199411,
  0x9d800513300056800077a0000c8016433000000000a1e00823d00806d00811d00011000012400841d00818d00814d00090611114100051a145231000a2e18051100951319941100057e005633004433205231040231000000000a1e00823d00814d00811d00806d00011000012400818d00051a14523111114100841d000906004513180411000a2c00563300054a2194110015130000001994111a14110015130000000000d20165130000000000b401663300000000012801041d01011d000a1e00090618051100079e004433000000000a1e00823d00806d00811d00011000012400010800013c10011100011d0082ad00818d00814d0009060008fc01006d01011d01014d01018d0102ad0001280001321021110001de000888000a200051332111112211110007900011331452310c52a1205231140231040231000a2208606108a0610921410001780001631081410880610a214120914100426300025c00d26320d1810001b210c1810d62a10001a300d1a30161a30000940000000001de000a1e00811d00011000823d00806d00012400513300012800010800013c00814d0009060008fc0009a2000194000798004073000a1a00000000011d00818d00814d00811d12111111114110914110d18100074a0011930011c308a06109214100008e00009600025c0161930a21410ce1810e218111014110814101a1c310c1810001c30000000009060008fc0003c000076401011d01014d01023d01081d0001280001320009aa000a080003d400012a00012c000a0e004113000a140003d600056800023d00004800002000003a00e15300e163,
  0x9062052310004400050070001d40005e8004153000000000a3e000a1e00823d00806d00811d00011000012400818d00814d10914100051a0004400001ea000000000a1e00823d00806d00811d000110000124000a4000010800013c000a3e000a3a00012a00012c00814d00090600841d00881d00818d0008b200079800095e000942000000000a1e00814d000a3e000a3a00090600806d00811d00841d00823d00881d00818d0008b22011112012310007fa040231000000000a1e00823d00806d00811d00011000012400881d00841d00814d000906000a3c00011d00023d00041d00081d0005261001110005681804111c081100005e00003800d133004913004c13000a3611114100006a0000dc000a12000000000a1e00823d00806d00811d00011000012400881d00814d0009060008fc00030600004400001e0000ec000a3400081e00024010011100010811014110814121111122111100013c00016300115300d163109141000000000a3800011d00023d000526040231000568000a2600000001041d18241101023d14223101011d1021110001de000a36000a24000a32000000000a1e00823d00811d000886000792000432000000000906004113000a1e00823d00806d00811d00011000012400841d0082ad0008fc00030600005c0000260000360000c00000a200079200077a00010814023104023100013c0001a20005381452310c52a12050612052a100097400d26300d2b30002630042b30d42a100000001011d000132000128000906004113000a1e00823d00806d00811d00011000012400841d0001de000a28000a2a000a30,
  0xa4800006d000a3e00811d000110000a3a00012a00012c00823d00806d000124000a4a00010800013c0009a200097400023d0402311402310002ad0001280102ad0008fc0c62a1000a520042b30cc2a10000e300d0e300001a01e0e3000000000a3e0102ad0c62a101023d146231000a1e0082ad0c52a100823d14523101011d00013200012800806d00811d00011000012400d2b3000a5000000001e2b30000ba0000000091930005e0000000000906000a4800006d000a3e000a1e00811d000110000a3a00012a00012c00823d00806d000124000a4a00010800013c0009a200097400023d04023114023100018d01011d0001320001280102ad01023d0008fc1462310c62a100014e0162b300001a0000aa0000e30042b30cc181000000000a4800023d04023100090600041d18041100443300011d000568000526000a3e000a3a01011d00013200012801041d000a1e00823d00806d00811d00011000012400841d1011111814110009d800d51300057e11211100052019a411000000000a3e000a3a00012a00012c01011d0001320001280102ad01023d000a1e00823d00806d00811d00011000012400881d00841d0082ad00818d00814d0009060008fc0008b2000256000a4000010800079800013c00d073000a42004113000a44000a461402310402310001ea000568000a2200407300500700d1331121110001d408814100900700004001a1330010730005501462310c62a12211812212a100015200018800018e0000e315523114d2a10cc1810092b30042b3000000000a1e00823d00806d00811d00011000012400013c000a44000a3e,
  0x6d00011d00014d00023d0002ad00041d000526100111040231000568180411004433000a4a00010800013c0009a2000974004073000a1a000a560009d800d16311211110a14110e18100007801a1630c62a1000a54005007000a5a19941118944100059400900719a411000550000520000a58009513000a5c0041932111910cc2a100094c0009fc0000e300001a00000000811d00011000818d00022e00009001a193000000000a3e01011d000a1e00811d000110000a4800011d00023d00056800823d00806d000124000a560009d811211104023100090600041d180411004433000526000a3a00013200012801041d00d51300057e00052019a4110000000008fc000a4800014d00090600023d040231000a3e000a1e00811d000110000a3a00012a00012c00823d00806d000124000a4a00010800013c0009a2004073000a1a000a5600d16300007801011d00011d0005680009d811211101014d10a14101a163000a5400006d00097414023100018d0082ad0050e3000a4c00014e0052b300001a15523114d2a10000e30092b30cc1810042b3000000000906000a4800006d000a3e000a1e00811d000110000a3a00012a00012c00823d00806d000124000a4a00010800013c0009a200097400023d04023100041d18041100443300011d0005681001110005260002ad01011d00013200012801044d01018d00841d0082ad00818d00814d0008fc11114110d18100051a1051310c52a1000a54006007000126000a4e0041930cc2a10000e300d0e300001a0160e30ce18101a0e318a44100061e000998000000000a1e0082ad0c52a1000906,
  0x1023d0000f20000fa000a681001110005680009d61de81121e81101e9131c0811004913000000000a1e00841d18141100811d000110101111000a36000a3e00823d00806d000124000a660009d82011310055130000d2000906000a5e0007dc01011d00013200012801041d01023d212111222111000572000a6201251304023118041119a41100443300057e000000000a1e00841d18141100811d101111000906000a5e000a3e0007dc00012a01011d00013200012801041d01023d00823d00806d000110000124000126112111006007206231040231000a6400041d00052618041100d51300052000443319a41100057e000000000a60100111000a5e000a3e01023d000906000a1e0007dc00012a00012800012600600720623104023114023114623101011d11211100841d18141100811d10111100823d14123100013201041d00806d00011000012400881d0009ce0056330055130000b40000d2000a6218041100451300463300052001e63319a411000000000906000a5e000a1e000a3e0007dc01041d21a411222411012513000000000a5e000a3e01006d000906000a1e0007dc00012a00012800012600600720606101011d11211100881d1c181100841d18141100811d10111101081d01041d00823d00806d00011000012400011d2221112011110055130058330059130000d20000f20009040125131de81121e81119a41121a4111c0811000136000000000a3e00012801041d0102ad01018d01014d01011d000a1e00823d00806d00811d00011000012400844d00841d0082ad00818d0009060008fc000a3a00012a00012c000a48,
  0x13c000a3e000906000a5e0007dc01018d11114110d18100012a000128000a6e006007000126000a4e000a70004193000a720001ea0052b30000b800411300056804023110513100012c01011d00013201044d01041d0102ad00841d0ce1810001e40d62a10122b300a00722241118a44118041100451300443300061e000998000000000a6e000a1e0082ad0c52a100823d145231000a3e00811d000110000906000a5e0007dc00012a00012c00806d000124000a6c00010800013c0009a200012801023d01018d01006d0008fc2222312162312052310007600052b30008f00000b820a0610122b30009740ce18120e1810001880cc1810000e3000000000a1e0082ad00814d00811d00823d00806d00011000012400818d00051a0c52a110d181109141111141000a3e000906000a5e0007dc00012a00012c000a6c00010800013c0009a200012801018d01011d01006d0008fc10011121211122211112111100115300119300050600008e20a0610121930009740ce18120e18100018810c1810000e3000000000a1e0082ad0c52a100823d145231000a3e00811d000110000906000a5e0007dc00012a00012c00806d000124000a6c00010800013c0009a20102ad01023d01006d0008fc0c62a12062312060612062a114023104023100097400018e000000000a3e000a1e00823d00806d00811d000110000124101111000a660009d8000a6a00011d00023d000568000000000a1e00881d1c181100811d000110101111000a36000a3e00823d00806d000124000a660009d8201131005913005833000906000a5e0007dc01011d00013201081d,
  0xa3e000a1e00811d000110000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a201023d00012800012600600720623104023100407301006d20606100097401014d10a14101011d112111000a7a0008fc222111000506005153221111000176211111001153000000000a3e000a1e00811d000110000906000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a201011d00013200012801044d01018d00841d0082ad00818d00814d0008fc11114110d18100051a1051310c52a1000a7600006d00011d00018d00023d00041d000526000974100111040231000568180411004433000a78006007000126000a4e0041930cc1810000e300d0e300001a01e0e30ce18101a0e318a44100061e000998000000000a7600023d040231140231000906000a3e000a1e00811d000110000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a200006d00097400018d0082ad00814d00818d00051a0c52a10001280102ad0008fc0c62a1000a520042b30cc1810000e300d0e300001a01e0e3000000000a1e0082ad00814d00811d00823d00806d00011000012400818d00051a0c52a114523110d181111141000a6c00010800013c000a3e000906000a5e0007dc00012a00012c0001280102ad01018d0008fc000a6e006007000126000a4e000a70004193000a721402310402310001ea0007e80052b30000b8000a7400018e20e2a12162a12222a10122b3000000000a1e00823d00806d00811d0001100001240082ad00814d00818d00051a0c52a1145231000a6c000108,
  0x806d00811d000110000124000a6c00010800013c0082ad0c52a10005500050070090070000000008fc000906000a3e000a1e00811d000110000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a201006d00012800012600600720606100097401023d206231040231004073000a8200044d098441000463000a7a00014d000a1a00d16308045101011d11211101014d10a14100052c00056010616100d46300d5430000ea00085c000000000906000a3e000a1e00811d000110000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a201006d00012800012600600720606100097401023d2062310402311402310102ad2062a10c62a1000a7a0082ad0008fc000a6e005007000a7e000a8000900700055000018e15523114d2a10150050001a4011007000000000906000a3e000a1e00811d000110000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a201023d00012800012600600720623104023100407308045101006d20606100097410616101011d112111000a7a01014d10a14100052c01044d00844d0008fc0001d41894410051530051630055430054630005060003320000e8222441000a1a09844100056000046300085c000000000a7c100111000906000a3e000a1e00811d000110000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a201006d0001280001260060072060610009740102ad2062a10c62a101018d10e18101011d11211100818d0008fc0d1181000a5c0001880041930000e30cc2a1000000000906,
  0x51a18141100065400d513000000000a92000a94000102000000000a92000592000000000a920003b0000000000a92000100000000000a1e00806d00811d00823d000110000124000a3e000a7a000a8a0009d8000a9000011d00023d000568000000000a3e000a1e00811d000110000a7a00823d00806d000124000a8a0009d8000a6c00010800013c000906000a5e0007dc00012a00012c01011d00013200012801023d01014d00814d0008fc000570000194000a8e004113004153000568000a1a20623122223120a14121214100086e0001960005060009680000000008fc000a8a000a1e00823d00806d00811d000110000124000a6c00010800013c000a3e000906000a5e0007dc00012a00012c000128000a7a0001940009a2000a8c00097400016301014d01011d00814d10011111014121211122211120a14100086e000506005153000000000a6c000906000a5e000a1e000a3e0007dc01006d00811d00011000806d20a0612220612060610008da0008f0000000000a7a000a3e000a1e00811d000110000906000a5e0007dc00012a00012c00823d00806d000124000a6c00010800013c0009a200012801018d01011d01006d00844d0008fc00012611211110e181006007206061000974000a8200011d00018d100111000a84189441000a86000a880000e30cc18100419300d19300009001a193000000000a1e00844d000a84189441000a86000a3e0102ad000906000a5e0007dc00012a0001280001260060070c62a100823d00806d00811d000110000124000a6c00010800013c00012c00d0e300001a01e0e3000000000a1e00823d,
  0xa9e01011d00013200012801018d01014d01006d08606108a061092141000aac0000ee00002000004c00007a000aa800683300400500400700021e000aa20080050003f80080072661810001fe10d1811211810e218100119301619300000000814d00818d10914110d181000aaa10c18112118100025c0011930e218100008e016193000000000a96000a921081511101510001c30001930091c30000980006ec0091930ce18100008e01e193000000000a96000a94000a9a000a92104131000a9e01044d09a44101014d09214101006d08a0610860611101510006e201011d00013200012801018d0000ee00002000001400002e00004c00007a00009a006833000aa00c52a1000aa20a20610a244100015a00011a00039800d073000aa426618110d181000aa601619300919300119300019312118110c181000000000a94000a9a00011a000a9e0102ad01018d0ce1810e22a10001b00c42a1000000000a9200060e00a463000513004463198441000000000a96000a9210815111015100216326614126618110914110d18100025c12118110c1810001c30001930006ec0091930ce18101e193000000000a9a01014d09214101006d08a0610860610102ad24e2a12562a12662a100060a00238300a0e30a20612622a10001e6000000000a9a000a94000a96000a9200076400004600806d00811d00814d00818d00841d000110000a9c00006d00015a00053808906108506109114100915300051a18141100065400005e00d513000000000a94000a9200076400811d00011000841d00818d00814d00806d00030600005c0000060002bc000628,
  0x5131994110015131211810d01810041930041c30091930006ec01e1930ce181000000000a94004133004513004433000998000000000a9a000a9400015a00d073000a9e01011d0001320001280102ad000aa60161930162b30091930011930052b30041930006d40c42a1000000000a94000a92000a9e01011d1021110006e201023d00013200012801081d1c28110000ee0068332422311452310000a600004c0000140000200006cc000110101111111111000ab0000aae01014d09214101006d08a06108606114223101044d0102ad01018d0021630a64410a60612661412661812662a110914110d1810c52a100025c000ab4000ab60161930162b30004600091930052b30041932052a10cc2a10d42a10002b3000000000a9a000a92000a94004005004133000a9e01011d1021110006e201023d00013200012801081d1c28110000ee00683324223114523101041d2424110000140006cc0102ad01018d0ce1810d62a10120e30001b20050e300076a00d26320523122141122144100039800426300014215423100097e000263004513188441000000000a92000a940006e20c52a1000a9e01011d00013200012801018d000ab20120e30ce1810161930162b30091930052b30041932052a10c42a1000000000a9a0c52a10050e300076a00089000011a000000000a9a000a94000a92000a960006e2000a9e01011d00013200012801023d01014d01006d0005760009a200025600915300015a0050731091412090610001cc00031000056a0000ee00002000000a006833000380252141262061002163000000000a9a000a96000a98108151,
  0xac40a20610a244100011a000398004133000abc198441000ac600043300079e00057e0005131994110015131211810d01810041930040e300919300d0e300001a01a0e300008e0ce181016193000000000a9a000a9400015a00d0730c52a1145231000a9e000aa60001520052b300d2b32052312052a1000140000000000a9a000a92000a94000a9e01011d1021110006e2000abe0082ad0c52a100823d14523100818d10d18100814d10914100841d00806d01081d1c28110006cc000110101111111111000ab0000aae01014d09214101006d08a06108606101041d182411000132000a2a10513101023d1422310001280102ad01018d00025c121181000ac0004005004133000abc000ac20001b20d62a10001520052b322141100014219841100079e0005130d018100419300919300008e01e193000000000a9a00400500823d14523100844d00806d00526300d263205061205231221441000398188441004263000263154231000000000a940c52a1145231000a9e01018d000ab20000180120e30ce1810001520052b300d2b32052312052a1000140000000000a9a000a92000a94000a9e01011d10211101081d1c28110006cc000110101111111111000ab0000aae01014d09214101006d08a06108606101041d182411000132000a2a0006e210513101023d14223100012801044d0102ad01018d0000ee00004c00007a0000a60000c4006833016433242411242231145231000ab80a20610a244100011a00039800d0630041330041630003f82661412661812662a110914110d1810c52a1000aba000abc19844100043300097e00d433,
  0x12801041d1081510002fa0001fe242231008007145231004007000140000aa00c52a1000aa6000460000000000a92000a9a000a9400008400005400004c00001400003a000020000a9e01044d09a44101014d09214101006d08a06101023d000ac82022310001fa01011d1021110006cc00011000028e01041d2024111111111011110006e21824111422310001320001280102ad01018d0021630125430a64410a60610a6141109141000aca00413300036a0003d61452312424112661812662a110d181000acc0c52a100014200057e1994110002020015431211811a1441000ace000ad00003980045431884411984410005430d018100419300919301e193000000000a96000063004063088151000000000a9a0000bc0000140001fa000a9e0102ad01018d0ce1810d62a10122e30120e30001b20052e300076a00d263000398004263004543154231188441000263000000000a92000a940006e2000a9e01011d0001320001280102ad01018d14423100431301e3130093130d52a1000ab20120e30ce18120e2a1000460000140000000000a96000a9201014d0a61411091410000c400006009214101006d08a06101011d1021110006cc11111110111100013200012801041d01023d01018d1101510002fa26618110d18100027e000aaa12118110c181000000000a9a000a92000a94000a9e01011d1021110006e21051310006cc11111110111100011001081d1c281101041d18241101023d14223100013200012801044d01018d01006d000a2a000ab008606108a061000aae000abe00806d00818d00823d0082ad00841d10d1810c52a1,
  0x1011d1021110006e2000ad800823d14523100818d10d18100814d1091410082ad00806d01014d09214101006d08a06101023d000ac82022310001fa0006cc00011000028e01041d20241111111110111100013200012801018d000ada004133000adc00014200079e004513198411000513000ade000ae00041930d018120e1811211810011c30000960121c300000000919300008e01e193000000000a9e0102ad01018d0ce1810d62a10001b2000ac20011c30000960121c3000000000a92000a940c52a1000a9e00028e0102ad000ab20000180120e320e2a100014000d2b3000156000000000a96000a9210d181111111101111110151000aaa00027e10c181121181000000000a9a000a92000a94000a9e01044d09a44101014d09214101006d08a06101023d000ac82022310001fa01011d1021110006cc00011000028e01041d2024111111111011110006e21824111422310001320001280102ad01018d00003a00004c00007a000ad20a20610a24412221812222a1000398000ad400413300036a0041630003d61452310003f82424110a61412661812662a110914110d1810c52a1000ad600014200057e1994110002020045431884411984410005430d01810041930041c30091930006ec01e1930ce181000000000a9a000a9400015a00d073000a9e01011d000132000128000140000aa6000460000000000a96000a92000a98000a9a000a94000a9e01011d1021110006cc00011001006d0a206100015a00d0730003980102ad2222a101018d2221810000c400009a00001400006001023d2022310001fa00028e0006e2142231000132,
  0x413300021e00025e000ac6000ac0000000000a96000a92000a9e01011d1021110006cc0006e201023d14223100013200012801006d101111111111000aea08506100806d00004a0000200000ae00002e00000a000aee00633300e1530002f608a0610a6061000aec000000000a92000a9a000a960006e208506100806d00002e00002001011d00013201044d01014d01006d24a061246061266061000aec0004be08914108944125214125a44100028600a1630005fa00a46326206126244100011a000398004163004463110151108151198441000543000000000a9a000a9601044d01014d01006d09214109a44100060a00216300a1630005fa00a4630a20610a2441000398004163004463110151108151198441000543000000000a92000a9a000a94000a96000a9e01011d1021110006cc11111110111100011000013201014d01006d000ac800028e000ae80005760009a200915300015a10914120a06122206100814d00004a00002000e153252141266141002163000000000a9a000a92000a94000a9e01023d000ac82022310001fa01011d1021110006cc00011000028e01041d2024111111111011110006e20001320001280102ad01018d01014d01006d08a061092141000ad800814d00818d0082ad10914110d1810c52a1000ae20a20612221812222a100015a00039800d073000ae4004133000ae600014200079e0045131984110005130d01810041930041c3000ae00091c30ce18100009601a1c3000000000a94000a9e01011d000132000aa60c42a1000ae0004193000000000aaa10c181000000000a9a000a92000a94000a9e,
  0x41331101510001330006e214223100012801041d01018d00006000002000001400002e00009a0000c4000ad40002fa000aec00019e242231000aa00a60612661810051631452310c52a12052a1205061205131000adc00025e000000000a96000a92000a9a000a94000a9e01011d1021110006cc000110000af00009d80006e201081d1c281101023d1422310001320001280102ad01006d0001de005133000af408506100806d0000ee00002000001400002800004c00683324223124a0612460612660611452312052310001fa004133110151000133144231000af626206100039800426300a2630d62a12562a10001520c52a12052a100d2b3000140000000000a96000a9a000a94000a920006e2000a9e0001de0051330009d80001fa0041331101510001331041a12051a101011d0001320102ad01018d0021630020e30d218125218124e2a10001520161930c52a100023c000000000a9a000a94000a96000a92000af0000a9e01011d1021110006cc0001100001de0051330009d80006e201023d14223100013201014d01006d00057008606108a061092141000178000af200806d00818d00823d0082ad2050611452312052310c52a12052a100011a00413300021e00025e000ac6000ac0000000000a9a000a94000a96000a92000af0000a9e01006d01011d0001321021110006cc00011000057008606101014d09214108a0610001780001de0051330009d80006e201081d1c281101023d1422310001280102ad01018d0000ee00002000002e006833000aec2422310a60610005882662a11452312052312050610c52a12052a10001fa,
  0x10815110c1811041310001c3000b04000b06000000000016000a9e01011d00013200012801018d1452a10c52a100d0e300046001a0e30ce181000000000a9a000a96000a9800006d00039800018d1081510001fe00800700000024e2a12662a10004e6000000000a9201041d18241101011d0001320001280064330005d20005b4000000000a9a000a96000a92000a94000a9e01011d1021110006cc0001100006e201023d14223100012801041d0102ad01006d000af00009d8000af82022310001fa004133110151000133000afe08506100806d0000600000200000140000c40002fa24223124a061246061266061145231000b002220612222a10001e600014000a0e300015624e2a100d2b30c52a1000000000a94000a9e01011d0001320001280102ad01018d0021630020e30d218120e2a124e2a10001400c52a1000460000000000a96000a9a000a94000a92000a9e01011d1021110006cc000110000af00009d801023d000af82022310001fa0041331101510001331081510001430006e200013201018d01006d000570000afa0082ad0c52a1000afc0a206122218100015a0001a800d073000000000a9a000a96000a94000a920006e20082ad0c52a100823d14523100818d00806d000a9e01014d01011d00013200057009214101006d08a06100028e0009d80001fa00413311015100013310815100014300019e000adc00516320d1812050610002bc0001a8000000000a9a000a94000a96000a92000a9e01014d000af001011d0001321021110006cc00011000057009214101006d08a061000af800028e0009d801023d2022310001fa,
  0xe153000000000a9a000a92000a94000b0200006d00039800011a00015a00041d0002ad00023d00018d000a9e01011d1021110006cc0001100006e201041d18241101023d14223100013200012801018d01006d0009a208606108a061000b1000818d00823d0082ad00841d1452310c52a1000b12004007000142000b0800057e0041331814110009d800079e11111110d1810045131984310005130d01810040e300419300d0e300919300001a01a0e30000900161930ce181000000000a9a000a94000a9e01006d00015a0009a208a06108606100011a01011d00013200012801018d0001e600014000d0e300d2b300001a01a0e3000a500ce181000000000a9a000a96000a92000a94000a9e01014d01011d1021110006cc000110000b0200006d00015a0009a209214101006d08a06108606100039800011a00081d00041d00018d01081d1c281101041d18241100013200012801044d01023d01018d000b0e00400700014200015c000b080000c600057e00068e0000f001e83300d8330041330041632428111c18110009d800097e0003f81111110045130a644126618119843118944110d1810005130d01810041930041c300004e00919300007c0006ec0161930ce181000000000a9a000a92000a94000a9e01014d01011d1021110006cc000110000b0200006d00015a0009a209214101006d08a06108606100039800011a0002ad00023d0006e201023d1422310001320001280102ad0001e60c42a1000140000b0a000b0c0041330041c30003d6000b06000000000a96000a9e01014d09214101006d08a061000b0200018d0102ad110151,
  0x2661812662a110d1810c52a1000b220cc18100c005008007188441004513000abc00061e000000000a94000a9e01011d00013201018d0040e300419300001600d0e300004e00919301a0e301e1930ce181000000000a9a000a92000a94000a9e01014d01011d1021110006cc000110000b0200006d00015a0009a209214101006d08a06108606100039800011a0002ad00023d0006e201023d1422310001320001280102ad0001e60c42a1000140000b0a000b1e0041330041c30003d6000b06000000000a9a000a94000a96000a92000a9e01023d14223101011d1021110006e20006cc000110000b020002ad00023d00014001006d00006d00015a0009a208a06108606100011a0001e6000b0a01014d09214100d073000010000b1c00018d0102ad11015110815110c1811041310001c3000b060005d20005b42025110002f8000000000a9a000a92000a94000a96000b0200006d00039800011a00041d000a9e01011d1021110006cc0001100006e201041d18241100013200012801014d01006d000b1408506100806d000b16000b1a24241124a061266061000b18004007000142000b0800057e0041330041631814110009d80003f81111110921412521410004be08914100000001011d1021110001320001280003d6000b04000000000a92000a94000a9a00806d000b020002ad00006d00011a0001e600001600023d000140000a9e01006d01011d000132102111000b160006cc0001100006e201023d1422310001280102ad01018d24223126606114523100a0e30ce18124e2a10004600c52a1000000000a9600806d00004a086061246061,
  0x452312422310005d20003d6000b1a0005b42025112021310002fa00036a000000000a9a000a92000a94000a96000a9e01006d01011d01014d0001321021110006e20006cc000110000b0200006d00041d00011a000398000b2608506100806d000b16000b2a000b28004007000142000b080000c600413300416300068e0009d82660611011111111110003f80921412521410004be089141000000000a9600806d00004a08a06124a06100e153000000000a9a000a94000a92000a96000a9e01011d1021110006e2000b2608506100806d000b020002ad00023d0001400000a800006d00011a0001e600001600004a01006d000132000b1601023d14223100012801018d000b1800e15300e2b30a60610ce18100a0e3000000000a9a000a92000a94000b0200006d00039800011a00015a00041d0002ad00023d00018d000a9e01011d1021110006cc0001100006e201041d18241101023d14223100013200012801018d01006d0009a208606108a061000b2400818d00823d0082ad00841d1452310c52a1000b12004007000142000b0800057e0041331814110009d800079e11111110d1810045131984310005130d01810040e300419300d0e300919300001a01a0e300009001e1930ce181000000000a9a000a92000a96000a94000a9e01014d01011d1021110006cc000110000b0200006d00015a0009a209214101006d08a06108606100d06300039800011a00044d00041d00018d0006e201041d1824110001320001280102ad01018d000b20004007000142000b080000c600413300416300068e0009d800048e0003f8242411101111111111,
  0xa9e00012801023d000126006007146231000b400102ad0c62a10162b3000b3e01006d01011d01014d0005f0000b4226606108506110a14111211100052a1261410911410891410091532662311412312662a101018d1261810005ba00011010e18100001400007a00014e000b4400011a0003980006e60052b30cd2a10010e30090e30e12a10001e6000000000a92000a9a000b3e0850611412310006e40a10610001fa0010e32012310cd1810052b3000000000b32000a940102ad0c62a101023d1462310001280062b300e2b32062312062a1000140000000000a940000a60000a800023d0002ad000140000000000b34000a9a000a94000b30000b32000a96000a9e00012c000b3a00811d00814d0001100009a200015a00006d000b3c0005e4000570000246111141109141009153000000000b30000a9600011001014d01011d11211110a14100052a00052c000246111141109141009153000000000b34000a92000a9a000a94000a96000b30000b32000a9e00012c00012801011d01006d00004a000b360006e20005e400e15300067e000b380009a200d15300015a11114110914100006d0004be00000a101111000714252111266111205061000220005073000256000000000a920001060006ca000000000b30000a9601014d01011d1121110005ba10a1410005f000052a00011000052c126141000246111111109141009153000000000b3000012a000000000b3000010a000000000b2c000b2e00806d00811d00823d000124000110000000000a92000a9a000a94000b2c00076401011d01023d01041d0001280001321021110006e2,
  0x26c0051930e1181000000000b34000a9a000a96000a92000b32000a94000b30000a9e01014d10a14101011d11211100052a000b3e0005f012614109114108914100915301041d000b4a004005000ad000015a00012800012c00000c00e07326641118141101023d2662310003980040070005ba101111000110000b4c0002ad00041d00044d000516000b0800014214c2a100413300416300057e00078419a41100c00500800718844100451300006201a51300d513000000000b32000b34000a9a000b30000a94000a92000a96000a98000a9e01014d10a14101011d11211100052a000b3e0005f012614109114108914100915301023d000b4a004005000ad000015a00012800012c00000c00e0732662311412310102ad2662a101044d26644101041d26641101081d26681101006d0008060850610003980040070001260060070c62a114623101018d1261810005ba00011000001400021a0006f000015200014e0052b31081510cd2a10080070010e30001fe0e1181000000000b34000b30000a96000a9a000a94000a9e01014d10a14101011d11211100052a000b3e0005f01261410911410891410091530005ba00011000012800012600600700012c0102ad01023d01006d000b40000b422662312660612662a1141231085061000b48000b462062312060612062a10001fa0001400001e60007e4000000000b34000a96000b30000a9a000a92000a9401011d01014d0005f001023d000128000126006007000b40000b422662310005ba00011000006d00023d00011a144231000516000000000a96000b30000b32000b34000a9a000a92,
  0xa9a00011a000b3e000b5a00806d0890610850610082ad0cd2a10010e30090e30e12a10001e6000000000a92000b34000a9e000128000b3e000b5a00806d0850610006e200012600600700001800014e000000000b34000a92000b32000a96000b3e000a9e00012c00004a000b540006e200e153085061000b56000b58000000000a94000a9a00000a00000c00006d00015a000000000b34000b32000b30000a9a000a9400012c00012801006d00071400080600015a000000000b30000b34000a96000a9a000a92000b32000a94000b3e000a9e00012c00012801044d01041d0102ad01023d01018d01014d01011d1121110001260005ba10a14110e1810005f000052a0060070001101261411462310c62a1089141091141009153101111000b4a004005004007000ad000015a00000c00e0732662312664112664412662a1141231181411099441000b4e2062312062a1000b5000041d00044d000516000b0800014215423114c2a100057e0002b319a4110004600cd2a1000b520045131984311884410004c30000e60094c301a4c3000000000b3000006201a51300d513000000000b32000b34000a9a000a94000a96000a98000b30000a92000b4e000a9e0102ad01011d01014d0005f0000b4a004005000ad000015a00012800012c00000c00e0732662a101044d26644101041d26641101023d26623101081d266811000b3e01006d00080608506100039800400710a14111211100052a1261410911410891410091530810710005ba10111101018d12618100011010e18100004c00021a0006f01081510080070001fe222181012193,
  0xa94000a9a000a92000b64000b3e000b5a00806d0850610006e2000b6200400500823d000628000ad000039800021a000a9e01014d10a14101011d11211108107100814d09114108906100881d00844d00841d00818d00811d01018d2221810e118100026c000000000b34000a9a000b32000b30000a94000a92000b5a00881d000b3e00806d0850610006281c181100811d00011000814d00818d00051a0006e2000b6200400500823d000ad000039800021a0059130000fa0810710003b60000f200841d1814110055130000d2141231005633000a9e0102ad0001280001260060070c62a101023d14623101014d10a14101011d11211100844d0994410911410890610082ad01081d01044d01041d01018d000152000b5c016833000a280052b31de81119a4110cd2a10001f6000200012913000202000a100090e31221811a24111e28111a24410040e30001420005a60d0181198431188441000543000000000a92000b34000a9a000a94000a9e000128000b3e000b5a00806d0850610006e200012600600700823d00062814123100811d0001100890610082ad00012c0102ad01023d01006d000b602062312060612062a10001fa0001400001e60007e4000000000b34000a9a000a92000a94000a9e0102ad000128000b3e000b5a00806d0850610006e20001260060070c62a101023d14623101018d10e18101014d10a14101011d11211100823d00062814123100814d09114100811d0001100890610082ad00818d000152000b5c000b4400011a000398000b5e0052b300d2b30006e620123100014000007e00023a2212a10011c3,
  0x1011d0006e211211100814d00818d00051a00d513000520000000000a92000b34000a9a000a94000b32000b7000006d00011a0002ad00023d000a9e0102ad000128000b3e000b5a00806d0850610006e20001260060070c62a101023d14623100823d00062814123100811d00011000012c0001400001e6000a5000d2b3000b5e00001a01e0e3000000000a9a000b30000a94000a92000a9e01018d000b3e000b5a00806d0850610006e210e18101011d11211100814d00811d00818d00051a00062800011000823d01041d000b62004005000ad000015a00039800021a000b64000b6e00519300008e01219301a193222181222411000b68000142004133000b6a00419300079c1984310d0181000513000000000b34000a9a000a94000a92000b6c000b3e000b5a00806d0850610006e2000b6200400500823d000628000ad000039800021a00015a000a9e0102ad0001280001260060070c62a10890610082ad00012c0cd2a1000b66000b68004133000b6a19844100043300079c0005130d01810040e30090e300001801e0e3000000000a94000a9a000a92000b30000b64000b5a00841d000b3e00806d08506100062818141100811d00011000814d00818d00051a0006e2000b6200400500823d000ad000039800021a0055130000d2000a9e01011d11211101044d22244121a441012513000000000a92000a9a000a94000b62004005004133000b3e000b5a00806d0850610006e200823d000628000ad000039800021a00015a000a9e00451300443300079c000000000a9a000a96000a98004005000ad00003980040071081510001fe008007,
  0xa94000a9a00015a000000000b8a000b86000b92000b94000b32000b88000b7a000a92000b90000b82000b30000a96000b8c000b8e00080600e0730450610001240006e22662310005f0000000000b84000b3400012c000000000b84000128000000000b8401023d000000000b8401014d000000000b8401011d000000000b8401006d000000000b82000b7c000000000b82000b58000000000b82000a94000764000000000b7a00806d00811d00823d000110000124000000000b34000a92000b32000a96000b7a00012c00004a000b580000a6000b7e0006e200e153045061000b56000000000b30000a96000b34000b7a000b7c000b5800012801023d01014d01011d0001260005f0006007000b42000b56266231000124000000000b30000a96000110000b380005ba000000000a9a000a92000a94000a9e01011d01018d000b3e000b5a00806d00811d00814d00818d0850610890610001100006e200051a11211110e181000b7000006d00018d00044d00011a000398000b72000b68000b740045131984410005130d01810040e3004193000b760090e30cd18100d193000b78000000000b3001a193000090000000000b34000a94000a92000a9a000b7000006d00011a00039800018d000b7400044d000b72000b680045131984410005130d01810040e3000a9e0102ad000128000b3e000b5a00806d0850610006e20001260060070c62a100012c00001a01e0e3000000000a94000b32000a92000b30000a9e01041d000b5a00811d00011000841d000b3e00806d085061000628181411000128000b7000041d000b7200014200057e19a411,
  0xb9e000b9c000b98000ad0000000000b9c000a9a004005000000000b9a000b82000b84000b80000000000b9800006d000000000b96]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ms_ok : ∀ I : Fin 256, ms.testBit I.val = true →
    ((∀ a ∈ toSet I.val, ∀ b ∈ toSet I.val, ¬ adj a b) ∧
      (∀ u : Fin 8, u ∉ toSet I.val → ∃ a ∈ toSet I.val, adj u a)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prog_ok : check ms 200 prog = true := by decide +kernel

end PEqualNP.Outside.L_meta_137993

open PEqualNP.Outside.L_meta_137993 in
theorem PEqualNP.Outside.L_meta_137993 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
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
