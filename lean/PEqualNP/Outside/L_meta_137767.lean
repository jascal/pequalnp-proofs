import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137767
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

def adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance adjDec : DecidableRel adj := fun a b => by unfold adj; infer_instance

/-- The maximal independent sets, as a 256-bit mask over vertex-set masks. -/
def ms : Nat := 87792850665602123575321536149846722215936

/-- The resolution refutation: 200 tokens of 24 bits per number. -/
def prog : List Nat := [
  0x812b01818b02011b03b12f00000000812b01818b02011b03312f00000000812b01818b02011b02b12f00000000812b01818b02011b02312f00000000812b01818b02011b01b12f00000000812b01818b02011b01312f00000000812b01026b02011b03212f00000000812b01026b02011b02a12f00000000812b01026b02011b02212f00000000812b01026b02011b01a12f00000000812b01026b02011b01212f00000000011b00812b02011b03812f00000000011b00812b02011b03012f00000000011b02011b03881b03f11f00000000011b02011b03881b03711f00000000011b02011b03881b02f11f00000000011b02011b03881b02711f00000000011b02011b03881b01f11f00000000011b02011b03881b01711f00000000011b02011b03045b02e11f00000000011b02011b03045b02611f00000000011b02011b03045b01e11f00000000011b02011b02826b02511f00000000011b01818b02011b03b11f00000000011b01818b02011b03311f00000000011b01818b02011b02b11f00000000011b01818b02011b02311f00000000011b01818b02011b01b11f00000000011b01818b02011b01311f00000000011b01026b02011b03a11f00000000011b01026b02011b03211f00000000011b01026b02011b02a11f00000000011b01026b02011b02211f00000000011b01026b02011b01a11f00000000011b01026b02011b01211f00000000011b00812b02011b03111f00000000011b00812b02011b02911f00000000011b00812b02011b02111f00000000011b00812b02011b01911f00000000011b00812b02011b01111f,
  0x3045b02945f00000000011b00812b01026b03045b02145f00000000011b00812b01026b03045b01945f00000000011b00812b01026b03045b01145f00000001818b02826b03881b01728f00000001818b02011b02826b03428f00000001026b01818b02826b02228f00000000812b01818b02826b03128f00000000812b01818b02826b02128f00000000011b01818b02826b02028f00000000011b01818b02826b00028f00000000812b01026b02826b03881b02726f00000000812b01026b02826b03045b03e26f00000000812b01026b02826b03045b03626f00000000812b01026b02826b03045b02e26f00000000812b01026b02826b03045b02626f00000000011b00812b01026b02826b03826f00000000011b00812b01026b02826b03026f00000000011b00812b01026b02826b02826f00000000011b00812b01026b02826b02026f00000000011b00812b01026b02826b01026f00000001818b02011b03881b03718f00000001818b02011b03881b02718f00000001818b02011b02826b02518f00000001818b02011b02826b01518f00000001026b01818b02011b02218f00000000812b01818b02011b03918f00000000812b01818b02011b03118f00000000011b01818b02011b03818f00000000011b01818b02011b03018f00000000812b02011b03881b02712f00000000812b02011b03045b03612f00000000812b02011b03045b02e12f00000000812b02011b03045b02612f00000000812b02011b03045b01612f00000000812b02011b02826b03512f00000000812b02011b02826b02d12f00000000812b02011b02826b02512f,
  0x3045b03881b02681f00000000011b03045b03881b01681f00000000011b02826b03881b02d81f00000000011b02011b03881b03481f00000000011b02011b03881b00c81f00000000011b01818b03881b03381f00000000011b01818b03881b02b81f00000000011b01818b03881b02381f00000000011b01818b03881b00b81f00000000011b01026b03881b03a81f00000000011b01026b03881b03281f00000000011b01026b03881b02a81f00000000011b01026b03881b02281f00000000011b01026b03881b01a81f00000000011b01026b03881b01281f00000000011b00812b03881b02981f00000000011b00812b03881b02181f00000000011b00812b03881b01181f00000000812b01026b03045b03881b02f46f00000000812b01026b02826b03045b03d46f00000000812b01026b02826b03045b03546f00000000812b01026b02011b03045b02446f00000000812b01026b01818b03045b02346f00000000011b00812b01026b03045b03046f00000000011b00812b01026b03045b00846f00000000011b01026b03045b03881b03745f00000000011b01026b03045b03881b02f45f00000000011b01026b03045b03881b02745f00000000011b01026b02826b03045b03545f00000000011b01026b02826b03045b02545f00000000011b01026b02011b03045b02445f00000000011b01026b01818b03045b03345f00000000011b01026b01818b03045b02b45f00000000011b01026b01818b03045b02345f00000000011b00812b01026b03045b03945f00000000011b00812b01026b03045b03145f00000000011b00812b01026b,
  0x119300000021218120e18122218100018d00818d22618100001c0021930000000e11810d11810cd18100119300000000006201219300000001011d00011a01045d01026d01012d08626108a26108245100a00500010a00600700011c00000001011d00011a01045d0051530058530000140121530000d001e85320a451004853080451000000000102001c1100000000a00500a00700000000002201a19300000000888d00828d0cd88114d281005a8300000010c18100012800c00700000000081d2228110000e201081d00000011018101000500000002200522245100000001018d00012201011d11211110e18101200500e00700000000e0050ce18100000000c0050cc18100000001e0051de8110000000060050461210000000001080021110000000040050442610000000001020018110000000110051111110000000001020011110000000000fc00081100000008826100800500000001c8110dc88100489300000005000b00200700000005000b00200500000004800b00100900000004800b00100700000004800b00100500000004000b00000900000004000b00000700000004000b00000500000001818b02826b03881b03588f00000001818b02826b03881b02588f00000001818b02011b03881b03488f00000001818b02011b03881b01488f00000001818b02011b03881b00c88f00000001026b01818b03881b02288f00000000812b01818b03881b02188f00000000011b01818b03881b03088f00000000011b01818b03881b01088f00000000011b03045b03881b03e81f00000000011b03045b03881b03681f00000000011b,
  0x8800013800009000e2c30001600942610882610002c300000000008801012d01011d00011a0000a201045d00013800014e00010a00011c00015600e4d301088d01081d01028d01026d01018d0000d60000760000100000700000300000f820a26120626122226100600702200500227300013200012400015c08045121a45122645101a00700011e00e89300e98300e91300ea8301e00721e88121e8110001100001441c081121211122611100010c00489300014a0121530001120009830d018120e28122628100013e00013a00015e20145108145110111100515300000000011200014020d28121111100119322128100000000015600015a01a00721a4510884510984510004d30000000000fc00011e00e89301e00721e88100089300015821e8111dc81100000000481300010c00000019a45101a00500000021626100014c09426100000001600501600700000001018d01012d01011d2121112121212121811101110501210d01810041a300000018245120245100e4d30804510884510984510004d300000005626115626121626100e2a30842610002a300000000011000489300010c0cc8810d4281000a8300000000011210111100519300000000013a0001080001340000e21c1c1100519301011d01081d01088d0058931011110000ec01289300811d1de81121e8810de88121e81100003000007000001c01e89300219326611112611122611100e91300e9830001440000000001421cc8811dc8811c081100089300000000011000489300010c0049130cc88100098311011100000000013c00519312118110d181111181,
  0x1011111c181100591300000001028d22628101018d21218122228120e28101011d00011a00013801081d1c281101219301291300010a00013e1e681100600700011600013200012400e15300415310011122611100015e2011111011111c181100591300000000017c0000fe00017e00447304446100400500000018845118446100047300000005846119845100447300000000011e00e89301e00721e88121e8110cc8811cc88100011000489300000000015600012621a45101a00700011e00e89301e00721e88121e8110cc8811cc8810001100048930000000000aa00008801011d00011a00013801045d00015600e6530000a200e4d300009000e2c300008a00e29301088d01081d01046d01028d01026d01012d0000d60000cc0000b800009a00007600016200016a22226102200500017421a45101a00700011e00015a00017001e00700011021e81100000000016e00017201a00700015a00017000045100000005a46121a46100e4e30584610484610444610004e300000000011e00e85301e00700485321e8111c081100000000016c00045118045100447300e47305a46100011c01a00700010a00011e20281100e8531c08110048530000000000fc00015a01a00705a46100e4730044731884511984510004d30000000001560001681542610542610042c30d42812222810220050001640001660000fc00015a00427301a00700e27305a4610000000002930002c304826114826100016600012600016400000000045118045100465300000000015620245121a45100010a01a00700011c00011e00e27301e00700427321e811000110,
  0x11000011100045121e81122281120281121211120a45121a451002c5300010a0121532264512268112261110001960d018100038300e38300012410612100013200600700000000011600008801011d21211101081d20281122281121e81101018d0000d620e18100013e00013a01289300019220111122111120d18121d81100189300000022688120d8812218810011930000000001401011110814510051530000001542811482610002c30000000cc28114c2810042a30042930001180000fc00010000000000008801011d00011a00013801088d01081d01046d01045d01026d0000d60000aa00009a00015201600500015600e65300017600017800018a08045108845109845100065309426122226102200500017a01a00705a46121a46100e4730844610004730000000000d600008801045d01081d01088d01011d00011a0001760001780001860001380000a200015600e4d30000cc00018801a00700011e00017a00e8530220050048532228811cc8810000000001860000aa00008801011d00011a00013800e65301046d00009a00007e05a46121a46100e47300e6630001840000000000fc00045100000000008801011d00011a00013801088d01081d01028d01026d01018d0000cc00001c0000100000300000f800017c00018000016618045114c2810044730044d320e2812222810484610444610cc8810cc18100066321e881212181154261002a8320a26120626122628100018222618100e8530048531c081120281122681100010a00013a01291300011600600700013200012400e15300415310011122611100015e201111,
  0x1a000e19301200700419321211110011100000000019a00018c00008801011d00011a00013801088d01081d01046d01045d01028d01026d01012d0000ae00009000007e00006a00001000008c00007000006e00004a0000f800010000011000011100045121e81122281120281121211120a45121a451002c5300010a01215322645122681122611100011c00019600019c00e1c300e1a30120070001a000e38300e2c300e2a30001a20001a420626100600700013200e0071ce88120e28120e88100ea8300e9830001ac0000000001aa14c28110c1810043830000000001a60001a8154281000383000a831101811dc8810049830000000042c30042a300438300400500400900012c0080090000000002c30001c31542811101810043830000000001180042a30041a315426114826110c1810002c30000000cc1810d01810001c300019e00000001012d00011c01028d01026d14626114e28100600700e00700013200000000e3830003830d428120e28100e00700013200600718646120626120646100e66300011808826114826118846100466300000001012d00011c00012410612100013200600700000000008801011d00011a00013801028d01026d00009000008a00007600008c05626115626121628121626100e2a300e27300e29300e2c300018e0001540001900042c30d42810002c304826100029300427300019800000000008801028d21628100013800009001026d15626100e2c300008c21626105626100e2a301011d00011a00008a00e29300018e0001540001900042c30d428101081d01045d01012d0000ae00001000006e,
  0x1012d00011c01011d00011a00013801046d01045d01028d01026d01018d0001be0001c00060070001320001c40001c60d428120e28100e0070120072121112121212121811001110cc1810041330001a30441210000000001c200038314c28100000001018d0d018100015020e18101200700e00700000001028d01018d20e28100028300e0070cc18101200721218100000000013801046d01026d1864612062612064610001b800e66315426114426114826100415300066309846100000018a45120a26120a45120a46100e47300e66315426114426114826108045100066300017c0000001ce88120e18120e28120e88100ea8310c1810d42810dc881000a830000000001ae00019a00018c00008801011d00011a00013801028d01018d01012d00009000008a00001c00006e0000520001b200010a00011c0001b000e2930042930001b600019c00e19300e32300e38300419300e2c31001112121110120070001b800600700013200e00720e18120e2810001b400000001026d01012d2062612061211542611442611101210003230000000001ae00008801011d00011a00008a00001c00019a00018c0001b200010a0001b000e29300429314065101012d00011c00013801046d01045d01026d0000b80000a200009a00007e18a45120a26120a45120a46100e4d300e47300e4e300e66314426114826108045100017c0001840004e300000001011d00011a01026d14c28115428100019000038320a26111018100019c00419300e19300000000011a10211120211100e19310011100419300000001026d14a26101011d00011a00019c,
  0x13300000001012d21212100015010412100013300000001011d00011a01028d01018d0001a000e00700e29300e38320e18120e2810042930001b400000001028d01012d0001c40001330001931041210cc28121212120e28101200700e00700000001012d00011c01026d01018d00419300413300400500011804412100400920a26120626121212100800500800900600701200700012000013220e18100e0070000000000fc00011a2021112024511c281120281100e85300e9130001d80884510001530008531101111dc8110049130000000000fc0041530048531101111dc81100091300000000019a00018c00008801011d00011a00013801045d0000aa00009a00007e00007600002400001000000600006e00005200004a0000f80001ae0001ba0001d400010a10211120211120245100e15310011108045100415300000001011d00011a00013801046d01045d01026d01012d00011c0001d200019c14a26118a45120a4510001be00e65308045100016600000001012d00011c01011d00011a00013801026d01018d00e15300e13300e1a30001d014a2610001a00120072121112121212121810001501001110cc1810041330001a304412100000001012d00011c01011d00011a00013801088d01045d01028d01026d01018d00e27300e31300e32300e3830001c80043131001110001bc21211101200700e0070001cc0001ce20612100600700013218a45120a45100e6530804510001660000001101211041210003230000000001ca00013200600720626109426105426100427300000018a45120a26120a45100e653094261000166,
  0x18a45120a4510001be00e65308045118045100465300000001011d00011a00013801081d01046d01045d01026d01012d0000fc0001f000e1530001da00010a00011c00e1330001f400600700013218a45120a45120a4610001f200e4730001800000000000fc0000fe01026d01012d2062612061210001180001e400413300000014a26118a45120a26120a45100e6530942610882610984510006530000000000fc01011d00011a00013801046d01045d01026d01012d10211100010a00011c00019c14a26118a45120a26120a45120a46100e47300e65300018009426108826109845100065300000000008801011d00011a00013801046d01045d01026d01012d0000cc0000aa00009a00009000008a00001c00001000000600006e00004a00003000019a00018c0001d60000fc0001ec10211100010a00011c00019c14a26118a45120a26120a45120a46100e47300e6530001800942610882610984510006530000000000fc01011d00011a00013801081d01046d01045d01012d00e1530001da00010a00011c00e13300e1a30001e80041530001ea18a45120a45120a46100e47300018000000001012d00011c0001e42061210060070001e201200701011d00011a00e1930000fc0001380001a000013200e2c30001de0001e000000001012d00011c01011d00011a00e1930000fc0000fe00013801026d0001dc0001e20120070001e42061210060070001e608426120a2610001a000013200e2c30001de0001e00000000000fc0000fe01026d01018d00013300400511018100400720e18100010e00e00720a261000132000000110121104121,
  0x5012100032300000008426114426104426100427300000008945108526100900500500500500700000000011621211100020401291301215300020a00020c00020e1dd88100585300591308945111118100115300000000011000011100045121e81122281120281121211120a45121a451002513012913012153012853012c1322681122611122645126618126646126688100011600020400020a00020c00020e1dd8810058530059130894511111810011530000000019130018531111110894610051530000001011110814510051530000001211110a14510051530000000dd8811dd881005893000000001c130018931994611cd881005c1300000020111122111121945121d811001c1300000000008801011d00011a00013801046d01045d01026d01018d01012d0000cc0000aa00009a00007e00007600005a0000400000240000100000060000520000300001ee0001220001f600020010211100010a00011c00019c20a4510001f800018600000001011d00011a00013801081d01046d01045d01026d01012d00e1530001fc00010000011000045120281120a45100010a00013200011c00600700e16314626118646120626120612120646100e32300e66300e5230001180001fe0041630001b811012110412100466300052319846100000000011800010e08426100400700000001011d00011a01045d0001fa00010a20211120245110011108045100415300000001011d00011a00013801046d01045d01026d01012d00011c0001f800013200600714626120612100e27300e31300e3230001c00043130001cc0001ce00000014a261,
  0x124d301e9131ce8810000000049130001121111110d118100023200415300d15301e153000000000224000112088261000230012c13001c131dd88121d88100022a0000000002240882610842611de81121e8810de88100022c1dd8111cd8810018930018c301e89301e8c30048930001580cc8810008c300000021211121111101251300151300000000022408826109426100011200010400022614626118646120646109846100066301e66300022800500500500700900701e91300d91310d18100011400d0070000000002200002220048930001580cc8810008c300000004546118546114526100d66300000001247300147304546118546120546114526110512109846100d91300066301e91300d6631de8111ce8810126630002220128a321628100489300015800d8a30cc2810008a300000020626121626120526121526101266300166300000000d8930128930ce1811ce88101e89300000000d8c301a8c30ce1811ce88101e8c300000022245121a45120245120a45100011a21e811002c53012c1301285322681122645126612126618126626126646126688126611100021210011100021c20181121945122145121d811001c1300000000011600021a1c18110814510058530000000001160048130001040002140058531dd8110002181e18110000000058531cd88100010a00011c0002060018530128930494611894611492610ce18114e2811ce88120e8810054730052731dc8811cc88101247301e2732062612061210002160008a301e8a30018a310512100515300513300532301e15301e13301e323004153004133094261,
  0x8426118446100445300000001e1930091930000000091a301e1a30000000ce1810de88101291301289300991300020800000000011221211100020a01215300000000011200010400021400011a00010a00011c00023e19946105946100547301247314626118646120626120612120646100024410011111012110412121211101255300555310d1811111811051210011930011a30121930ce18120e18101e1a310c1810001a300000000024211118110512100113301e13300413304412105012104826105426105846100032300066301e32300932301e66300d66315528100000000515300513300516301e15301e13301e16300415300413308426108826105012100016300000000011200011a1011111c181108145100020c0058530059130121530128532121111de81110011101e91300491300000000011200011a00010400021400023c10011121211101251301215300151300515311111100000000011200010a00011c00023a1111110d11810511210051530051a300519300513301215301e1332121210d218121218100413301e1a301e1930441210501210041930001a30cc18100000000491300010a00011c0015130125132121210d21812121810002381dd8810002080058530128531de81121e88101e91301e89300591300489310d1811051210cc8810d01810011a300113301e1a301e1330001a3004133044121000000009913001c1301e913012c131de81100000000011200011a20145121945120945122145100010400021400022e10011100491300023400115301e1530041530002320cd1810dd8810014d3009913,
  0x1046d01026d08546108526104512124646125a46126646125626100a6630026632222612228111c0811004c5300491300026401e91300026600025a00025e14426104426100466300000025e81124281100ac530000001de8111c281100ac5300000001011d01018d01045d01046d01081d01088d00021000011a00013801028d01026d01012d20a45120245121a45122245100010a00011c00019c00021e1c08110002582264510021530028530024732121112521112521212521811de81125e81120626120646124646110011100011200025000491301e91300025a00026004546110512100025e00000000010401018d2121810d218101011d00011a00500500025e10d18111118100024e00024c0041930001500cc1810001a300000001018d2121810d218101011d00011a00d9131dd8110099130d118100025c0001500001a30cc18100419300d19301e19300000000d1a301e1a30000000001121011111c181100d91300000000011a00010a00011c0002560021530028530024730024d321211125211125212125218125e81125e88124646124626124e2811001110001120002360049130002400001040002460002141a145100025404512100500500000000011a00010a00011c2661212661812662612662812664612668812661112668110001120002360002400001040002140002461a145100024810011100491300025404512100500500000000010a00011c00547301247320626120612120646100024212118110d18111118110512100025000025200024e0041930cc1810d01810001a300024c0000000d218100024a000000,
  0x1111111011110001120002820002840121a30ce18120e18100024c0cc1810001a300000010d1810091a30011a30001a31211810cc18100000000419300919300024e0ce1810de8810021a301a19301298326688100026e1c28112028111c081100485300498301e85300998300d8531dd88100000011111110111120612122212100012300027e0121a30021a30011a32661211211210000000ce18120e18100024e0d018100419300000004412104446104426120612122212120a46121a46121626100256301266326626126645100026e14926120926118945100566300000001e13300913300000001011d00011a00013801018d01012d2121112521110521212121212521210d218121218125218110011100415301e15300027610111110d18111118110512100024e00024c0041930001500cc1810001a304412100413301e13300913300000001011d21211110011100415325211100011201046d01045d00d15300027424a45124a46100027208546100000001026d01045d01011d25211100011200026e21211110011101018d25218100011a01081d0002680002722424510002701de81125e81121e8111c081100491301e91300026a00000008145108945100010400900500500500500700000000a8530028530048532228111c081100000026626126645108145100021400010400000025e81124281100a85326681100000000011201012d21212105212101011d00011a00025a00010400026000500504412100413301e13300d13300000001011d25211100011221211110011101018d25218101012d25212105212100011a01081d,
  0x1a300000000011a10015100029810512124612126612100029a24211100011210111111111100915300029000000000010a00a13300213300a15300011c00413322226122246114a26118a45124a46124a26104426104826105426105846108546100066300022801e66300000010015100411300011a00029224211126611100a15324a4510002961c081100485300491300a9131de81125e81101e85300011600027200029400d8530001040091131dd81100500511112111118100985324612124e18100a13300213300a1a300a19300413322228122212100419300027c0501210cc2810001a300000021e81122281100291300000000485300491300a9131de81125e81101e8531c181100d85300000010015100011210111111111100010400915300500500029000010a00011c00027a00028e00413324e18126618100027c00219300a19300028822228122212100419300a1a30501210cc2810001a30000002424511c28112028112428110894511c081100485300491301e85301e91300d8530099131dd81100000010d18100011210111100010400500511111100027a00413300027c0002800501210002880002862222812222612228110542611c081100032300485300028a0ce1810d62810de88100a32326688100028c00419300498300919301a98301a1930099831c28111dd88101e85300d85300026e0000000002840cc28101a1a30001a300000000024e00024c0041930001a30cc28100000014626118646120626120646124646124626104826105426105846108946118946114926100066301e66300d66300000010d181,
  0x8801012d01011d00011a20211100010a00011c22211100013801018d00007e00005a00000600005204426104826105426105846100066301e6630002280050050050070090070002b21994610096631552810002b40001ce00032320612111018101213320e18100513300013a22112121112120d18100119300000000d32301e32300000000011200d66314d28115528101500500d00500d00701100721111100513300552301213301e5232061210005231101210000001894510494611492610002ae00447300017c04426104826105426100066301e66300d66300000001e47300d47300000000010a00011c00251300215300219300291300213300029619a45125a45125a4610002a81ce88125e8112061211c081110412100485301e85300d8531c18111dd81100985318945104946100028800447301e47300d47300000000011a00411300415301e1530002a600011200d15300026e0002a800a1532424511c28112028112428110894510814511c081100485300491301e85301e91300985300d9131dd81100000024a45124a46100027208546100000024211126611100d11300a15300010224a45100145100000000011a0002a200415301e15300029c00000000011a10011122211120211100010a00011c0002a026611100213300029e24612111112100000010111111111112111100029e26612126618110512110d1810011330011930121330121932061210ce18120e18111012110412100024c10c1810001a30000000023130021930021330d628124e18120e18120612124612110d18110c18111018110412110512100024c,
  0xa80000ae0000d60000f00002620804511804510002780000700000240000ba01012d01028d0002a40002aa10011120211122211100011a0001120002ac26688126681100026e0002bc0002ba0121530051532111112211110002be1c08110048530002c01de81121e8810de88101e85300d8531dd8111cd88100189300119300198301e89301219301e98300489300015820e18120e2810d01810cc28100098300000001291301285300191300d8531dd81100000021e81121d81101291300191300000000008801026d01045d00020200011200003000000600001000001c00002800007e00009a0000cc01012d01046d01081d01088d00013801011d00011a0000e401018d00021000004a0000520000ee0000400000760000a20000a80000ae0000d60000f00002620804511804510002780000700000240000ba01028d0002a40002aa1001112221112021110002ac00026e2668112011111c18110059130129131de81121e8110001361c081100000000007e00009a00008800013801011d00011a0000300000100000280000cc0000e401018d01045d01046d01081d01088d00020200021000004a0000520000ee00000600001c0000400000760000a20000a80000ae0000d60000f000026208045118045101012d01026d0002780000700000240000ba01028d0002a40002aa10011120211100010a00011c0001122221110002ac26626126645126646100026e14a26118a45120a26120a4610002b02662812661812661210001040002b600447301e4730002b800d473045121005005000000185461199461009473000000000112000104,
  0xae0000d60000f000026208045110e18100011a00010a00019c24a4510002c60002a80002ce18045100011c18a45101026d24a26124a46114a26120a26120a4610002b01061210002d200491310011112211101213300013a0128a30002d40059132111112211110001940019130011330011930dd88104546120512120d18100022200d8a310412110c1810001580008a300000011112110512112111100113300000000010400d91311112110512110d1810001140099130050050050070dd88100900700d00700000001291301a91322211100491310011100000011211110211100011a0002c82661112668111011111c18110002cc1c08110048530002ca00d85310011101e8531221112011111de8110059130129130000001c181121e8112228112018110129130059130000001c181100485300491300d85300025a01e85301a9131de81100000000011a0021930002962221111c081110011100029400000000010200145100000000008800003000004a0000520000ee00000600001000001c00002800004000007600007e00009a0000a20000a80000ae0000cc0000d60000f00000e400020200026218045108045101011d01018d01045d01046d01081d01088d00021000011a00013801028d01026d01012d0000ba0000240000700002780002a40002aa1001112221112021110002c22661110029130002ac25e81100011600000000008801011d0000300000100000cc01026d01045d01046d01081d0001380002020000280000e401018d01088d00021000004a0000520000ee00000600001c00004000007600007e00009a0000a2,
  0x7600007e00009a0000a20000a80000ae0000cc0000d60000f00000e400026208045101018d01088d0002100001380048530002f21dd81100d8530002d601e8531de8110000000000300000100000280000cc0000e400008801011d01018d01045d01046d01081d01088d00020200021000004a0000520000ee00000600001c00004000007600007e00009a0000a20000a80000ae0000d60000f000026208045100485300013800011a18045101012d0002c410211100010a00011c01026d00019c14a26118a45120a26120a46124a46124a26124a4510002c60002a810e1810002ce0001042661210002d80002f02668810002b010612101028d0000c400985301e8531de8110002d60002ee0000001854610002ae00447300017c04426104826105426100066301e6630002280000001cd8810002e20048930002ec0048330442610002dc0002ea1e18810cc88100000001a8330098330000001cd8810002e80002e20048930002dc0008a31e18810dc88100000001a8a30098a300000000d13301a13300000011211110211112211122111101213300513300000001a89300989300000000d19301a19300000001a1a300d1a30000000018930018a301289301a89301a8a32222812228810048930001580cc2810008a300000021111122111100191300000004512100500500000000003000008801011d0000100000280000cc0000e401018d01045d01046d01081d01088d0002020002100002c41021111121110002d026688126618101012d26612100001c00013800004a0000520000ee00000600004000007600007e00009a0000a20000a8,
  0x8931dc81100000000d89301a8931de8110de88101e8930000000000fc0000fe0001180040070001fe0002c60dc8810d01810001200008330008a30001930009130001a300800701a1a314826118845100465300466301e65301e6630002280003000dd8810002e01111210002840000000002fe0002ec01a91300025a0000000002c61de8110de88101e83301e8a30098330098a318145114d28100d65300000000020200008801011d00011a01088d01081d01046d01045d01028d01026d01018d01012d0000e40000cc00002800001c00001000000600004a0000300002100002c410211111211110612110e18100010a00019c20a2610002fa2661110002f800000000219300a13300a19300a1a32222812221112221811001110041930041330cc2810d01810442610001a300000000020200008801045d0002c401011d00011a10211100010a00019c24a4510002c600003000001c0000cc01081d0001380000100000280000e401018d01046d01088d00021000004a0000520000ee00000600004000007600007e00009a0000a20000a80000ae0000d60000f000026208045110e1810002a80002ce00010401026d24a26124a46120a46120a26118a45114a26101012d00011c1061211804510000c42661212668812668110002d80002f00002f41c081121e8112228110128330128930002f60018331e181122181100583300000021d81100020800000000020200008801081d26681101045d01046d0002c401011d00011a10211100010a00019c24a4510002c60002a800003000004a0000520000ee00000600001000001c000028000040,
  0x94731121112121110d218121218110111100032000415311011110c1810001930001a301e19300d19300024c0cd18100000001e15300d1530000001894611814510002b800000000007e00009a00008800013801011d00011a0002fc0000fc00020201026d26626101045d26645101046d2664610002c600026e01012d00010a00011c0000fe0001180001fe14a26118a45120a45120a46100018000031401e47301081d26681126611101088d26688101028d26628101018d2661812661210000d60000cc0000c40000aa00001c0000ee00006000004a0000300451210511210492610594610094731011111c18110002cc00031600031a00030e10c1811cc8810002ca00000000020200008801045d2664510002c601018d26618100004a2221810121a300013a0003180051930e11810cd1810011a300000022118120d1810011a300000021e88122288101291301292300591321d88122188100192300000001e4730002c61844611442610002b000466301e6630002280003120002ae0552610594610096630000001814510002b800000001e47310c18114c2811cc8810002ca00427300010401e2730002d800d2730002ae1492610002b80000000000fc0000fe0001fe0001180002c60003020003060003080003040cd1810dd88100030a1dc8110008330008a300030c1de8110de88101e83301e8a300d8330098a304512100000001a8330002e800d8330454610000000048530048330048a300d85301e8531de81101a8330002e800d8330454610000001c18111dd8111cd8810002e20098931de8110de88101e8930000000000fc004893,
  0x3280001040002d800032c21212100032e01e13300d13311112110512100027a0000000000fc0041330001e400000000010a00011c0000fc00032a11112110512100027a0041330001e42221211211210121330011330000000001040002d80000fc0003200002e60041530001e422212101213300513321112120512122112100113300000000008801018d01011d00011a00010a01012d00011c00600700032200013200012200019c0002fc0000fc0000fe0001fe01026d01045d0002022664510002c600026e26611126618126612100013800001c00001000000600004a1011110003200041530003240003260002e60001e42221210121330121a300513320111121112120512100031822112111011110c1810011a30001930cd1810002e000000000004a00000600001c00008801011d01012d01018d0002fc00020226612126618101045d2664510002c600011a00010a00011c00019c00600700013200012200032404512105112100031a10c1811101810001930002e00cd18100024c0001a31041212221210611210121a30011a300000000011a2121112121212121811101111041210001e410c1810001930001a301e13301e19300d19301e1a300d1330d11810cd1810451210091a30000000002fc0000fc0000fe0001fe00011800008801012d01011d00011a00010a00011c01026d01045d0002022664510002c600026e26611101046d26646126626101018d26618126612100013800009a00007e00001c00001000004a14a26118a45120a45120a46100018001e47300031400031e0002ae04512105112104926105946100031c,
  0x26611101046d26646126626101012d2661210002fc0000fc0000fe00011a00013800007e00001000000600010a00011c0003401061211462611864612062612061212064610001f40001180001fe01e13300033410111100032000d13300415304512104926105526105946111012100015314826118846100466301e66300966300000000008801012d01011d00011a00010a00011c01026d01045d0002022664510002c600026e26611101046d2664612662612661210002fc0000fc0000fe00013800007e00001000000600005200033020a26121626122226100019c00033c10111100032000033e00033200033601e13300d13304512104926105526105946106126100032600166300415301266321a45121a4610884510844610080050040070000000002c621212101232301215300020c00033821112120512121526100132300000000008801011d00011a00010a01026d00033020a26100019c22226121626101012d00011c01045d0002022664510002c600026e26611126626101018d2661812661210002fc0000240000100000060001040002d800033400033621212101231301213300013a01215300033800033a0011930013130cd18110d1812152610051930000001111112111210051330000002212611211210051530000000000fc0000fe00033200032e0000000001040002d801e13300d13311111110512100027a00000004412100400500000000008801012d01011d00011a00010a00011c01026d01045d0002022664510002c600026e2661210002fc0000fc0000fe0001380000100000060001180001fe00032200019c,
  0x14926100d66300566300466320926114826100000001a6630126630046632222611482610000000002d800035e00036200500700900700036410d18100011400d00500d0070000000003600cd18120d1810002de10c1810001a300000020526100022814826100466300000000500700900700d0050002de0001a310c1812221812111810003180121a30000000002d800035a22226122218114826110c1810046630001a300022801a1a300500700900700035c0051a30cd18100d00500000011112110d1810091a30000000121a30121630121c300516311112110512110d1810011c30091a31211810001a310c1810000000002c60001040002d80000fc0000fe0001fe0884512222610001530080050121630121c30126631101110040070844610003520003541cd8810003560051631111210011c31612611a14610056630000002222612212612194610002240000000000fc00034c0008531dc81100491301e9130002d20000001894511492612094610056630000000000fc1011111c181100032000034c00034e0884510001530008531101111dc81100491300025a01e9130000001c181100034c1011110003480001d800034a00025a00000000d85301e85300000001e91320191100000000585300591301e85301e9130001d80000000001930001a301e19300024c00d1930cd1810000000003360000fc0000fe00033204612114626120626120646101e1330001fe00d13300415304512104926105526105946111012100015314826118846100466301e66300966300000000008801026d01045d0002022664510002c600026e01011d,
  0x1021112021111824512024511c28112028110003500001040002d800037e2061212121212221210121a300038a10512118546114526120512100032000552300532300038801252301232308845118845105a46121a4611562612162610002f00000000002d80002c60000fc0050070003800003200003860003880884510003820003841cd8810000000000fc0000fe0001531101110041230041530040050040090080050000000d11812111210051a300000000034c0001d801e91300d9130000001884510884510002c60011a32211210051630051a301216300d00504a26114a26120a26120a4610090070002b000000011112110d1811211210011a30000000002c60001040002d80000fc0000fe00033200033600033404612105212104a26105626105a46100036a01e15300d15311112110512110d18100915318945114926100037200037800037a00037600037c2222612224610001fe14426118446100466301a66300d6630000001492611894510121a30126630011a300035200d6630056632212610844611844611442610046630000001101110d01810041a300000010d1812221811211810121a30011a30000000040071492610001a30003740056630126632222812222612221810cc2810001fe0003700041a30000002092610001fe00036e0003700041a30cc18100000010512101a1a300035c00000010815101000510c18100800700c00500c0070000002221810003180121a300000000c00500c0070000000000fc0000fe0003320002c60001040002d8000358004153104121110121000153188451000368000366189451,
  0x461210001f40003341011110003200003960000000002c601011d00011a00013801046d01045d01026d01018d01012d20a45120245121a45122245100010a00011c0003a00001f400033410111100032000039600000000011a00010a00011c0002c60000fc0000fe01247300039c00039e2121210003360003341814511011110054730003200003240492610552610594610041530001fe2162610612610126630016630000000002c601215301213300515300020c11112100033400113300033612112100000020145122145120945121945100147300000000011a10512118546104546100032000038e0003940003960003982024512224510002e601215300033600515320512100000000011a10512100032000039604546100039400039200039000000018646120612100034400000005212121212100033600d13301e13300000000011a0003200000fc0000fe2221112222612221212228110001fe0003500003840041531cd88111012110c18100019300024e01e1930d118100d1930000000454611051210000fc0000fe0121630051632051212052610003320003360001fe00d13301e13300415305626105a4611101210126630001530003621884510000000000fc0000fe04a26118a45120a26120a45120a4610002ae0001fe00018000000000008801026d01045d0002022664510002c600026e01081d26681101011d26611101088d26688101046d26646126626101018d26618101012d2661210002fc0000fc00011a00013801028d0000cc00009a00007e00006a00005a00004000001000000600005200004a000030000342,
  0x1012d0000cc00009a00007e00007600004000001c00001000000600004a0000302661212661812662612664512664612668812661112668110002c600026e00038c0ce18110e18114e2811ce88120e18120e28120e88100039a0003a20003a40003b610111111112110d18100024e0003b800019311018100027e0000000cc28110c1810041930000000002c600039a0000fc0000fe00011a0003200003920003ae0001040002d80003940003b204a26105a46100011c01216300010a0051632021112028110003b40001fe0884512092610003560001530003880080050844610501210040070000000000fc00415300038411018110c1811cd88100019300024e01e1930d118100d1930000000002c60001040002d80000fc0000fe0003340003360003b00121630051632111212211210011330011630121331894512092612094611824510001fe0002ae0001800000000000fc0000fe18a45120a26120a46100038e0001fe1894610001800002b801e4730000000002c60000fc0000fe00011a1814510003a80003aa00010a00011c0003a60003ac18a45120a26120a46100038e0003360001180001fe0511212121210041230001800003101101810003140003460000000002c60003aa00011a0003a80003200000fc0000fe01e13300d1330511210003a618a45120a26120a4610001180001fe00018000415300031411013110c18100034600000000011a2021112028110003500000002018112011110003500000001c18110002c600011a00039e00585321211101285300035021e81100000001011d00011a00013801046d01026d01012d,
  0xd42810001ce00000001046d01026d01012d2464612462612461210003a40000000000fc0000fe2222610001fe2221212221810003c40003c62521810003d000a1932424510001020001040003c00003d20cd8810cd28125e88125628100a98300aa8300a3830003d600032000415311018110c1810001530003830009831482610d42811dc811004a830000000001fe0001180002a800021400a2c324626100a1a300a32300a2a300a1630001a40041630d42810001ce00000001046d01045d01026d01012d0021a30021c32464612462612461210003a40002a80000000003d00001020000fc0000fe2222612221812221210001180001fe0003ce11012100037a00415300a1a30003202464610002720854610000002162812222810023830000000000fc0003cc0cc28110c18114c28100438300429300a3830003ca0000000000fc0003c81542810d428100429300030601e8930098930dd8810003ca25e88100a98300aa83000983004a831dc81100000015626125628101e2930d528100929300000000029300038300a38315626125628101e2930d528100929300000001e1930001020003bc00024e1111810d11810003c00000000001020000fc0ce18124e18120e18120e2810003be0003c201e1930003bc00024e1111810d11810003c00000000000fc0003b800019300000001e19300d19300000020e1810ce1810001021101810d018100419301e1930003bc00027e1111810d118100d1930000000cd18110d18100d1930000000002fc0000fc00020200008801011d00011a00013801088d01081d01046d01045d01028d01026d01018d,
  0x2521112121212521210d21812121812521810001121011110003320003240003940511210451210003f201e1930003c00003bc00024c0001500041a30cc1810003f40d428100029300038300a29315626125628101e3830d52810093830000002162812222810022930000000000fc0041930d01810cc1810001930000000000fc0003d000a1930021932221810003c21101810d01810041930000002421112024512424511c28112428110001120003aa0814510000000000fc0000fe01011d00011a00013801046d01045d01028d01026d01018d01012d0001020001040003c40003e60003ea0003d00021c30003e82222612221812221210003e200a1930d62812421112424510003d60003da00a1a300a32300a2a30003dc00000000010200011a2521110521212121212521210003360003340000000003d00003e400000000010200010404a26120a45124a46124a2610002a80003b00452610050050000000000fc0000fe0021c300a1c32222612221810001fe0003c21101810d01810041c300000001018d01028d01011d00011a0003c40001020001040000fc0000fe00013801088d01081d01046d01045d01026d01012d0003c625218100a1932021112421112024512424511c28112028110003d00003d42222612221812221210001180001fe0003d81111110003e00002140003d625626100000000033600010201011d00011a00013801046d01045d01026d0003da00a1a300037a0003de00a16300416310c1811041210001a300000000010204a26100027a24a4610003b00454610000000001fe00011800a2c300a1630001a4004163,
  0x7e00008a00009000009a0000aa0000cc0000d601011d01018d01028d0002020002fc0003ba00040610211111211110e1810003f00000000000fc0000fe01011d00011a00013801081d01046d01045d01028d01026d01018d01012d0003ec0003ee00010a00011c0003f60ce18114e28124e28124e18120e18120e2810004020004042521112121212521210001121011110003320003240003940003f205112104512101e1930003c00003bc0d528100024c0001500041a30cc1810d428100038301e3830093830000000000fc0000fe0003fe00a31300231300033200033622226122246100a1330001fe2462610003fa11018101000510c1811041210003c200031300036c00400715428100037000800700040018846100145100465324a45125a45100a65300000000011a0003ee00010a00011c0000fc0000fe2162612562610001180001fe0003f80002960003fa11018110c1810001130003c20003fe10412100400700037000040000011600145125e81124a45100a91300a8530001d80000000003fe00033600a13324612124646101e19300010a00011c0003bc0003960003fc00000020612122212100213300000011118110512100029e00024c2221210001a310412100000000010a00011c0000fc00413300415300416300a13300a15301e16324612124a4510002c608145118145100032000038e11118110512104926100916300000000011a25211125212100011210111100032400039400416305112104512104926100916301e16300000001012d01011d00011a00010a00011c0000fc0000fe01028d01026d01018d0003f0,
  0x888d00818d1cd88100041e00012e00040a20d18100000000011a10211100010a1121110000fc0000fe00040800811d00011200881d00846d00845d00826d00818d00812d01012d01018d01026d01028d01045d01046d00013800019c10612100011c10e18114a26118a45120a26120a45120a4610002a80001180001fe00018000040e0003e61011111814511c181100038e05112104512104926105526105946100041020a66100031400041c0cd18104d1a100041e00040a222181000318000146005c1300000000811d00011200818d0001300003bc0000000000fc0000fe00400700040800811d00011200041a0000660121a301a1a322218100041600040a00466300013000d19300041400000000040800811d00011200818d0011a30004182221810e118100031800013a0051930000000011a30091a30000fc0000fe00400700040800811d00011200828d00040a00013000d1930004140e128100466314c2810001a311018100037a00411300000022228122211122218114c28100037a0001a300000000040800818d1884511984510080070006630004120091a30011a30e11810001200041a300012c0000000000660121a301a1a32222812221810d42810041a300012c00000000966300008401e66300000000009e24a47100000000040800811d00011200888d00881d1de81121e8810cc8811cc88100485300489300034c1c18111dd8111cd8810003080098930000da0000000003f211018110c1810001930000000000880000f800003000004a00005200006e00007000008c00000600001000001c00002400004000006a,
  0xce18120e18100040a0003bc0003c000006200000000032000d15300001400000000040800042e01081d2028111c281101011d20211100043400011a00013800811d00011200043800d8530001d820285100d9130003840000de0000000000d001e8530003840001d800003400d91300000000040800818d0cd18100042e01018d00811d00011200041e00040a22218120d18100013a00519300000000040800042e01018d10e18101012d10612100013801046d01045d01028d01026d0000fc0000fe00811d00011200881d00846d00845d00826d00818d00812d00011a10211111211100010a00019c00042000011c14a26118a45120a26120a45120a4610001180001fe00018000e47300009e00031e00043000027200d4730002d80511210492610552610594610001040004101011111c181100043200041c0cd18100041e00040a22218120d181000146005c1300000014426118446100466300000000845d00846d00031e00811d00011208546104546100d47300000000811d00011200846d00812d00000200000c0000180000460000c800002c00042c10512108546104546100515300d13320512100033600000000811d00011200818d00042400040a00042a0003bc00000000042400040a00042800811d00011200845d00919300042600020c00000000811d00011200818d1111110d118100d19300000000042400040a00845d00811d0001120002720000fc0000fe00881d00826d0011a30091932212612211112218111011111c181100025a0001fe00d15300d8530001d800000000811d00011200845d00818d000192211181000318,
  0x4580009131dc8110dc881004a8300000000025a0000de01a913000000009a830000fa01aa830000001c18110d52810001120004500093830013830003830e12810d428100045200025a0059130009132018111dc811004a83009a830000fa012a830000000000de01291300000000009201238300000000040800828d0d528110c1911101910001a30e11a11041210012a320612122212100008e0122a300000010c19111019100040800811d00011200812d0091a30011a30001a31041212221212211210059130000de01291300000000040800818d0d118110c19111019100042e01012d01011d00011a00010a00011c00044400043400811d00011200812d0004460001a31041212061212221210004480011a322112106112100513300003801213300000000040800042e01011d00043400818d0d118100044600828d0d528101028d01026d0000fc0000fe0000660e11a10121a30012a300138300132314e28120e28100008e01e2a300009201e3830000560123230003832162611542810d42810001180042a30000000091a300024c00006600000000040800042e01011d00043400011a01018d01012d00811d00011200818d2121112121210d218121218111011110412100040a10c1810001a30004420d11810091a300024c00006600000000d1930003c000006200000000040800811d00011200042e00013801011d00011a00043400043c01018d00888d00818d0cd1811cd88100043a00043e0004360d218121218100040a0003bc0003c000006200000000040800818d0cd18100042e01011d00043400011a01018d00811d000112,
  0x46200009200045015626121628121626101e3830001180004642113812211810003182153810013230011930000660012a300005601e32320111100036e00008e01e2a30001b81101110042a30001930cc28100000000040800042e01018d0000fc00811d00011200013801011d00011a00043400845d00027200043c00415300044000045c00040a22218101012d00010a00011c00044420e18100013a01088d01081d00881d00818d0051930001400d11810e11811c18110011a30059130058530000660004520000d00121a300040c20612100018311012100000000040800811d00011200828d00818d00045e0051930d11810d52810e118100138300000000040800042e01018d22218120e18100013a01012d01011d00011a00010a00011c01088d01028d00811d00011200881d00818d0d62810de88100045000045200045e0059130001401c181100000000040800042e01018d20e18101011d00043400011a00811d00011200826d00818d21118122118100031800138300006605526100036e0001f400d13300003801e13300000000040800042e01012d01011d00011a00010a00011c00044400043401018d00811d00011200045a00d1930004420001300ce18100000000040800811d00011200042e00013801011d00011a00043400845d00027200043c11019100015310c19101012d00010a00011c00044401088d01081d01028d01026d01018d00888d00881d00828d00818d0d11810dd8810d528100044a0ce1810d62810de8810001300091931c181100044c00006600044e01a1a3206261148261000454222881222811000456,
  0x46620211118245100043a1101111c18110001040002d800046c00006200046e00047e00048a00048805212100044400000001046d01012d0000fc04612120646100047200018000000000040800845d00811d00011200027200042e01011d00043400011a01018d00818d00047800048000048400516300048610412100047a00047c00000000818d00812d0003862211210011a30000000000440121630000000002de0091a30d11810000000000660121a30000000ce18120e1810003c600040a0000000003180091a310c1810001a30000000d118121118121119100044210c1810ce1810001a300047600d1a300000000006200040800042e01011d00043400011a01018d01012d00818d22218122212100040a10c18110412101e1930001a30ce1810004760091a300d1a30d118100000000006601a1a300000000845d00811d00011200027200846d00812d00516320946122146121112100116300000001011d00011a0001380004700000a001e47300000000811d00011200846d00845d00031e00d47300000000040800812d00811d0001120001040002d800042e01011d00011a00013801046d01045d01026d0000fc00846d00845d04a26120a4610003b000018000009e00031e00d47300000000811d00011200818d00046a00040a00014000046800000000919300042800000021118122118100119300000000040800845d00811d0001120002720004400000fc00042e00013801011d00011a00043400043c00415301028d01026d01018d01012d0000fe00818d00010a00011c00044400045c00040a22218120e18100013a000460,
  0x6200047e00048e00040a00013020211100845d00011200027200812d0001040002d801045d18245100048a00049201028d01e1930d628100046e11118101046d0000fc0000fe00846d00826d00049800048000048400035c0003800011a30003320003360041630041a300913300916300028400003818945114926100033405a46100049a2261a100266300008200566300d6632212610004320003520000000021a300037c00008206666100000000040800042e01012d00048c00818d01018d01011d00011a00043400811d10111110d18100046c00006200047e00048e00040a00013020211100845d00011200027200812d0001040002d801045d18245100048a00049201081d1c281101028d01e1930d628100046e11118101088d01046d01026d0000fc0000fe00888d00881d00826d22228122288122226122246100011800018000047205a46100049600035c2221a10041a300028c0dc8810004320009130004940099131dd8110002d218945114926100d66300008401a6630000000000fc0000fe0001180001121011110001040002d81111810002720000660004760041a300028c0dc8810004320009130004940099131dd8110002d218945114926100d66300008401a6630000000000de01e91300000000040811011110c1810004900004760004800001a322212110412100000000818d00812d00035c0003800001a31041210000000d21812121810003c600040a00000000040800845d00811d00011200027200042e01011d00043400011a00013801045d01018d01012d0000fc00881d00818d00812d00043c004153000440,
  0x1266300000008446100400500400708846100800500000000040800845d00811d00011200027201046d01026d00846d00826d00812d21a4610004a800516305112104926106146100116300000020a26100040800846d00826d20946121946100035622146121526100166300008200000000040800042e01026d0000fc0000fe0004a40001fe22226121626120626120a26100845d00811d00011200027201011d00043400011a01046d01045d01018d00846d00826d00818d00812d10111110d18111118100010400046c0002d800006200047e00013a0004802024510003800011a308845100033222126116126100800500400708446121a4611a14610056630000bc01266300000000040800042e01011d00043400011a01045d01018d00818d00811d0004a220245122245100046610111110d18100046c00006200047e00048e00013a00000000040800845d00811d00011200027200042e01011d00043400011a01045d01018d00818d00812d00048c10111110d18111118100010400046c0002d800006200047e00048e0004a02221811211810121930011a318245100048000048a00000000040800818d00042e01018d01011d00011a00043400811d00048c10111110d18100046c00006200048e00047e00812d0001120001040002d800845d00027201045d01026d0000fc0000fe00040a00013020211118245100048a00049c00049e00047600048000037a22226100011800000000818d00812d00035c00038000037a00033200000000040800042e01012d00048c00818d01018d01011d00011a00043400811d10111110d18100046c,
  0x48400038e0000000004b600040800811d00011200042e00013801011d00011a00043400846d0004b408546100812d10512100043c04546101046d01045d01026d01012d0000fc0000fe00826d00033200033600d13300003801e13304612104a26105626105a46101a1332021112024510004b82222610001fe00415311011100015318845114826100466300022800008401a6630000000454610854610000fc0000fe0004840004ae0051632054610004ac00415311011100015318845100036200000000040800846d0004b404546100812d10512100042e01011d00043400011a01012d00811d00011221212100039400033600000a00d13300000000040800042e01011d00043400011a01018d00818d00811d0004b210111110d1810004a600046c00048e00006200000000040800042e01026d0000fc0000fe0004a40001fe20a26120626121626122226101046d0004ac21a4610004ae0004a800845d00811d00011200027201011d00043400011a00013801018d01012d00826d00818d00043c0004aa0004840521210d218121218100040a0004420d11810cd1810004460001500001530884510004b01a145106126116126100566300000000040800042e01018d01026d0000fc0000fe0004a40001fe20a2612062612222610004ac0004aa00048421218101012d05212100818d00811d00011201011d00011a0004340d218100040a0004420cd1810004442121210003320d11810004460041a30cc18100015000828d0d528121626101028d0013830012a300009200008e0122a314e28120e28101e3830d42810003830000000000bc,
  0x40800811d00011200845d0002720004c600048400516300039c0000b600009601045d20245121a45101247300000000040800811d00011200845d00812d2061212221210004be0002720004cc0004c600048400516322145120945121112100116300000000040800845d00811d0001120004be0002720004bc00812d0001860804510004ca00013800000200000c00513300033a00d15322112100415300113310011120111100000000040800845d00811d0001120004be0002720004c80000020004c201011d0004c00000000004bc18045108045100018600040800845d00811d0001120004be00027200881d00812d00513300033a2211210004c40011330004c01814511c181120181101011d1c08110000e2004c1300dc1300000000040800811d00011200845d20a45101045d00000200009600513300039c0000000001120004c20011331c18112018112011111c081110011100485300491300d85300025a0000c80000d00000de01081d0002ca0000000000380121330000000004bc08045100018600040800811d00011210211120211100043c1001110041530000000004bc00040800811d00011200846d00826d00812d08546118546114526120512100515300547300516300566300000c0000b60004840000bc01026d01045d01046d00013804a26114a26118a45120a26120a45120a4610001860804511804510002f000000000040800811d00011200846d00812d00042e01012d01026d01045d01046d00013801011d00011a0004b41051210854611854610454610004b60004ba2061212221212051210054730051630000b6,
  0x5e01012d01011d00011a00010a00011c2221112121110004c20004ce10612105012101e5230005230000000004bc18045108045100018600040800811d00011200846d00826d0854610004de0004e001011d01026d01045d01046d14a26118a45104a26100013800047200011a20a26120a47120a4610002f000000000811d0001120000020004dc00513300000000040800846d08546100826d00008220a66100022800000000826d20526100846d20546100812d20512114526118546108546100018600811d00011200000c00005800007400009600d15300d52300d27300043000415300021600017c11012100052300000000040800811d00011200888d00881d00846d00845d00818d00812d0004d00854610004d820a45101045d0000ea0000f400000200000c0000c800002c0051332014512214512094510011530018530d11812111111dd81121d81121d88100d8930002d200d98300014400000000040800846d0004d008546100811d00011200888d00881d00845d00826d00818d00812d00048400516300d1632054612052612014512214512094512194510004d60000e20000ea0000f400000c00002c001c130011531dd81121d8110dd88121d8812111110002d200d98300d89300014400000000040800845d2094512214512014510004bc00811d00011200818d01018d01045d00013820245100010a00019c00011c00600700043c0001320001220004d40011530000140121530000000001120d11812111812111110004420001111001110041930002500041530d01810882610001630000000000b6012473000000,
  0x2018112011111c081110011100485300491300d85300025a0000c80000d00000de01081d0001380002ca00000000811d00011200818d0003bc00046a00000020111121111122111100113300000000001401011d00011a0004c00004bc08045100018600040800811d00011200019c00043c0041531001112221112121110121530000000004bc18045108045100018600040800811d00011200515300000c01011d01012d0004c000010a00011c0004f20044730444610004f000000001046d01045d0004700004720000a018a45119a45118646101a47300000000040800811d00011200515300000c01011d0004c000010a01012d0484610584610004ee0501a10501210001500004ce00000000040800811d00011200515300000c01012d00011c01045d01028d01026d01018d00516300004400513300018600846d00828d00826d00016301e16310612111212100019c10e1810004c214a26120a26118a4510004e22222812221810542610004e60006630d52810004ea0004ec0004e800d6631492610000000000bc01e66300000018946119946100041000000000040800811d0001120051330001860004bc18045108045100845d00027201012d01011d00011a0001380004c000010a00011c00047200447301081d01028d01018d00881d00828d00d66300552314d2810004e410011100415300043c10612111212110e1810004c20004ce2222812221812228110501211c08110048530049130004e600d0050090070050070001041c18110004580058531de8110000d001e8530000000051930051a300006201a1930004760003b80001a3,
  0x527300007a01227300000000812d10512100818d11118100826d00010200010400845d0002140002d800010800d6630004ec19a4511864610004d20004ae0004c20054730d62810011330004462211212211a105012100028400419300046a00024e00006200000000040800826d14926100845d1894510004bc18045108045100010200010400812d0002d800021400010800010a01012d00011c0004f200447300013801046d01045d01028d01026d01018d01011d00846d00818d22211122212122218122226122228122246122247110011105012104412105426104826100017c00415300066300d6630000bc00050600019c00050800043c0002b011118110512119a45118646101a6630d62810004460001a32221a10003b800028a00046a00002000000000010200043c11118100915300001401e1530000002111a100047600000000019c01012d00011c01026d01018d1562611462610160050060070120070001320001a000012200000000018600811d00011200846d00845d00826d14a26118a4510002b00000000804510001860001120001040002d800000200000c0000740051330002d40052731111811001111492610041530091530000000004bc0005000001860804510004fe00000000040800881d1c181100845d18145100811d00011222245120145101045d005c130000e200000000040800881d1c181100845d18145108145100811d1011110001080004bc0001120004fc005153005913005853005c1300000c0000de0000d000012a01011d01081d0001381c08112221110002ca1001110000001c1811000108000112,
  0xd16300016305012100516300812d00826d00845d20512121112122112100047400116300017c18945114926100066300d6630004ec00000000004401e1630000000004bc18045108045100040800010200010400812d0002d800826d00845d00021400010800010a01012d00011c0004f200447300013801046d01045d01026d00050e00051604446100051c00019c00051a00051400000000040800826d14926100845d1894510004bc18045108045100846d14a26118a45120a26120a4710002b000008220a66100d6630000000004bc18045108045100040800010200010400812d0002d800826d00845d00021400010800010a01012d00011c0004f200447301046d00051604846104446114926118945100013801026d00846d0005080005181864612062612064710002b000008220666100d6630000000004bc10011100040800826d00010200010400845d00021400812d0002d800811d0001080004c20004840002d40004ce00d16311012100016300000000040800845d18945100846d20646120a46121a4612094610004d200547300000000010200013800010800040800826d00010400845d0002140004bc08045100415300043c00050e14926118945118045100812d0002d800010a01012d00011c0004f200447301045d01026d00846d00017c04846100051214a26118a45120a26120a4710002b000008220a66100d66300000000040800826d14926100845d18945100010800010a01012d00011c00013801046d01045d01028d01026d00010200010400021400812d0002d8000508000510000663054261206261216261209261,
  0x1d098100091300000010011111011111c9810009130000000000880000f20000d40000dc00011d00081d00088d0001440000000002a808945108926125a45124626125626100a66300000012112122112100513300000000000801e13300913300000000028800008020666100000000024c00028a0001a300001e0003b800000000011a1121112521110521212521210d218125218110111111111110512110d18100028a00024c00001e0001a30003b800000000045d00018600046d0804510004ac0000fe00000001018d01012d00a1a326612126618100037200000000053800053424a47100052a0000000000980000b400047000000000445300017c0044730442610482610542610006630000000000980000a001045d01647318a45100000001026d04a26101045d18a45114a26101011d00011a00013801046d00007600007e00009a00040800627301627301666301647324a45124a46124a2610002c600052a0005300054731854611894611994611814510014731a14511a14611804510001800000000002c600052c18045118845119845100018000046322146120546121946100052e00035200166300000015526121526100d2730002160000000002c600039c14526120526120546100022800d2730002501984611884610006630542611542610042730000000002c601026d04a26101045d18a45101011d00011a0001380002ae00031e00000005012111012100416300000021112122112100116300000018045108045101026d04a26101045d18a45114a26101011d00011a0001382094610002b00000000040050000fe080451,
  0x1627324a26124a4610002a81452610052732052612054610542610482610584610006630000001101a11041a110011100013300000000011200054c01018d10e18101011d11211110211100011d12211100000600013a0002e40011930000000000080002e600000000054c01045d18a45101026d14a26100013801046d00008000e66301e66324a26124a4610002a800022800000000818d12618100004c00a1a300000000812d12612100004c00a1a300000001a1a30000680000000005640004fa00006400001a01011d01018d10211111211110e18101a19300000000010200054c00001e01011d01018d10211111211110e18100a1930001301261111261810003bc00055e1111110d11810002e000000000054c01018d10e18101011d10211101012d11212110612100010200018d12218100000600013a00213326618100056000000000014020d18100046800000000013000919300000001011d00011a00013801081d01026d01012d00e8531c281100010a00011c00e27300e13314a26100019c00000000010200010401011d00011a01046d01045d01026d01018d01012d00055600055826612126618126626126646100026e0002d800033404612105212104a26105626105a46101a1a300053c0002de01a6630cd18100022800048200000000010201011d00011a01012d00055400033424612125212100a1a300000001011d00011a01018d0ce18124e1810003c600000001046d01026d01012d04612104a26105626105a46100a6630000001c08111dc89100091300000000045d00018600081d00011d00054e0049131c08111dc811,
  0x1120cd1810005880000fc00040a00058200018d00000000001e0002e000000000011200054c01011d00011a00013801081d01045d01026d1001111804511c0811004853004913004c530000ce0000320000b00005840002ca00025a00026e01a91300ec531de8110000002668111e681100ec530000000cd18100011200054c01045d18a45101026d14a26101011d00011a00013801081d01046d01028d00001c00007e0000aa0004080002e001665300666324a4510002a826628126681118145114d28100565320d18100039c00040a0804510004fc00000000057a00054c01011d00004c01018d10e18111211100a1a312611100011200011a10211100010a00019c00600501012d00056a00056c00037200056800d1a30005700d11810cd1810091a300057c00057e00413300057400011d20111112211100000600513301213300000000056e0441a10501a100013300057604047100026d00045d00046d00053e18045100053600000000011200054c01011d1121111021110000fc00011000011100081d20111112211100000600513301213300000000054c01011d00004c01018d10e18111211100a1a312611100011200011a10211100010a00019c00600501012d00056a00056c0003720005680001040005660002d800d1a30005700d11810cd1810091a30005720005740005780000fc00011100000000056e0041930041330d01a10cc1a10c41a100019304047100057600026d00045d00046d00053e18045100053600000000056e00054c01045d18a45101026d14a26101011d00011a00013801046d00007600007e000408006663,
  0x1026d01045d00013800019c0002e614a26118a4512051310056530000ac0166530004e222245100000000811d00011200042e01012d00059e0004c20000381221210002e600033600000000811d00011200812d00513300d1332051210003360000000511210451210091a300000000811d00011200888d00828d00818d00812d0cd18100041e14d2811cd88100d1a305112104512100059800040a00042200018d00058c00009401018d00000000845d00811d00011200812d0002d800010418145104512100027200010800010a00059200059600519300001801026d01045d00013800019c14a26118a45100059400000000811d00011200812d0002d800010404113104147100845d04512100027200881d0004f800039c0804510001110004fc0000000001080051930056530000200121930000ac00050201665300000000010800811d00011200881d00011d00081d00053e0001111001111c081100415300485300491300d15300d85300025a00000e0000d200003601081d0001380002ca00000000054c00004c01011d01012d01018d01045d00011a10211111211110e18100056c00010a00a1a300056800056a00037200600500019c12611118a45100057a0005800511210451210414710091a300058a00058e00011d00045d00081d00053e00011100058600000000011200054c01045d18a45101026d14a26101011d00011a00013801081d01046d01028d00007e0000aa00040800058201665300666300011024a4510002a826628126681120181118145114d28100565300000010e18100018d12218100031800013a005193000000,
  0x1a0000000005be00845d18145100888d1cd88100811d00011200881d0000e20000ea0000f400002c005c1300d89300d98300025a20d8810004f800014400000000811d00011200881d00081d20181100001800519300000000d15300000e00000000812d00818d0000480005b400811d00011200888d00826d00d1a30d11810cd1810dd8810005b60852610005380005b800011d00045d00046d00053e00018600018010011100415300d15300000e00000000846d18546100826d08526100811d00011200845d00042e0000960000f40054730019832214510804510004e00000000d11810cd1810091a300000010512100035c00000000059000818d00812d0005680005b010512100035c00000000056800010800010a00600500059000811d00011200846d00828d00826d00818d00812d00059a00059c00d1a30005aa0d11810d52810091a31452610852611854610005ac0005a00005a20051332052612054610005a40005ae20111112211122111100119300013a00000000057400011100413300000000011d00012d00026d00045d00046d00053e0005a80000000002e600d13300003a00000000018608526100033600057418045100413300415304047100d15300053600000e00022801026d01045d00013800019c0000be14a26118a45101e6630000000001122011111221110002e400119300013a0000000852610441a10501a104c1a105426104826105846100038300016300066300938300d16300022800006c00004401a1630000bc01026d01045d00013814a26118a45101e66300000000010800010a0000020004c2000038,
  0x10c1810cc1810041a300000000811d00011200818d00812d01018d10e18101011d1121111021110005c60005d200040a0005d000058c0051a30511210000000005c401011d00011a10211100010a00600501026d00019c14a26101045d18a45111211101018d10e18100811d0001120005c60005c800845d00027200818d00013801012d0005ca0005aa0051a30005ce0005cc0005d00000000003182111810000001121111021111221110004f80004c200000000846d00826d00812d0001111001110041330041930402710cc1810d01810001a30441210002160444612211210004ce2152612092612194610016630000bc01666300000000811d00011200881d00845d00812d01045d01011d00011a10211100010a00019c18a45101018d10e18111211100013801088d01081d0002d80005960001040051931814511c18110000200121930054d3005c130058930059831221110005020000a60164d30000e6016c130000ec0000f60de8810e28811e281100030400045801a98300014400000000845d00811d00011200027200846d00826d00013800011d00012d00018d00026d00028d00045d00046d00053e00018600040a0003b81001111804510041930d01810001a304412100447300043200047204926105526105946100041000000000013000d1930000000005900005c201011d01018d1021111121110005b210e18100000000811d00011200845d00818d00812d0000480005b40005ba0002d804512100059c0001040002720005b60411310005bc0005be0001100005c000011d00053e0041531101a110c1a11001110001930003bc,
  0x18a45101026d14a2610060051121110001380005c40005d40d11810cd1810d52810011a30e11810e12810005ea0005aa0005ec0005da00033600048600000001011d11211110211100811d0001120005aa00845d00027200881d01045d00011a00010a00019c18a45101026d14a26100600500013801012d0005c40005e00005e20005ce2214510001110005cc0804510005660004fc00000000846d00826d00812d0492610594610612610614610611210004100005e40005d60005e80041a30d01810001a30842610004320000001101811041210001a30000000005d60041330041a30001000d01810001fe0001a300043200000004412105426104826105846100066300000000811d00011201011d1121111021110005aa0051330005de00000000845d00811d00011200027200881d01045d01011d00011a10211100010a00019c18a45101026d14a2611121110005c80005661c18110005920000000005dc00811d00011200845d01045d01011d00011a10211100010a00019c18a4510060051121110001380005c40004c21221110001111001110041330441210501210001a30003b80005661814510005020054730164730000b600000001011d11211110211101012d00012d1221210004c200000000811d00011201045d01011d00011a10211100010a00019c18a45101026d14a26100600511211100013801012d0005c40005d80005aa00513300033600012d1221210004c20000000000fc0000fe00846d00826d00812d0492610594610612610614610611210004100001180001fe0004320005d60001a311012100037a004113000000,
  0x5e00006040004c21221111221810001111001110041330441210501210001a30cc1810041930005661814512011310005020054730164730000b60000000005c401011d00011a10211100010a0060050005fe11211100811d0001120005aa0005ee0006020003360005e000845d00027200881d0051332211a12111a10011332014510001860006000004fc00000001018d10e18101011d11211101012d00012d12212100048000000001018d10e18101011d11211101012d08045100053e00033600048012212100000000811d00011200846d00826d00812d01045d01011d00011a10211100010a00019c18a45101026d14a2610060050001380451211452610852611854610004f20005f20005f60005f800513300059e2054612054712056612052712052610005fc0002160005fa08846109846109426100066300000000881d00845d00811d01045d01011d00011a10211100010a00019c18a45111211101081d00011000018600011100081d20181100020422181121d81120a4511221112111110019130000e6000452016c131de81100000000846d00845d00826d00053000053600000001011d1121111021110005aa0005dc0005f000033600000000d2730005f400000001e27300007c00000000826d08526100846d0002280000be01e66300000001011d1121111021110005aa01045d00011a00010a00019c18a45101026d14a2610060050001382051310005a200566300011d00026d00045d00046d00053e0001111804510005360000be01e66300000000811d00011200828d00818d01045d01011d00011a10211100010a00019c,
  0x11201018d1261811121111021110e118100058c00000000037a0005d60001a300000000011d00018d00037a0005d60001a300000014a26100026d20a26106126100007624a26100627300000014a26104412100413100061400061600021600026d20a26100007600627300000000007800e27300000014a26124a26124a46104926105526106126105946106146108426100041000043200000011112110111100913300000001011d1121111021110005c400811d00812d00818d00060a10512111112110d18110111100056600060c0003800011a312119112118112111100046c0001111001110041930cc1810d01810001a304412100413300913300060e00000001a13300003a0000000005c401011d00011a10211100010a00600501026d00019c14a26101045d18a45100812d00060a10512100811d1011110005660005c811112101018d10e1811121111211a100060200048000113312211112218100003800040a01a1330001111001110041330041930441210501210cc1810001a300000000811d00011200846d00826d00812d01045d01011d00011a10211100010a00019c18a45101026d14a26100600501018d10e1811121110001380005c40005fe0005ee0006020006060002d80611a104926105526105946100010400041000166300060800011d00018d00026d00046d00053e0005e400043200037a0005d60001a30000000004800000bc0005020166630000000005fe0005ee00060200845d00811d00011200027201045d01011d00011a10211100010a00019c18a45100600511211100013801018d0005c40005aa000336,
  0x11211100013801046d01045d01026d0005c400057c00063600513320512120111100063400000000061001012d12612110512101011d12611100057c00063200011a10211100010a00019c00600511211100013801046d01045d01026d0005c40005dc01213300063412211100000000011200033600062c10011100413300057604412100000000061001011d11211110211101012d00000800a1331261111261210001120006301051210451210005aa00000001011d11211110211100061000000800a13312611100011201018d12618101012d12612100060e01045d00011a00010a00019c18a45100600510e1810005c40006120005aa0002d800010404147100062600062e0611a100062400000001011d12611100011201012d1261210002d800010405112100061001045d00011a10211100010a00019c18a45100600501018d10e18111211100013801046d01026d0005c40011a300060200062a00045d00062c00018600000000053e00046d00045d00026d00011d00011218a45114a2610006280000fe00018000033200009c00061c00e47300043224a26124a45124a4610002a800008000031400000014a26100007e00040800060800666324a26124a46104926105526105946100166300000000045d00081d00053e00058600000000058a00058e00013100011d00045d00081d00053e00058600000001012d12612105112101045d01011d00011a10211100010a00019c18a45100013801046d01026d0611210006180006200006220401310003320000fc0000fe0000000005d60005e80001a30041a30d018100000001011d126111,
  0x11211100013801081d01046d01045d01026d0005c400033600064810011111012110412100011d1221110001a30005ce00013a0004c210c18100513300056010111100000000033600011218a45114a2610041330441210501210001a300064400007e00009a00040800666301647324a4510002a82668110006460005660005620041930cc18100000000011218145100547300039c0004fc08045100000000018d00028d00062c0003b800056600000001011d12611100011200063200061000011a10211100010a00019c00600500056e00064000000600011d00012d00026d00045d00046d0003360001860005e410011100413300000001012d12612110512101011d12611100011200063200061000011a10211100010a00019c0060051121110005c400063800056600063e0051330005dc01213300033612211110011100011100063a00000000063800056601011d00011a10211100010a00600512611100011200061000019c00056e01012d12612110512101018d12618100063201026d14a26110e18111211100013801046d01045d0005c420512100033600063c00063a00011000018600010000011100081d20a4510003322111110005a600007600627320d18124a26124a4612052612054610005e600000000063200033601018d12618101011d12611110e1811121111021110005c410011111012110412100011d2111110005a60001a320d18110c1810000000041330041930441210501210005760001a300018d0cc18100000001012d12612110512101011d12611100011200063200061000011a10211100010a00019c006005,
  0x1012d00012d12212100004a0021a300000000061001011d00011a10211100010a00019c00600501018d10e18111211101012d12611112612112618100011200064e0002d804512100010410111104147100065200012d06112100058e00062e00000000065000064e01011d12611100011201012d1261210002d800010404147110111104512105112101018d12618100061001045d00011a10211100010a00019c18a45101026d14a26100600510e18111211100013801046d0005c400062c00007e00040800058e00666300062e24a26124a4610611a100061a0614610006200492610552610594610004100005e400061400062200000000064e01011d12611100011201012d1261210002d800010404147110111104512101018d12618100061001045d00011a10211100010a00019c18a45101026d14a26100600510e18111211100013801046d0005c40000fc00011000018600010000011100081d20a4511221110005ce00007600058e00627300013a00519300062e0e118106112100033200061400062200000001011d12611100011201012d12612100063211211110211100064200064c00033600064a00011000011100081d1221110005ce0004c20051331011110002d400000000064201011d12611100011201018d12618101012d12612100061001045d00011a10211100010a00019c18a45100600510e18111211100013800012d0005dc00060200009a00040800033a0005480003800164730011330011a300058e00000000064201011d12611100011201018d12618100063200061000011a10211100010a00019c00600510e181,
  0x845d00065e00042e0000e20000ea00000c0006660006620001100001860001110002f600020400020a00020c00020600000000065a00065e00066400002c00000c00054c00042e00811d00011200881d00845d0005c40006220003320501210001000001a310c1810cc18100419300056600025a00020c2018110049131c081100000000004600001800000c00054c00042e00811d00011200845d00818d00812d0005600004240001921011110451212014510004e008045100000000000200054c00811d00011200812d10412104412100413300066010512104512100d13300000000000200000c00009600054c00042e00811d00011200845d00812d0002720006120051530005bc00039c00415308045100000000065a00054c00811d00011200846d00845d00812d00045d00046d00053e00018600065c10412104412118446100413300451300447300000400002600009800031e00043000d51300061200000000045d00018600081d00028d00018d00011d00065a00054c00881d00811d0005c400061c0003320501210000fe0001a31001111c08110003b800491300056600002e00025a0000000005c401011d01018d10211111211110e18100061000063200065400065600033600065800011d00018d00028d1001110001110041330441210501210001a30003b800001e00a19300000000063200065600033600065400061001018d10e18101011d1121111021110005c400004a00001c0021a300a1931221111221811001110001110041330041930441210501210cc1810001a300000000065400061001018d10e18101011d112111,
  0x67a1011110814511c181100020c0005bc00585300591300000c0000ca00002e00011d00081d00053e00067c0000000001d810011100011100415300000000067800066c10612101012d00054c00811d00011200888d00846d00845d00826d00818d00812d0001040005660002d800021400053800067400042e0000960000ea0000c20005040054730002081854611a145100183300000000066c10612101012d00054c00811d00011200881d00845d00826d00812d0006720001040005660002d800021400053800067400042e0000e200067600011000018600011100020400000000066400066e00054c0005c20006620006220501210001a310c1810cc18100419300000000066e00054c0005c200018d00028d00045d00053e00040a0001861804510003b80044730441210501210001a300000000066e00054c00811d0001120005c200881d00845d1011110814512018112011110005bc00011000067000018d00053e00415310c1810005e800000000011000054c00881d00811d00042e00002c1c081110011100025a00491300000000054c00888d00846d00845d00818d00812d00811d00012d0000ea00000c0000460000c800002c00000200066a2051212211212111210011a30003800011330cd1810005c000000000065a00054c00811d00812d00818d00845d00846d00888d00066800012d0000ea00000c0000460000c800002c00000200066a2051212211212111210011a30003800011330cd1810005c000000000011200020c00020800010400020e0002d800054800000000065a00054c00811d00011200888d00881d00846d,
  0x25a45100055400026c00a4d300a47300011614e28118646124646124626100054a08546109946109526100041000000000068000008000001e00000800004c1001110000fe00068200013801046d01028d01026d01018d01012d01011d11011100068a24211126611125211100055400a19300a13324e1810ce18114e28118646124646124626124612101e1a301e6630005b400022800d1130005b600010600d1a30002d80000000000b00000ce01011d00011a00013801081d01045d00011200068826645124a45125a45100026c0002641c181100034c0000000006801011110001120000e00000800000c60000d800018000009c0000ce01011d00011a00013801081d01045d01028d01018d01012d1814510006861c181126681124281100026c25e81100055400aa1318a45100056e00a89300a8330002ae0d628124e1812461210511210003460000000000800000d800009c0000ce01011d00011a00013801088d01081d01046d01045d01028d01026d00d85300034c1de8111ce8811c281101a85300a89300030414a26104a26118a45100056e24a26124a4612662810d52810002ae01e6630002b000966305946100000001011d00011a00013801081d01046d01045d01026d00811d00826d00845d00846d00881d0001120814511814511c181100d85300dc130000d201e8530000e81de8111c281101ac1301a85319a45105a46114a2610005f200047204926105526105946100041000000000054c00066e00042e0005c210412100033200061c00000000066c00067e00000010612101012d00054c00811d00845d00881d000112000678,
  0x68000044600000000068000044200000000068000043c0000000006800003c60000000006800003c00000000006800003a800000000068000035000000000068000034e00000000068000034600000000068000033400000000068000032000000000068000029000000000068000028a00000000068000025c00000000068000024c00000000068000024200000000068000024000000000068001e9130000000006800165530000000006800069830000000006800163830000000006800161c300000000068001e19300000000068001692300000000068001632300000000068000632300000000068001e1a30000000006800161a30000000006800061a300000000068001e16300000000068001616300000000068001613300000000068000e13300000000068000613300000000068001e91300000000068001691300000000068000e91300000000068000691300000000068001e51300000000068001651300000000068001631300000000068001619300000000068000e19300000000068000619300000000068001e15300000000068001615300000000068000e15300000000068000615300000000068001e1330000000001100041531101111001110009131dc81100067c0000fe00068200013801081d01046d01045d01028d01026d00015300012d00018d00026d00045d00046d00088d10412100033600033200040a10c1811482611884510001800dc88100010c00061c004833004663004273004a13004c53004c130044d30006840000ce00000800009c0000800000780000a400055c00068c08145124245126645124a451,
  0x18a45124a26124a45124a46100053a00071201666304946105946105526100041000166300466300061a14826100000001011d00011a00013801081d00026c1c181100d85300034c01a8531de81100000001011d00011a00013801046d01045d01026d24a26124a45124a46100053a04526100000001011d00011a0001380000100006960006920000ce01026d18846118845100070e00070600070a00053224a26104526100000001045d01011d26645126611120145100020c0000000001100041531001110000fe00068201011d00011a00013801081d2421112428111c28110006e200000000013801011d00011a00001000069200007e0000ce01046d01045d01026d01012d00010a00011c00070600053214a26118a45124a26124a46104946105946106146105526101666300166300000001046d01012d24646124612104946106146105112100116300000001011d00011a00013801081d00026c00a8531c18111de81100034c00000000069208145124245126645124a45125a45100010a00026c00a85300011c0001161c18111de81101e83300d8330007020044731884611884512624510024d300215300265300247314e2812521212562612464610006c00511210451210952610a146100132300000018847100a4731462611864612464612462612461210006c008546108946109946109526105112100132300041006126100466314826100000000068000055a00000000068000055600000000068000054600000000068000054200000000068000052000000000068000050c0000000006800004d4000000000680000494000000,
  0x4a26100072800020c201451188451004c1300072a00072c0044730005340004f20004300006840494610511210046630011631482610612610000000003320001182051210005262092610000000000440006b400000001011d00011a00013800001400069600000000011000415310011100068e0004bc1101110009131dc81100067c0000fe00068201011d00011a00013801081d01046d01045d01028d01026d01012d0001530000ce0000520000600000100000400000a20000aa0000c400009a00069200071800071e0814510002a800026e24245125a45100026c00a85300010a1c18111de81100011c0006c20006b40007240048330007040000000003320001180007200852610892610a12610011630007222461212621210024730000000511210005261111210059230000002462612622610024730000000001100041531001110000fe0006820000ce0004bc00013801011d00011a00001000069200071800009a0000aa00007e00007600003001046d01045d01026d01012d11011100015300071600070c00400504846100010a00071400011c14a26118a45124a26124a45124a46101627301666301665301647318145100071c20546114526100565300000000071a00547300035200052e22146121946100166300000004946105946106146105526100166300000001081d01045d0001160002c600026c24a4510000000001100041531001110004bc0000fe00068200013801011d00011a00001000069200007e0000300000ce01046d01045d01026d01012d11011100015300070c00010a00011c00071000447300071414a261,
  0x845d00021400047000073200447318845100000000010200010400500500500700073800013800072a00483300072801011d00011a01081d01045d01012d0000ce0000060000ae0000c400009a0006ae00026c00073e1884510007400007421de8111c281100a85326612126645100073200000000010201011d00011a00013801683300034c0098331dd81100000001045d01026d00027200026e00900524245125a45126245108926100247324626100000000010200010400500500500700483301045d01026d004c5300447300073c00027200026e00900524245125a45108926100a47324626100000001081d00026c00010200010400500501011d00011a00013801045d00d47300073a26645125a45100026401683300034c0098331dd81100000018945119945100947300000000013800072a00072800010200010401046d01045d01026d14a26118a45100073000073400005200009a0006be24a45124a4610002a800073600500500052a00053200447300000001026d14a2610000520006be24a26100071204526100447300053200000000010200010400812d00826d00845d00846d0002d800021400047200447318846118845100073220546110512100515300000000039c0051530054731111211894511a145100116300000001011d00011a0001380000b60164730000000001100041531101111001110009131dc81100067c0000fe00068201011d00011a00013801081d01026d00015300068e0004bc00072600811d00812d00826d00845d00846d00881d0001120814511c181100d8530000d001e8531de8111c281101a853,
  0xcc0000d000812d00826d00845d00846d00881d0002d800021400d8531dd81100985318945100075c18846100075e0000bc0004ae01a66306226100466314826100000014926100566300d66320926100466314826100000005a4610624610003520004ae00000000072e0001020001100041531101111001110009131dc81100067c00054e0000fe00068201011d00011a00013800015300073800074800074600075018846100075200075600846d00075800001000069200000001046d24646100075400000004546118546120546100547300000000010201011d00011a01046d01018d00846d25a46126646126246100001c0000b80024e324e1810006fe0ce18100040a00069e00056000000001011d00011a01046d01045d01026d08526108546100826d00000600007e0006ae00026e24626125626125a46126246100266300000000011000483300010200010401011d00011a00013801088d01081d01046d01045d004c53004473004c630004300000c00000ce0000060000ae0000c40000d600009a0006ae00026c00074a00074c24646125a46100a47300ac6300026424245125e8810de88101e85301683301689300074e00d85300d8330894510050090090050000001dd8111cd8810018930098931e188100014400000008546104546118546100d47300000000010200010401046d01045d01026d01012d26612126646100026e0002d818546100d47300000001046d01045d0000b600073019a4511824511864610004d201a4731a24611a245100018000000000010200010400500500013800072a00072800074400812d00826d,
  0x78200000000d00700d00500000000846d00826d00812d00811d00077e0051530054730052731111111051211552610011630004ea1a14610005480005e400000005426104426104826100846d00812d00077c0005f20007562051210005e400000000845d00812d00811d00073200052600018605012100052200016311111100916300000000010200077800115311111100515320526121526100127300000016126122126100527300000022146121946100147300000001045d01026d18a45124a26100073020926104926100547300000001011d00011a0001380000d001e85300000000010200d8530098531dd81100000001046d01026d18945120946104946100547300073005626100075c00000000072e00010200067c0001100041531001110000fe00068201011d00011a00013801081d01046d01045d01026d01012d11011100015300075a04612105212104a26105626105a46100011c00010a1c281100076000685301e85324245124281100076818846106246100075800076a00034c1dd81100985304946100075c00826d06626100005a00252300000000027208546100000001026d01046d01012d04612100076001081d01011d00011a00011c00010a1c281105a46100010200010400013800076200076400076600021400000001e85300010200034c1dd81100985318945104926100075e00000001026d05626101012d05212104612100826d06626100005200007e00055400232300466306226114826100000005626104a2610000bc0004ae01a66306226100466314826100000005a46105626104a261000102000104,
  0x515300000c01011d00011a00010a00881d00079400812d0002d80001041c18110059130000de0058530000d000013801081d00001400845d0004bc0004f60005000006d00128531c081121e81100000000079400079800515300011200079600811d00013800054c00000000000c0007280000000001020001120001160002c600010600811d0002d800054c00003000000600001000002801011d01012d01045d01081d00011a00069224a45124245126611125e81125a45124612125211100a15300251300a13300a91326245126212126211126281100072e00033608045100000000516300003c00004401011d01012d01045d00013800011a0007920007280006b400515300011c0001120002c600010a00811d24245100001000069200000000516300003c01011d00011a00013801046d01045d01026d0004080004bc00078e00811d00845d00846d0001120051530006ec00001400079010011100011100078c00415320626122226108045120245121a4510004d200547318145118546118946100078600000021211100078a00000020a45120a4610004f400000000515300000c01012d00072801011d00011a0004bc0000140051330000380051630000440001380007880004ce00069801045d1001110001110041530006d20804510461212224510004da00000020211122211101215300000000011a0521212121112121211001110001110006d200000000010200010400500700900700078400515300072801011d00011a00013800846d00845d0054731994610014731a14511a14610004f400000000818d00811d00011410d181,
  0x1040050050050070090071894511492610054730056630056530000960000b60000ac01011d01012d01018d01026d01028d01045d01046d00013800011a0007a400010a00011c0004f20007a620a45121a4512224510126530124730005161562610d62812162611864612061210004ec0006f00005e40007a80006220007aa00000000043208446100000000040800811d00011200818d00056021218120e18100013a00000001012d01011d00011a00010a00011c01018d00040800818d0004bc00018608045118045100051e0044730d21812121812121112121210441210501210006f01001110001a30cc1810041930091930006ea0000640000000007a200040800812d10512100811d00011210111100010400500500845d00078400500700900718945100547300009601011d00011a01081d01045d11111100881d0004bc2028112024512021111c28110001101c08110804511001110048530049130007720006f20058530099131dd81100000000079a00040800811d00011200515300000c01011d01045d00013800011a0007a00004c020245100000000079a00040800811d00011200881d00079400812d0002d80001041c18110059130000de00515300000c01081d01011d0004bc00079e0001100001110002cc21211100000000079a00040800811d00011200881d00079400812d0002d80001041c18110059130000de00515300000c01011d00011a00001400013800069801081d01045d0004bc00079c20a4510804510041531001112121112221110002cc0129131c08111de81100013600000000079a00040800811d000112,
  0x2621210025130000001051212051210451210051330000000d218125218100069e00056000000000040801011d00011a0000060006ae0007ba01046d01045d19a45125a46100073000075600000001011d00011a00013801045d0007c40000100004080007c20006960006920007b400000000811d00845d0007bc08145100000001012d01011d00011a00010a00011c0007be00013801046d01045d0000060000100000280004080006ae00069600072a00070e0007c025211126211100251300213300215319a45125a4512461210007080002a800073000073200000001011d00011a00013800040800001000069601012d00010a00011c0000060006ae00070e00072a0006b200009a0007be01046d01045d1011112011110007bc00513300020c0002a800070826245125a45100247300000001011d00011a00013801046d01045d01012d0007b80000100000280004080006960006920007b400070e00010a00011c0007ba0007bc25211126211100251319a45125a4610007300007560000001011112011110007a200000001046d01045d0002a800075200000000811d00826d1011112011110852610007a200000000033a05112100000024245124211120145100020c00000000081d0004080000d625e81125e8811de8110de8810002f601689300000001011d00011a00013801045d00011000081d0001860001120002c600811d00001000002800040800069224245126611125211126245125a4510025130000000000380006b20000000007a200040800811d00812d00818d00826d00845d00078400011210111111111110512110d181,
  0x24646125a4612624610025230521210000000058530007a21dd81111111100191300000000011000081d00018604412104446100011800066e01011d01012d01026d01045d00011a0007b00007c60001040007dc00811d00812d00826d00845d0002d80002140007d20050070007d00007de00010a00011c0007ae0007ac21a4510004a800000000081d00812d0007d200846d00845d00826d00066e01011d00011a01081d01045d01026d01012d2028111824510007ae04612105212104a26106212100076e00048400900700047400078400000000081d00066e0007c600010401011d00011a00013801081d01046d01045d01012d0000300000060000100000cc0000e40004080006960006920007d80050050007da00010a00011c00072a0007ae0007d026611125211126211100213300215318646124612124a4510002a800073000073200000000010400500500011a00081d1824511c2811242451242111242811016c130006aa01685300020400020a0002720007940058531111111dd81100191300000000040800066e00013801011d00011a00001000069201012d0007d60521212521210007ae0007cc00000000005a00066e01046d01045d01026d01012d0007d404612105a46106212100252306612100026e0002d80007d200000000005a00066e01011d00011a01012d0007ae0007c80007cc2661212461212621210025230000001051212051210007940000000001040050050004f800513311111112111100113300000000040800066e01012d01011d00011a00010a00011c0000060006ae0006b20000280007c80007cc266121,
  0x2014511c1811005c5300000000013801011d00011a00069200069601081d01046d01045d01012d00081d0001040007da00500500010a00011c0007ae00072a0007d02661112521112621110007f000215318a45124a4510002a800073000073200000000081d00040800013801011d00011a0000100006920006960000e40000cc00003001081d01045d1a24511e2811262811262451016c130006aa01685300020400020a0007e20000000007cc10512100052800d1630002d800000026612124612100213300000000010400081d00040800013801011d00011a0000100006920000e400002801081d01045d1824511c28112424512421112428110007e60006a2016c130994510a14510894510852610002040015130090050007641111110050090007ae00513300000000010400011000081d00040800013801011d00011a0000100006920000e400002800003001088d01081d01012d0001860007e40007e600010a00011c0007c80007e80007ea002513002c132521211de8110007b20002d81051210006aa0007942521110002da00000000011000081d0007e400040800013801011d00011a00001000069201046d01045d0001862624611a245100075600073000000001046d01012d2661212664610002d810512120546100079400000000081d00040800013801011d00011a0000100006920006960000e40000cc00003001081d01045d1824511c2811242451242111242811016c130006aa01685300020400020a0007e200000000040800013801011d00011a00001000069200005a01046d01045d01026d01012d08546100026e0007ba,
  0x216306612126618100056000069e0ce1810121a30003800005d00007a200000000011d00001000040800013801011d00011a00069200080a00080c04446104826100080800000001046d01045d01026d0002720002a800026e24245100215300000000011d00040800013801011d00011a00001000069201012d0621212621110007ae0007d000000000010400500500011d00040800013801011d00011a00001000069200000601012d00080600010a0007f000011c0007ae0007d000054800113311112121112100511300000000010400500500011d00040800013801011d00011a0000100006920006960000cc00007e00004000003001081d01046d01045d01026d01012d1c28112424512421112428110006aa0168530007d00007ae04612104a26105626105a4610004840021630126630661210662610664610003520003380005260007e200000000040800013801011d00011a00001000069200007e00004001046d01045d01026d0007d80444610008020002a808546100026e08526124646125a46125626100216300a6632622610007aa00000000040800013801011d00011a00001000069201012d0008002621210007fe0000000007d20002d800000000040800013801011d00011a00001000069200004000005201026d01012d26612124612100232300216305626100073600000020945122181121111100115300000001045d01011d00001400072800079020a45100000000013801011d00011a00069200069600070e01045d0007b401081d0007bc25211126211100215300291318a45124a45125e8111de811016c53181451,
  0x6de2521110000000041230007d804446100000000911300d11311112100000001012d00082201011d00011a00013801081d01018d0006de04612100011c0121a30021a300010a2661812668111c28110005d00006aa0168530007a20007e212118100000001012d00004a00040800013801011d00011a00001000069201018d00001c0007ca00082000082600082200010400082400080000000001011d00011a01018d0e218126218100069e00056000000000010400500500001c00040800013801011d00011a00001000069200082001018d0007ca00004a01012d0008100007ae00082200054800081e00111300d1131111210000002661212461210021a300000001011d00011a01018d24e1810ce18100056000069e0000000001040050050007b600054800113300000000006600002001011d00011a01018d01012d00069e0007ae0d21810ce1810e21810461210121a300000000011d0007c618446108446100445300000000013801011d00011a00069200011d01081d0007bc0007f826611125211126211124211108045100291300485325e8111de81100034c1c181100000000011d0007fa0007fc00000001026d01045d00026e01046d0002a801012d0444610482610007080007200a12610024730892612621210011630007b600000001011d00011a01081d01046d01045d26611125211126211124211100213300251300291318646125a45125e8111de811016c131814512018111c1811005c1300000000001000040800013801011d00011a00069201018d00001c0007ca00080c00004000004a01026d01012d04612104a261,
  0x1492610052730000000007b600084c00116308926100000000013801012d01011d00011a00010a00011c00072a0007ae00069200069601088d01026d01018d00080c00084a00033800084c00d1132661110029130021930de88124e1810006ba0003800000001011110007b60007a200116320926100000026626124a2610021530000000007f026212100000000040801011d00011a01012d01045d01081d0001380000300000100000cc00084200010a00011c0007ae00069200000610011100083a04412100413300084000084404512110512100d13300000026612124612100a13300000000011a00069224245100083808145100000001011d00011a01012d2521110521212521211011110007ae04512100d13300000000083c00d13304512100000001026d01012d26612124612100d12300232304526125626100000000040800013801011d00011a0000100006920000cc00003010011101081d01045d01012d0041230444610007e40008380007ce2521210451210007d200000000011a0006920006961c28112424512421112428110007b40006aa01685310111100020c1c181108045100025a0006dc20181100d85300067c0000000621212621210007ae00082c00081e00000000010400500500013801011d00011a00069200069601081d01046d01045d01026d01012d00082200080c00082c00081e0007ae04612104a26105626105a4610004840021a30004c20004ae0662610664612668112664511c28110003520003380006aa0168530005260007e200000026612124612100a1a300000001011d00011a01012d052121252121,
  0x26611125211124211125e81100291300a9132628110049131c08110000000006dc00d15300001600000000846d00845d00076a00826d00812d00811d01011d00011a00013801046d01026d01012d0008600008680001040002d800086404412104446104826100081e0008660007ae00079804612105212104a26105626106212100075c0003380004840011530004741111110000001011110006ec0007a200415320145108045100000001046d01026d21a4610007ac0004a800000000812d0002d800013801011d00011a00846d00845d00076a00086000826d01046d01026d01012d00413300086200d1330006ec0007a200003800069000415304612104a26105626105a4610804510884610882612214512094512194510624612152610004ae00166300000000812d0002d800500700846d00845d00826d00811d01011d00011a01046d01026d01012d00078400061200900700003800069018946104612104a26105626105a46100075c18446108446100076200075e0000001051210006ec0007a200415320546108846100000001012d0006fe00070000083000083200082c00000004926100116300916306126100416308426100000026626124a2612462612562610022730000000008560494610612610011630000000007780011632092611492610052730000000814510002a800026e26245100a15308045100415300000000013801012d01011d00011a00010a00011c00072a0007ae00069201046d01026d00084800084e2624611a246126226116226101627301666300071a00054800085000d113111121001163089461209261,
  0x7aa0000000007a20007e21211110000000007d800080408446100000000010404446100080e0007d800000000040800079800013801011d00011a00001000069200009a0000e40000cc0000ae00007600002800000600008600003001088d01081d01046d01045d01026d01012d0001100001860001000007dc0007e018446108446100087c0007f80008120007b400070e0814510002a810111120111100010a25a45126245100011c00085a0021530028530024730007ae0852610892610952612521211de8110007b2146261005133016a63001a6306112100000000040800013801011d00011a0000100006920000e40000cc00000600003001012d0007f60007ee00010a00011c0007ae0007cc25212100084800000000010400001000054c00013801011d00011a0004080006920000cc00004a00003001012d04412104446104826100082e00083600083400000000013801011d00011a00069201018d01012d0021530008482621110e218126218106212120111100069e0006ba0007ae0001480007cc0007b60cd1810e11810011a300000000013801011d00011a0006920007bc0008180008121c08110000000000e40000cc00054c0000300000060000100004080007f600013801011d00011a00069200004001046d01045d01026d0008720002a800026e08546100a16324646100000000054c00013800040801012d01011d00011a00010a00011c00072a0000e40000cc0000300000060000100007f60001040006920008700007f02621110007f40000000002d810512100d16300000000811d00011a000030000010000408000692,
  0x40800013801011d00011a0000100006920000e40000cc00007e00007600000600003001046d01045d01026d01012d0001040007f60007ec1844610844610007ee00416300010a00087400011c25212100072a0008700002a800026e08526108546124626125626100085a26226125a46100a6630007aa00000000040800013801011d00011a00001000069200009a0000e40000cc0000ae0000a800002800000600005200003001046d01045d01026d01012d00087e00088a00087600081a0814510002a800026e08045118045125a45124245100010a00011c0007ae00072a00088c2521112521211011112011110007cc00513300081400070200447300000001012d01011d00011a01045d08145124245100010a00011c25a45101026d00026e01046d0002a80001380025530008482621110007cc10111120111100513300081400070200447300000000040800013801011d00011a00001000069201012d0008882521110521212521210007ae0007d00007cc00000000010400087e00040800079800013801011d00011a00001000069200000601045d01026d01012d00088000088200080a00500500080c00088626611124211100215300084804a26118a45124a45100072a00073800073008045100073200000000001000040800013801011d00011a00069200080a00080c0001040050050000cc00005a00000600003001081d01046d01026d01012d0007d00007ae04612104a26105626105a4610121330025230004840004ae1c28112428110661210662610664610006aa01685300088400052614926118946120946120926100d663,
  0x87a00083614e2811ce88100080c0006aa0168530008a000082c00081e0007ae04612104a26105626105a4610121330004840021630004ae2424512428110662610664610003520003380005260007e200000001011d00011a00013801046d01045d01026d01012d26612124612100084800216318245124245124211104a26124a26124a46101666301627300035200077a00000000010400040800013801011d00011a00001000069200004000000601046d01045d01026d01012d00082e04412100413300089c00082c0006de04612100089a06646100026e00086000000000010400082e04412100040800013801011d00011a00001000069200004001046d01045d01012d26612124612100089a0008980002a80007e400a16308446100416300000001046d01026d04a26100a16300216300416306246108846100000001045d01012d00000600040800013801011d00011a00001000069200010400082e04412100413300084418245124612126612100004001046d00073000089400089608446100416300073800a16300000000075626246100000000040800013801011d00011a00001000069201012d24612126612100005a0025230007fe0007c808846100000000040800079800013801011d00011a0000100006920000e40000ae00007600002800000600003001046d01045d01026d01012d00088e1041210441210041130001100001860008900007b400070e0008120007f800010a1011112011110814510002a800011c2624510007ae00072a00215300085a00513325212108526105112100085c000000004113000186000110,
  0x7ae00011100084610011100069200007600000601046d01026d0008b20041330008440008b40008b600d1330008a611112126611100a1331462610162730008b800080c00085400000001011d00011a0001380008560842610002160041630005f600916314926100000005112100085c00000026626124626100a13300000000040800007e00007600001c00001000000600004a00003004412104446104826100085200000000089200011110011100040800013801011d00011a00001000069200000601012d0001040008ae2521110521212521210008300007ae00413304412100082e00081e00000000010400089200011110011100040800013801011d00011a00001000069200007e00004000000601046d01045d01026d01018d01012d00089e0050050050070008a20041330041230008a400082c0006de04612104a26105626105a46100089a06626106646100026e2661812664510008ac01266301a6630624610622610007aa00000000011110011101011d00011a0001380008aa1844610844610041530006f618946100075e00000001026d05626104a26101012d04612100011110011101011d00011a00013801046d00075c0006f60090070041530804510882610008a80007a222146121945121526100166300000000011410d18100078200000000061200d13300000001012d01011d00084400912300d12324211111111100000000010400500500040800079800013801011d00011a0000100006920000cc00007e00007600004000000600003001088d01081d01046d01045d01028d01026d01012d044121044461048261,
  0xce18100002000069e00000000811d00011200846d00845d00076a00826d01011d00011a01046d01026d01012d0444610482610008660007ae04612104a26105626106212100075c0004840090070004740007840000000001120001040008000007d001011d00011a01018d01012d0001100001860008160007fa0007ac0007a200020a0007ae11111100038010d1810461210521210621210000660121a30011930ce18100002000069e00000001011d00011a00013801081d01045d0000100000ae0004080006920008c00001120001160002c60007b026611124211100086e25e81124a45125a451100111002c5326211100000000040800013801011d00011a0000100006920000cc00007600003001081d01045d01026d01012d0008921001110001110008b000084600084200010a00011c0007ae00072a0008ba2521112521210008be0041330008a605112100085c26626124a26124626125626100085a00a27326226100021600000001012d00040800013801011d00011a0000100006920008ba25212125211101045d01081d0000300000cc0008920008b000084200010a00011c00072a0007ae00011100084610011100009a01046d01026d0441210482610008bc0814510002a800026e25a4510007200008500a126100000010111100013800040801012d01011d00011a00010a00011c00072a0007ae00001000069200009a01045d01026d0008680007a224a45125a45126645122112100072000085000000000013800040801012d01011d00011a01045d01081d0000300000100000cc0008920008b000084200010a00011c00072a,
  0x1046d01045d01026d01012d0044730007aa0008300008d400082c0006de04612104a26105626105a46100011c00055401a66300026c00010a06626100026e2664511c281100076600000001011d00011a00013801046d01045d01026d01012d0007aa26612124612100084400a32300a52300055400a16318245124245115626125626125a4610003140002a80000000008d000054c00066e0000e200000200811d00812d00845d00846d00881d00066200011200076a0001100001860001110002040007c40002d40007a200000001011d01012d01026d01046d00011a0008c200811d00812d00826d00845d00846d00881d00011200076a0008ce00086a0001100001860001000001110007fa0007e00007c40001040008160002d80007ac0007a200020a1111110002d40011530007ae14926118946104612104a26105626105a46100566300075c0000bc01266301a6630622610007aa0000000008c200811d00011200846d00845d00076a00812d01011d00011a01012d1001111041210007c40001040008000007d00008cc0521212121110007ae00000000811d0001120007c400846d00845d00076a00812d0001040008000007d00000380002d800500701011d00011a01046d01026d01018d01012d0008c60008ca20211122211120612101213300000000811d0001120007c400846d00845d00076a00812d0001040008000007d00002d800826d00818d0007ae04612104a26105626105a4610621210004840004ae0008c800047400516318446108446100052600075e18946100000011111112111100038010d1810000660121a3001193,
  0x116306112100000000018600011000001000013801011d00011a0004080006920000e40000cc00004000000600003001046d01045d01026d01012d0001040007f60008e40008000007cc0002a800026e0852610007ae24626105212106212100216300000000018600011001046d01045d01012d2661212461212521212621210008480021630007e60002a80000000008d200011d00012d00026d00045d00046d00081d00053e1001110001110441211804511c08110041630041330044730008e000054c00003e00000400009800811d00812d00826d0004300001120008b60008a6000000004c130048530044730041330041530007aa01011d01012d01026d01046d00013800011a0008de00811d00812d00826d00845d00846d00068400011200076a00010400086c0002d810512100078400061200500700900700003a00069018946104612104a26105626105a46100075e0000be01a66300000001011d00011a00013801046d01045d01026d01012d0048530049130044730045231442610043230041330041530041630007aa00008000004200001200000800005400005c00009c0000320000ce0006940007180008d60008d80008dc2521110521211011110006b600069000086c00d13300026e00054a04512105112100916300000000485300013801011d00011a00415300069400071801046d01045d01026d0008da0814510002a800026e24245100a15300000000485300071801011d00011a00013801081d00415300086c10111126611124211100029400000001012d2521210008d400000000071801011d00011a00013801081d,
  0x4080006920000e40000cc0000ae00002800001c00000600004a00003001046d01045d01026d01018d01012d0008e21041210008e80008f00008760814510002a800026e24245100010a00011c0007ae0008f22521112521210d21812521811011112011110007b60007cc0006ba00069e0051330001480611210cd1810011a300000000040801011d00011a01012d00010a00011c0007ae00001000013800069200006a00002400001c00000600005200004a01028d0008480021530008780005080007cc26211110c1811101810006a00006c01011112011110007b60001c300513300531300a1c306112124e28100132315528100000000001000013801011d00011a00040800069201012d0008ea0008ee2521110521210007ae0007cc0007d00000000001040008ea0002d80008e800001000013801011d00011a00040800069200001c00004a01018d01012d00088200080a00080c0008ec00088626611124211100219300010a24e1810ce18100011c0006ba0007ae00038000054800038600113300000000080a0444610442610008080000000001040008e800001000013801011d00011a00040800069200004000000601026d01012d26612124612125212126212100088200084800216324211104a2610007d00007ae00000000001000013801011d00011a0004080006920007980000e40000ae00007600002800000600003001046d01045d01026d01012d0001100001860008e600081200070e0007f80007b41011112011110814510002a800010a26245100011c00215300085a0007ae00072a2521210852610892610007b6005133,
  0x441210008a400413300000001012d24612126612101028d0041232621210444610442610021a30008a014e28100000000001000013801011d00011a00040800069201012d24612126612100005a00004001046d01026d00082e04412100090004a26105a46100216300a52306246100452318446100000001045d00001000013801011d00011a00040800069201012d24612126612100000600413300a13318245100004001046d0007300008fe24a46100073600075608446100000000216300a16300089600416308446100000000001000013801011d00011a00040800069201045d0008fa0001120002c626611125211124211126211124a45100215300000000001000013801011d00011a0004080006920007980000e40000ae00007600002800000600003001045d01026d01012d0008f40041130001100001860001000007e00008f800070e0007f80007b400081208145100010a10111120111125a45126245100011c00251300085a0007ae00072a2521210852610051330008b600000000411300018600011000001000013801011d00011a0004080006920007980000e40000cc00007e00000600003001046d01045d01026d01012d0001040007f60007ec0844610041630008f62521110521212521210007ae00072a0002d81051210008700051330002a800026e08526108546122111121111124626125626125a46100115300266308945126245100000000001000013801011d00011a00040800069200004001046d01045d01026d0008742424510007e600076a0002a800026e24646100a16300000000001000013801011d00011a,
  0x1012d00090a0441210041330006de04612104a26105626105a46100090c00500700090e0662610664612661810009100844610041530006f618946100091201266301a6630622610007aa00000014926100d6630056630007aa20926100000000001000013801011d00011a00040800069201045d01012d00011c00010a24245118245101046d05a46101026d05626104a2610461210008fc00011110011106246100076e0004ae0006f60090070041530008a80804510842610007a222145121945121526100166300000005a46100216300a52306246100452318446100000001026d00000601011d00011a0008fc10011100011100090800082c00090a0441210041330006de04a26101012d04612100010400001000013800040800069200004001046d10512100086c0007a20041530804710844612054710007e80008fe0000000001040002d800082c00001000013801011d00011a0004080006920007980000cc00004000000600004a00003001088d01081d01046d01045d01026d01012d00412300082e00081e0444610442610008360007ae00083404612104a26105626105a4611ce8810121330021630004840004ae0006aa0168532424512428110662610664610003520003380005260007e200000000001000013801011d00011a00040800069200004000000601046d01045d01012d2661212461210009060002a800216300a16326212104412100413300416300a13308446124245126246100076a00000000010400001000013801011d00011a00040800069200079800007e00007600004000000600004a000902005005000904,
  0x6920000cc00007600003001081d01045d01026d01012d00091e2521110521212521210007ae00072a0009200008460008420009220041330008a60008b626626124a26124626125626100085a00a27326226100021600000001011d01045d01081d0001380004080000300000100000cc0008fc10011100011100091e00092000084200084601012d05212100072a00011a0007ae00069225212125211100009a01046d01026d0441210442610008bc0814510002a800026e25a4510007200008500a126100000000040801011d00011a01012d0521210007ae00001000013800069225212125211100000600010400083000413304412100082e00081e0000000008fc00011110011100001000013801011d00011a0004080006920000cc00007e00007600001c00000600004a00003001081d01046d01045d01026d01012d00091800084600084200010a00011c0007ae00072a00091a00091c0041330008b40008b60008a600d13326611111112100a1331462610162730008b800080c0008540000000441210444610442610008520000000008440008480041330441210000000008fc00011110011100001000013801011d00011a00040800069200005a00004000000601046d01045d01026d01012d00090800082c0009140002a800026e0009160441210041330006de04612100090e00000000010400001000013801011d00011a00040800069201012d00082e00080c0008360000000001040008fc1001110001110009080002d800082c00001000013801011d00011a00040800069200007e00005a00004000000601046d01026d01018d,
  0x1046d01026d01012d04412104446104426100080000086600081e0050070007ae04612104a26105626106212100075c00048400900700047400078400000000093000092600811d00011200845d00846d00076a00881d00826d00812d01011d00011a01046d01026d01012d0007c40041130001040001100001860001000002d80007fa0007fc0007e00007ac0007a200020a1111110002d40011530007ae14926118946104612104a26105626105a46100566300075c0000bc01266301a6630622610007aa00000000092600811d00011200845d00846d00076a00812d01011d00011a01012d1001111041210007c40001040008000007d000092e0521212121110007ae00000000811d0001120007c400845d00846d00076a00812d0001040008000007d000003801011d00011a01046d01026d01018d01012d00092800092c20211122211120612101213300000000811d0001120007c400845d00846d00076a00812d0001040008000007d00007ae00092a04a26100000000811d0001120007c400845d00846d00076a00812d0001040008000007d00002d800826d00818d0007ae04612105626105a4610621210008c80004840004ae0007a200047400052618946100091200000000811d0001120007c400845d00846d00076a00812d0001040008000007d00002d800818d01011d00011a01026d01018d01012d0444610442610008660007ae04612104a2610621210008c800048400047400000000013801081d01011d0008fc10011100011100092400011200011600086e0000000008fc00011110011100001000013801011d00011a000408,
  0x54a04512105112100916300000000071801011d00011a00013801081d01045d01026d01012d00010400083000082c0002d80006de04612104a26100011c00055401a16300026c00010a00026e00d1631c28111111110006ac00034c0099131dd81100000000093e00054c00066e0000e200000200066200811d00812d00845d00846d00881d00011000018600011100011200076a0002040007c40002d40007a200000001011d01012d00013800011a00092600811d00812d00845d00846d00011200076a00093000093200011100086800093600093c04412104446104426100093400081e0008660521210007ae00000000013801011d00011a00092600812d00846d00811d00011200845d00076a0009300009320001110009360008680001040002d801046d01026d01012d0041330008a600003800069004612104a26105626105a46100093a0000bc01266301a6630624610622610007aa00000001026d00092600811d00011200093200011100093000413300812d01011d00011a00013800845d00846d00076a0008680001040002d80009360008a600003800069005626104a26101012d04612100826d01046d00093818946100075c00091200000000092600811d00011201011d00011a00013800093000845d00846d00076a00093200011100086800010400812d0002d800093600500700826d00818d0006f60090070041530007840804510842610007a222145121945121526100166300000010512100086c0007a200415320546108446100000000812d00811d0001120001040002d800845d00846d00076a00826d01011d00011a,
  0x40800069225212124612126612100004001046d01026d00094e04a26106246100216300000001012d00001000013801011d00011a00040800069225212124612126612100005a01046d0007c80025230008961a246100073000000001012d25212100012326212111018100082200082000000001012d00001000013801011d00011a0004080006922521212461212661211001110007980000e40000cc0000a800000600003001081d01045d0009480001100001860001000008e80008f60007f60040051101210007ec0001630884611884610007ee0021332621110007f41e28111a24512628112624510007fc0994510894510a14510006aa016c130006cc001c130015531dd81111111100591300000000094000011d00012d00026d00045d00046d00081d00053e1001110001110441211804511c0811004133004523004513004473004c1300094600054c00000400002600009800811d00812d00845d00846d00031e00043000011200d5130006120000000048530041330041530007aa01011d01012d01026d01046d00013800011a00094400811d00812d00826d00845d00846d00068400011200076a00010400086c0002d81051210007840050070008a600900700003a00069018946104612104a26105626105a4610009120000be01a66300000001011d00011a00013801046d01045d01026d01012d0048530049131442610043230041330041530041630007aa00008000004200001200000800005400005c00009c0000320000ce0006940007180008d80009420008dc2521110521211011110006b600069000086c00d13300026e,
  0x20546100089624a46124646100216300000000010400001000013801011d00011a00040800069200009000001c01046d01045d01026d0001230008001101810002a800026e0852610008200008262562610022c300000000010410011100001000013801011d00011a00040800069200007e00004000001c00000600004a01046d01045d01012d00094826612124612125212100094a00094c1101210009580009540009560009600002a80007e400095c00000000010401011d00000600001000013800011a00040800069201012d26612124612125212100095800095400095600007e00004000001c00004a01026d00095000095c00095e04a26100000000001000013801011d00011a00040800069201026d24a26104526114526114a26100007600073600056e01627308846109846100066300527309426120526100000000010400095401012d25212124612126612101011d00011a01046d01026d01018d00a16300216300016300082608846118846100062200083224e1810ce18100069e00095a00d12304526104546125626126226125a46100a66314826100466300000011111112111110d18100119300000024211126211100213300000001012d00001000013801011d00011a00040800069225212124612126612100004001046d01045d0009520002a80007e400a16304846100016300000000500500912300d12311111100000001012d00001000013801011d00011a00040800069225212124612126612100004001026d00095004846100016300a16304a26124a26100057604526100000001012d00001000013801011d00011a,
  0x7ca22111121111100069e0006ba10c1810005e800119300d1a30cd1810000000009621051210007a20009480009641101210001040002d810011100001000013801011d00011a00040800069200007e00004001046d01026d01012d00096800016300096a00096c08846118846100097804612114626118646124646124626101666300036200000000007e00040800001000013801011d00011a0006920007a200010400096c08846118846100097600000600097400097200000000013801046d01045d01026d14a26104a26118a45124a26124a4610166630003620000002661110009580000000001040007a200096c18846108846100001000013801011d00011a00040800069200079800007e00004000001c00006e00004a01046d01045d01026d22111121111100115300096e26645126626126646118945120945114526120526100036200018614826120566100447300427300d47300d27300097005a46100076200000000040800007e00007601011d00011a00013801045d01026d00073001627319a45115626101a66300000011012101011d00011a01028d01018d00216300082600062210c18100a1a324e28124e1810ce18114e28100069e0006c80011930cd18114d28120d28100d3830006d600038300055415428100466300000000001000013801011d00011a00040800069200004001046d0007e820546124a46124646126246100216300000004047104846120547100096600000000013801026d01012d0008700006b404612104a26101a16300000000001000013801011d00011a00040800069200004001046d0007e8,
  0x13801011d00011a0004080006920000e40000cc00000600003001045d01012d00094800096200098000098800098a0007d00009840007ae00027200011c24245100010a00000000001000013801011d00011a00040800069200001c00000600004a2521110009860009820000000001100001860007f60000000001040002d801018d01012d01011d26611124211126211100097400219304612124e1810ce1810008200006ba10c1810005e80005b40005b600d1a300000000098010013110011100001000013801011d00011a0004080006920007980000cc00003001081d01045d01012d0007d00007ae00011c00010a1c28112424512428110006aa0168530008840002da2111312211311dd81121d81100115300d8531c081120945100485308045100000000001000013801011d00011a00040800069200001c00012300080a1101810008200008100007ae00081e2661112421110021930000000001040009620002d810011100001000013801011d00011a00040800069200007e00004000001c00004a01046d01045d01026d01018d01012d00094810512100096411012100097c0002a800026e0852610854610007e424626125626125a46100266300a66326211100082626226110c1810005e80005e400097e00016300a1630521210d21812521810007ae0006d600069e0051330d11810cd1812211110011930000000884611884611482610046630000000009480009620009641051210001040002d810011100001000013801011d00011a00040800069200001c00004a01018d01012d0007a200097a2521110521210d2181252181,
  0x11a00040800069200009a0000e40000cc0000ae00007e00005a00004000002800001c00000600004a00003001046d01045d01026d01018d01012d00098c00098e0814510002a800026e24245100010a00011c0007ae00099000099200099a2521110d218125218120111110111100069e0006ba0051330001480511210cd1810005b60011a30611210e118110c1810005e800000000000600004000005a00007e00009a00040800001000013801011d00011a00069200098c0000300000280000ae0000cc1001110000e400098e08145101045d01046d0002a801026d00026e01012d24245100010a00011c0007ae00099000099200072a25a45100005200094800080c26211126245120111110111100018608045118045100513305112100099411012100099600099800016304846100447300070200000000a16300916324646108946100000026246106146108946100116300000000040800001c00001000000600004a00012300087811018100000001012d01011d00011a01045d24245100010a00011c25a45110011100013801046d01026d0009482461212521210008480007f000a47300a16300a52300097400050811012126245100016300052320111110111100018608045118045100017c0051330044631a246126246104826101666300072000071a00000000001000013801011d00011a00040800069201045d24245125a45101026d00026e01046d0002a800009a00007e0852610007e424626125626100a66300072000247300a4732624510001860804511804510005360000000008760007f8000186000000100111000010,
  0x99e00001000013801011d00011a00040800069200007e00000601046d01026d01012d0009480009aa05212125212100083000072a10512104512100080000413300087000086c0007a204047105012100057600415320547100016300086008846108826126646124646125a4610008962052610026632562610000000009a000011100010400099e00001000013801011d00011a0004080006920000e400004000000600003001081d01045d01012d0009480009a800082c10512104512100080000096800086c0007a200415300096c0804510884610001630501210041330006de00d13304612100060e1824511c28112424512428110006aa016c13221451219451001c131dd81121d81100d9131c081100491300000000001000013801011d00011a00040800069200004000001c00004a01026d0009500009a20009a40009a604a26100095e00000001012d24612126612100a16300216300416300082608846100061e0001630d01a10008320041930006fe00000000095605012100000000001000013801011d00011a00040800069200001c00004a01012d0001230008282621210d01810008220041930006fe00000000010400099e00001000013801011d00011a0004080006920000e40000cc00000600003001012d0009480041130001100001860001000009880007e60040050007ec00010a0004ac00011c00416300072a00087400087025212100000000001000013801011d00011a00040800069200002801045d10011100099c0001120002c626611125211124211126211125a45100251300000010011100001000013801011d,
  0x1011d00011a00013801045d00527300547301627300073000050818245100010a00000000013800040800072a01011d00011a0007ae0009b00009a000094800099e0001110009ac0009ae00082c00010400500500001000069200079800007e00007601046d01045d01026d14a26118a45124a26124a46124a4510162730166630007300007320009b408045111111100415300086c00000000013800072a01011d00011a0007ae05012100010400500501046d01026d1462611864612464612462610162730166630007300009b411111100086c0007a200d16300415300016308846120946100077600000005012100010400500500113300085604826100016300916314926118946100527300d6632214610005e400000000013800040800072a00010400500500001001011d00011a00069200079800007600004001026d00a16300216300016304826126226116226101627300085600077a1111112092610007a20000000009a000094800099e0001110009ac0009ae00082c00001000013801011d00011a00040800069200004000001c00000601045d01026d01018d01012d00012300082800083600081e0d01810007ae00419304612104a2610006fe01213300216300048400048024245126618100038000086c0007a200415300052608045120945100000000010400500500001000013801011d00011a00040800069200001c00000600004a01018d01012d2661212461210009a200d1230008a400095400912300413324211111118105012100213324e18126218100a1930008320041930001a30cc1810000000009a0000111000104,
  0x1110009ac0009ae00082c00010400500500500700001000013801011d00011a0004080006920000cc00007e00004000003001081d01046d01045d01026d01018d01012d0501210009be04612104a26100011c00010a1c28112424512428110006aa0168530009c02661812662612664610009c40006f60090070041530008a80804510007a22214510018531dd81121d81100d9131c081100491300000001046d05a46101026d05626104a26101012d04612114926118946100075c0009c200566300d6632092610005e400000005626104a2610004ae01a6630622610005e400000000a1630021630001630624610484610000000009b00501210009a000094800099e0001110009ac0009ae00082c00010400500500001000013801011d00011a00040800069200079800009a00007e00007601046d01045d00072a0009b60009b80009b22664510009bc00086c00d16300415300016308045108846100073200073019a4511824511a246101247300000000001000013801011d00011a00040800069201046d0009480009ac0009a000099e0001110009ae00082c0009b005012100007600007e0009b60009b80009b226646101026d26626101045d26645101081d26681101018d26618101028d2662810007ae0001040050050050070000f000001c00007000005200004a01088d11111110d1810008a80011330090071492611894610009ba2212812218112212612214510006d81c08110542610804510de8810d62810ce18100032300028c01a3230093230048c30049830d528101a8c301a98300d8c30099831dd811000000000408000076,
  0x1040009ac0050050009a000011100099e00001000013801011d00011a0004080006920000e400000600003001081d01045d01012d0009480009ae00082c0009c60041330006de0008a604612100060e1824511c28112424512428110006aa016c130009d200086c0007a2004153080451219451221451001c131dd81121d81100d9131c081100491300000000094800004a00001c00001000013801011d00011a00040800069200099e0009a00001110009ac0001040050050009c601012d0009ae00000600082c0041330006de04612101018d00004000007e0009c82661810009ce0009d000061e01046d26646101026d26626101028d2662810000cc01081d0008a600060e1c28110168530000300006aa24281101045d2424511824510562610050070000aa00009000005211111110d1810008a800053c0090070006fe0ce18114e28114926118946100419300069e0162c30166530009ca0cc18100119300d6532092612094512212810804510d428100016600032300019001a32300932300d2c30d528100000000061e0d01810009cc0041930006fe0002de0004760005b600000000001000013801011d00011a0004080006920000cc00001c00000600004a00003000082000082600082a00000000061e0d018100053c0041930006fe00000000001000013801011d00011a0004080006920000aa00004a01028d0007e200565312118101665300061e14e28100053c00000001026d04a26101012d04612101046d00089a00055400a1630021630041630624610622610984610942610006630000000009b00009a000094800099e,
  0xa800086810111124a45125a45100086c0025530041532624510804510000000000300000060000100000280000ae0000cc0009e20004080000e400098e00011100099e00013801011d00011a00069201045d26611126645100086800000000099e00001000013801011d00011a00040800069200079800009a00007e00007600000601081d01046d01045d01026d01012d0001040009d60002a800026e0009de2521110521212521210008300007ae0002d80009e00009900852610854610007e41051210007cc24626125626125a46100513300266300a6632622610005e40041330001100001860001112628110007fc00000001026d01045d00026e01046d0002a80001040002720007d000500725a45124245100011100900500074000413300054a08946108926108045118045104047100085a00072000053626246100000001026d01045d00001000013801011d00011a00040800069200026e01046d0002a800099e00007e0000400009480009d80852610854610007e424626125626125a46100a16300216300a6632622610009dc0000000009da04846105846105426100066300000000416300097e09846109426100066300000001026d01045d00026e01046d0002a800027200080c24245126245100a15300018608045100415300000000010400099e00001000013801011d00011a00040800069200001c00000600004a01018d01012d0009480009a00001110009ac0050050009d42521110521212521210d21812521810008300007ca0007ae0006ea0006ba00413300081e0041930501210cc1810001a30005b400d1a30005b6,
  0x2624510024d3002c131ce88125e8110006aa20181100025a1c08110049130000000009e400013800040801012d01011d00011a01045d01081d0000300000100000cc0009e20000060000280000ae0000e400098e00084200010a00011c00072a00011100099e00069200009a00007e00007600002400001c00004a01088d01046d01028d01026d01018d0009e600d11300086e1c18110009ec0009f00007f000215300231300219300085a14a26118a45124a46124a4510d628124e1811ce881016273000730016c131814510006ba005c130009f40000000009f210512100000011112100094800038000085805012104826100039c0001630005240091630000001c181101011d00011a00013801081d01045d0009ee01685300034c0058532018111c08110048530804512624512014510000001de8111e281100a9131c08110049130000000000300000060000100000280000ae0000cc0009e20004080000e400098e0009e600d1130009e400013801012d01011d00011a01045d01081d00084200010a00011c00072a00011100099e00069200079800009a00007e00007601046d01026d0009480041330008440008b400a1331462611864612464610162730166630007301051211111210008580009e80009ea00215300a15300415308045126245100073200000001045d24a45100052a00073208045118045100447300000004926100071a0552610594610004100091630009dc0000000009e401011d01045d01081d0001380004080000300000100000cc0009e20000060000280000ae0000e400098e00084200011100099e00011a000692,
  0x1018d01012d0009480009e20009f80814510009de2424510009902521110521212521210d21812521811011110007ae00072a00069e0006c6000a080001860001000001110007c62624510040050004ac0004f800085a0041630051330892610091630511210000000006ba10111101045d08145124245125a45101026d00026e01046d0002a80009480009fc0404710009fe262451080451180451000a0600054a089461089261262461000720000536000000101111000a040051330001480511210011630e1181061121000a020501210000000005d0000526050121000a02000a000511210091630009960001630484610000000d11810cd1810005b60091c30001a30041c30cc1810000000006d600d1930001a30041930cc18100000001045d08145124245125a45101026d00026e01046d0002a801011d00011a00013801088d01081d0024730024d3002c1300085a1462611864612464611ce88125e8110892610952610166630994610006aa1c18110004100016630059132211210a12610a14610005e400000001045d24245125a45101026d00026e01046d0002a800094800413300d1330511210009fa26245108045118045100416300447300916300a47308946124646100000000013801046d01026d00247300085a1462611864612464610892610166630009e80011630a12610000000009e200099e00001000013801011d00011a0004080006920000e40000cc0000ae0000a200002800000600003001088d01081d01045d00098e0001110008420009e40009f625211100086810111124a45125a45100086c0007a2004153080451,
  0x7a200d13300415320526120546100003800069009426109846104612104a26105626105a4610006630002280000bc01a663000000004133004123000798000a0c00812d00811d0001120001040002d800845d00846d00076a00818d01011d00011a00013801046d01026d01018d01012d0009480008a600003800069004612104a26105626105a461000a1800086c0007a20041530804512094512194512214510011532111810d118100062200d1a300050a0ce1810006ee0041930d01a1000a1a0624610622610006f400d16300004401a16300000000811d00011200845d00846d00076a0007a200826d0004840004ae00d16300166300016321526108826100000001011d00011a01081d000a0c00811d00011200413300812d0001040002d80008a601012d00003800069004612100060e1c2811000a1201045d18245101046d05a46101026d05626104a26100500700412300845d00846d00076a00826d00818d00013801028d000948111111000784009007149261189461000a140056630056530004ae0000ac01665314e281000a160006220005b4000476000000000826000560000020000000000a0c00845d209451000a100804510000000000de0006aa000000000a0c00811d00011200845d00846d00076a00881d000a0e1c081122181121d8110019130000000049130048530099130007721dd81100d85300000000013801081d01011d00099e000a0a0001120001160007b000086e00000000099e00001000013801011d00011a00040800069200009a0000e40000a200007e00007600006a00001c00004a00003001045d01026d,
  0x4113000a0c00812d00811d0001120001040002d800845d00846d00076a00826d01011d00011a00013801026d01012d000784105121005007009007149261189461000a2600527300547300566300007a000a2c0461211462610162730000000000bc00007a00076a01011d00011a00013801046d01045d01026d01012d000a2a0008360009c401627300073014a26115626116226119a4511a24610005e401a66300000000007a01011d00011a00013801045d01026d000a2801627300073014a26119a4511824510004d200000001046d01026d04a26105626105a4610004ae000000000a0c00846d00078400811d00011200845d00076a00010400812d0002d810512100500700900718946100826d14926100818d10d181111111000a1e04027101011d00011a01088d01081d01012d00094820926120946120927104826105426105846100066300d6630000bc000a221ce8811c281100010a00055e00419300011c0007ae000a241e288100081e2622710cc8810501210009b60001a300028400047600000001012d01011d00011a00010a00011c10d18111111100055e00419310512100011200013a0005600011930d01812211210002840004802462710009b6000000000a0c00078400811d00011200845d00846d00076a00010400812d0002d810512100500700900711111101011d00011a000a12000a1400000001046d01026d04a26105626105a46101a663000000000a0c00812d00811d0001120001040002d800845d00846d00076a00826d01011d00011a00013801046d01026d01012d000948004133000a1c10512100086000086c,
  0x11a00013801045d01012d00527300547300007a000a3a00010a00011c00073001627318a451000508000000000a0c00846d00078400811d00011200845d00076a00010400812d0002d810512100500700900718946111111100881d01011d00011a00013801081d01045d1824511c2811006c53006853000a120000b20000d0005c530007e21dd8111e18110099131c0811004913000000000a0c00078400811d00011200845d00846d00076a00010400812d0002d810512100500700900700818d10d18111111100828d01011d00011a01088d01081d01012d000948000a222094511ce8811c281108045118045100010a00055e00011c0041930007ae0004f200113300081e00447322128105012100028c00028400004e000000000798000a0c00812d00811d0001120001040002d800845d00846d00076a01011d00011a00013801046d01012d000948000a1e000a2e00086c0007a2004153080451209451221451001153211121050121000a3404612118646100072a00073000d16300073200016300086000000000811d00011200845d00846d00076a0007a200812d2094510007982214510011532111210501212194510001040002d800826d01011d00011a00013801046d01026d000a3200072a00d16300016300086004846104826100039c21526100077a0007300016631a2461000a2a00000000811d00011200845d00846d00076a04a26105626105a461000a3006246104846100016300d16300004401a16300000000811d00011200845d00846d00076a00086c00415300812d000484000a1a00d163000860000163000000000a1e,
  0x10a0004da00011c206461088461000a4600413305012100016300d1630006f80000000001120001040002d800d1330006de000038000000000a0c00811d00011200845d00846d00076a000a420007ac00812d0001040002d800818d01011d00011a01081d11111100078410512110d18100500700900720945100051e1c2811202811000a141c08110000de0006ce004913000000000a0c00812d00811d0001120001040002d800845d00846d00076a00826d01011d00011a00013801046d01026d01012d000948000798000a36000a3e00086c0007a2004153080451080471209451000a400461211462611864610007ae00072a00627300073000d13300007a00413300077a00078000000000818d00811d00011200845d00846d00076a0007a22094510007982214510011530d118121118100812d2111212194510041130001040002d800888d00881d01011d00011a00013801081d01045d01018d000a340041330006220005aa00d1a31824511c281100050a006c53000a120ce1810000b20006ca006893001c530000720000da1dd81121d81121d88100d98300d89300d913000144000000000a36000a0c00812d00811d0001120001040002d800845d00846d00076a00826d00013801081d01046d01026d01012d000784105121005007009007149261189461000a3c000a22209261209461209451000a381c28110804511804510461211462611864610004f200666300053600008200d663000000000a0c00846d00078400811d00011200845d00076a00010400812d0002d810512100500700900718946100826d149261000a3601011d,
  0x826d0004da0004c20804511804510007d00044730004e2205261048261000518000000000a0c00811d00011200845d00846d00076a0007a221111122111100812d0007c40001040002d800826d01011d00011a00013801081d01012d000948000798001153209451209261080451180451000a521c281100010a00011c0007ae00072a0004f20007d000d1630044730007f2048261000163000000000a0c00845d0007c400811d22111121111100079800115320945108045100011200846d00076a00881d01011d00011a000a120002da1dd81121d8111c081100485300077200d85300000000812d00811d0001120007c40001040002d800845d00846d00076a00818d01011d1111110007841211110002d400095a10512110d1810050070011a3009007000a4e2021110007ac00051e20945100000000006600002001011d00011a01018d01012d0007ae00069e00081c0461210ce18110c1811101810003720001a3000000000a0c00811d00011200845d00846d00076a01011d00011a000138000a4a0007c4000868000111000000000a0c00811d00011200845d00846d00076a00881d00818d00812d01011d00011a01018d01012d000948000a480001100001860001000001110008c40007fa0040050008160007ac0007a200020a1111110002d400095a10512110d1810007ae0000200011a304612100069e00006600081c0ce181000622000372000000000a0c00812d00811d0001120001040002d800845d00846d00076a01011d00011a00013801046d01045d01012d000948000a42000a440004ce00086c004153080451202451222451,
  0x1011d00011a00013801046d01045d0009480008680001040002d8000a60000a6400086c0007a2000a46004153004133080451209451221451000a6600115300072821212120245122245121a45120a451050121000a6800086000016300d1630006f800000022145120945100039c0011630004d20006f82064610001630484610000000041932111212111810d11812111910501210cc181000a000001a300004e00d1a300000001011d00011a01018d0d2181000a6000419301012d05212100818d00812d00811d11111110512110d1810006f0000a620007ae0001502121810001a30cc18100000000812d10512100811d11111100011200818d00913300113300081e0041331211a105012100028400000000818d0004fa0006ea000020000000000a0c00811d00011200845d00846d00076a00881d00818d00812d000948000a4c1001110007c4000a5c0001100001860007fa0008160007ac0007a200020a1111110002d400095a10512110d181000a4e0011a3000000000a0c00812d00811d000112000a4c1001110007c40001040002d800845d00846d00076a01011d00011a00013801046d01026d01012d000948000a500007a2221111211111000a542021110004ce00010a11012100011c0004f2000a56146261186461206261000a5a000a580482610542610001630005220006f80000000007fa20945100115300000008045118045100447300000001011d000a4c100111000948000a0c000a50000a5420211100811d00011200845d00846d00076a00812d0007c40001040002d801012d00011a00010a00011c0004f22221110007a2,
  0x1028d01026d01018d00045d18045100046d00028d00026d00018d00012d0009480002d810512100d4630006fc0041330404710501210005e4209471000080000a7600050800a15326618126647126626110d1811492610002b000d66319a45118646101a6630d62810006fa000a7800004c2661a10011932211a1000000000a7000012d00011d1001110001110006fc00413305012100028d00018d0009480006fa00004c00069e0001a300001e0003b800000001026d000a7000011d00011100045d00026d24a26124a47100052400000000013801011d00011a000a7000011d00011110011100053e00415300001200069400081d1c08110048530000ce00491300003200010201081d1c28112428110006ac00034c0099131dd81100000000013801011d00011a000a7000011d00011110011100053e00415300001200069400081d1c08110048530000ce00491300003200010201081d01026d01012d04a26100011c00026c00010a1c28110006ac00034c0099131dd811000000000948000a6e00054c00066e0005c200000c00001800066400811d00845d0006220001120040050001000006760004fa00067200020c00000001011d01012d00011a000a0c00811d00812d00845d00846d00881d00011200076a000a5e052121000a6c0001100001860001110007fa0007c42121110007fc0007ae0007a20002d400000001012d000a5e052121000a0c00812d00811d01011d00011a000a6a1001110007c4212111000a540007ae0002d400000001018d000a5e0d218101012d052121000a0c00811d00011200845d00846d00076a00818d00812d,
  0xa7000011d00011110011100053e00415300001200069800069400010201046d01045d01026d111111009153000a840002a800026e08945100a15324245100000011111100013801011d00011a000a7000011d00011110011100053e00415300001200069401045d000a72000a74000a7c000a8224a45126645100a153000000000a7000026d00046d00012d00011d10011100011101011d00011a000a721051210006fc0041330005e40000800501210001020001040002d8000a7400010a00053e00415300013800001200069800915300069401046d01045d01028d01026d01018d00028d00018d000948189451000a7a000a8000050800a153000a7e26618126626110d18114926100566301666319a45118646101a6630d62810006fa00004c2661a11211a100000000013801045d01026d14a26118a45124a26101e66314926100d663000000000a7000026d00046d00012d00011d10011100011101011d00011a000a720006fc0041330005e4000080000a7400010a00053e00415300013800001200069800915300069401046d01045d01028d01026d01018d00050800a15326618126626110d181149261001193005663000a780166630d628119a45118646101a66300000000013801011d00011a000a7000011d00011110011100053e00415300001200069400010200010401012d00045d18045100046d00026d00012d26612100095400a15300071200056e000536000000000a7000011d00011110011100053e00415300013801011d00011a000012000698009153189451000a7400010a000a7200069400010200010401046d01045d,
  0x41330005e4000080000a80000000000844000008000000000a8800013801011d00011a000a7000011d00011110011100053e00415300001200069800069400081d1c08110048530000ce00491300003200010201081d01045d1111110091530006da000a8c24a45126645100a153000000111111000a72000a7000011d00011110011100053e00415300013801011d00011a000012000698009153000a8801045d01081d00069400081d1c08110048530000ce0001020049130000320006da00045d18045100451300002a00010401046d01026d01012d00046d00026d00012d189451000a8a26612100095400a51300a15300056e19a45125a46121a66114a26124a2610005360002b000009c00000001011d00011a000a7000011d00011110011100053e004153000138000012000698009153000a8801045d01081d00069400081d1c08110048530000ce0001020049130000320006da00010a000a7200010401046d01026d01018d00046d00028d00026d00018d00012d0009480002d81051210006fc0041330501210005e4000544000080006007000a8000013200a15300012226618110d1810006fa00004c20e1a10001a300055e0003b800000000013801011d00011a000a7000011d00011110011100053e00415300001200069400081d1c08110048530000ce00491300003200045d18045100451300002a00010201081d01046d01045d00046d00026d000a8626611124211100a51300a91300a15305a46125a45125a46125e8111de8110002a801e85300077018945104946100053a000536000080000a8000000000013801011d00011a,
  0x26e00026c00a1531c2811242451000a9601e85308945100d9130098531dd81100000000826d00845d00021400000000010200010401011d00011a00013801088d01046d01026d01012d000a7000045d18045100011d00011110011100053e00046d00028d00026d00018d00012d000948000a9400811d00812d00818d00826d00845d00881d0007841111110002d810512110d181000214005007009007189451149261000a9800010a00011c0004f2000a5800053605012100d6630000be000a9a1ce88100055e0003b80041930001a300028400056814626118646101e66300000000010201011d00011a000138000a7000011d00011100053e00081d1c0811004853100111004913000a960099131dd81100d85300034c0000d200000000010201011d00011a01081d01045d000a7000011d00011100045d18045100081d1c0811004c131001110049131824511c2811000a960099131dd81100dc130000e801ec130000000006ce00003600000000010201011d00011a00013801046d01045d01026d000a7000011d00011110011100045d18045100451300053e00415300001200002a000694000a920002a800026e00a1531824512424512421110006a409945111111100951300000000013801011d00011a000a7000011d00011110011100053e00415300001200069400081d1c08110048530000ce00491300003200045d18045100451300002a00010201081d01046d01045d01012d00046d00026d00012d000a8e00082c26611124211100a51300a91300a15305a46125a45125a46125e8111de81101e853000770189451049461000a90,
  0xaa0000aac00086c000a9e0000120000ce0000b00006940002a800026e00026c000aae25a451000264000a9601e85300d9131dd811009853000ab00041330005e400054a000080000000000102000830000008000000000a7000011d00011100053e00081d1c081100485301081d00013801011d00011a100111004153000102000104000aac00086c000a9e0000120006940000ce01045d01046d0002a800026c01026d00026e00045d180451004c530000b000491308945100076a25a461000264000a9601e85300d9130098531dd81100000001018d000aa00d218101012d05212101011d00011a000138000a7000011d00011110011100053e00415300028d00018d00012d000948000aaa00001200069425211125212125218111111110512110d1810006fc00413305012100054000004c2521a12121a11211a1000aa400000001018d000aa00d218101012d05212100010200010401011d00011a01081d000a7000011d00011100045d00028d00018d00012d00094800811d00812d00881d000a9e1111110002d8000a9a1c28110004f2000a58050121000aa60001a30003b80004fa000aa80000000006c400002200000000818d10d18100812d10512100811d1111110005b40000680006d4000000000a7000011d00011100028d00018d0009480011a30011930006ba00069e0000500000220001a30003b80000000000d201a85300000000010200010401011d00011a00013801081d01046d01045d01026d000a7000011d00011100053e00081d1c0811004853100111004913004153000a9c00086c000a9e0000120000ce0006940002a8,
  0x9913000000000abc00400500033200093400012d000000000aba000ab81dd81101011d00011a01012d00011c00010a04612114926100013801081d000ac200034c000ac00004bc20281100026d00046d00053e0048531dc81100085318846100097e00075e000abe000000000aba000ab801011d00011a01012d00011c00010a0461212428510000d00000d200026d00046d00081d00053e2098510048530056631dc811000abe00085300097e000000000abc000aba000ab81dd81101012d04612101011d00011a00013801685300034c00585321d8112092612094610001fe0048531dc81100085318846100097e00075e000abe000000000a200000be000000000aba000ab80000fe000000000ab80000fc000000000948000a7000011d00081d1001110001111c0811004913000ab600054c0005c200002e00811d00881d00061c00025a04047100067400001a0004fa000000000a7000011d00011100053e00045d18045100081d1c0811004c5300485310011100491300415301011d01026d01045d01046d01081d00013800011a000ab2000ab400011210111100086c08145100845d0000120000ce0000b00006940002a800026e25a45100026c00026400025a000a96000000000ab201011d00011a000138000a7000011d00011100053e00081d1c081100485310011100491300415300811d0000120000320000ce0006940008dc25211100000001011d00011a00013801081d01046d01045d01026d000a7000011d00011100053e00045d18045100081d1c0811004c5300485310011100491300415300046d00026d00012d000102000104,
  0x189451000ae601046d01012d04612101026d04a261056261000ae005a461000ae800075c18846100075e00076200000000026d00046d00097e00000001012d04612100d663000abe000000000ab801011d00011a01012d00011c00010a04612101045d0004bc20245100026d00046d18845100097e00075e000abe00000000034c00d8530000d2000000000abc00053e0004ac00075c000000000ab8000102000adc00033600012d00081e0004bc0007ae0000000001020001040002d80008a60006de00003a000000000ab8000ac600845d000784000102000104000a9e00812d0002d810512100500700900718945100826d14926100818d10d18100046c00811d11111100881d00846d01011d00011a01081d01018d01012d04612100011c000ac200010a1c2811000ac4000ac8000ad20011a3001913000ad600018d00081d00088d00055000040a000ad800011d00012d000ad4000aa810412110c1910ce1810001a3000568000000000aba004113004913000ad4000552000144000000000ab80004bc000a12000000000ab801011d00011a01018d00040a000aca000aa80ce181000000000ab8000aba00812d10512100881d00818d00811d01011d00011a01018d121121121111121181121191000aa80ce181000aca000913000ad01dc81100491310412110c1910004900001a300056800000001081d1c281101011d00011a000138202811000ace0168530000002218111e1811005853000000000ab8000aba000abc00091309c8511dc851004913000370104121004007000000000abc00812d10512100037a00049e000568000000000a96,
  0x812d105121000ade000af6052121000000000aba000ab801046d00826d00845d00846d000102000104000a9e00812d0002d800078410512100500700900701011d00011a00811d000ade01012d04612101026d04a261056261000ae001081d00011c00010a1c281100818d10d18100046c11111100881d00013801088d01018d000ac6000ada000aea000af40048530008531dc8111dc88100081d20281100002000685300069e0000d00ce1810e2881000ace0004800011a3000000000ab800881d000102000104000a9e00811d11111101081d01011d00011a01012d00812d105121000ade00011c00010a1c281101046d00826d00845d00846d0002d800078400500700900704612101026d04a261056261000ae0000ac6000aea000aec00818d10d18100046c00013801018d000ae21dd811000af01dc851000913000af20004bc000020000ad600069e0019130ce181121111121181000aca00000000011d00018d000ad4000000000aba000ab800881d00013801011d00011a00010201081d01012d00811d00812d105121000ade00011c00010a1c2811000104000a9e000ae21dd81111111101046d00826d00845d00846d0002d800078400500700900704612101026d04a261056261000ae0000ac6000aea000aec00818d10d18100046c01018d004813004913000aee0004bc000020000ad600069e0019130ce181121121121111121181000aca00076c000acc000000000ab800011d00012d00018d110111000153000acc000000000aba000ab800010201011d00011a000138000ac81dd811000ae20048530008531dc911000000149261,
  0xaf8000102105121121121000336000acc0009ce000000000ab801012d046121000af801011d00011a01018d00018d00040a00001e000b0c00004c000b0e00069c0ce18100a1a30661210e6181000372000000000af800001e0006fe000b0a000000000aba00081d00088d00011d00055000014400018d00012d0005d600037a0005e800055200491300000000004c00053c000000000abc01081d01011d00011a01012d00011c00010a1c281101026d05626104612101046d000ac80000320006a82428111dd811000b02000b04000b00000b060000520023230624610622610004ac00097e000aec00000000053e000ae8000aec00000001081d01011d00011a01012d00011c00010a1c2811000a9600010201088d01018d0661212668812661810002d200000001011d00011a01012d00011c00010a01081d1c28110000320006a8242811000ac801026d05626104612101046d000afa000aec000afc000afe000b00000ae8000052000764002323188461062461000000000080000554000000000ab801011d00011a01012d00011c00010a01045d24245118945101026d04a261049261149261000aea000ae4000ae600d463000ae800075800000001011d00011a01012d00011c00010a01045d24245118945101081d2428111c281100010200010401046d01026d0661212662612664610002d8000ac4000000000abc000ab801011d00011a01012d00011c00010a01045d24245118245101026d05626104a26104612100010201046d00053e0004ac0004bc00005206246100075800232300076e26626100000001011d00011a01012d00811d,
  0x11c00010a1c2811000af8000102000104000b1a00400500033200011804446100012d00088206212100081000086600003000004a00001000001c0000cc0008f000083400040a0006a60006fe000000000abc000ab811111101081d01011d00011a01012d00011c00010a1c281101046d05a46101026d05626104a261046121000af8000102000138000b08000b100004bc00003000007e0000cc0006a6016853242811000b18000798000770009153001153121111000ad000067c0004ac0001fe062461000758061461221461000a280026631a1461005663266261161261000000000ab801011d00011a01012d00011c00010a01081d1c2811000af8111111000b08000b100004bc0000300006a624281100013801045d1824510000ae016c530000cc00004000001c000052000ad601026d04a26104612100010201018d000afa000b14000b16001913121111000ad01dc81100091311011100416300a16326618112118100040a00037a000b0e000000000ab801011d00011a01012d00011c00010a01045d24245118945101081d24281101026d05626104a2610461210001021dd811000afc005c5300a16300232321d8110041630008261dc811110181000913000000000ab8000aba01011d00011a01012d00011c00010a01081d1c2811000af8111111000b08000b100004bc0000300006a6242811000040000052000ad601026d05626104a26104612100010200013801046d004813004913004853000ae21dd81100191312111100076c110111108151000b12266121000b0000a1630023230001630624610622610007aa000000000ab8,
  0x585301045d242451189451000b2e0004ac0001fe209461000774000758000000000ab8000aba00010201011d00011a0000cc0001380004bc016853000ac801081d2428111dd81100585301045d24245120945118945100009a18245101647300007e00010401046d01026d000aec0007381884510044630044730002ae0050050452610454610002d800074a25626125a4610007fe00a66326226100097e000000000ab8000b2a000af800010201011d00011a01012d00012d00018d00053e00033600040a0006fc105121266121246121000b1e000b0e00056e00061c10412100416300004200a163000000000abc000af801011d00011a01081d01012d00011c00010a1c2811000b26242111000b22000b2800012d000b10000332000000000ab801011d00011a0001380004bc000010000692000000000abc000aba000ab8000af800010200010401011d00011a00013801012d000b1c000b2400400500033200012d0008820621210004bc00001000080c000692000000000ab801081d01011d00011a01012d00011c00010a1c2811000af8000138000b20000b22000b100004bc0000100006920000000000320006a8000000000abc000ab8000b1c11111101011d00011a01012d00011c00010a01026d05626104a261046121000af800010201045d00026e242451000b0008945100076a000b1e0004bc00005200004000075800079800232300a1630004ac00915306226106212100052800097e000153000000000ab800011d00018d00026d00046d00040a0007aa000b0e00061e000000000abc000aba000ab801081d01011d00011a01012d,
  0x189451000b400004ac0001fe000950000774005005001133000758005473221461000000000ab8000aba01045d01012d000af801011d00011a000b2a000b38111111000b2c000006000b3a24245118945118245100007e00004000001c00004a0004bc00010200010400013801046d01026d000b3e14a26124a26124a4610007360166630492610006fc00095400035200091200413300094c000000000ab801012d24612126612100010200a16300216300416300082626212100040a10c1810005e8000b0e000000000abc000ab801045d01012d000af801011d00011a000b2a000b38111111000b2c000006000b3a24245101081d1c28112461212661210004bc00079800007e00004000010201046d01026d000b360002720002a80852610854610894510007e400a16300216325626125a4610091530004ac00416326226100a66311091100097e000153000000000ab8000848000a90000336000000105121000ade000000000abc000ab801011d00011a000af8111111000b2c0000cc0001380004bc016853000ac8000a96000798000b2a00010201081d01046d2428111dd811005853000b30009153001153121111000b32000b340004ac22146124a461000758000000000ab8000aba000af8000b2c00004000001c0004bc000b2a00010200010401011d00011a01012d000aec00415300073800216300082600040a10c181000b0e00061e0005e800088200083600000000010201088d01018d01012d2668812661812661210002d2000000000abc000ab800010201011d00011a0000cc0001380004bc016853000ac801081d2428111dd811,
  0x12d00018d00053e00033600040a0041531041310004fa0000220006fe11019100061e00056800015300d1a3000ae80005b6000abe00022800000001011d00011a01012d000af8000b4e052121000b48252111252121000b38000000000abc000aba000ab8000af800010200010401011d00011a01028d01012d000b2a000b48000b4c000b38000b4626612124612100400500033200011804446100012d0008822621210004bc00004a00000600001000004000007600007e00500500080c0021a30007980008a014e281000000000ab8000aba000af8000b2a000b4800010201011d00011a01012d242111000b4a0004bc0007ae000006000b3a00082c105121111121000113004113001133110121121121000000000ab800010200011d00012d00082c000336000a90000000000ab801011d00011a000b2800012d0003360006b0000008000000000ab8000abc01011d00011a000b2a000b38111111000af800010201046d01045d01012d000b2c0004bc00000600001c000040000b3a242451000b440002a800076a000b3e0007580004ac000000000ab8000abc000b3c01081d01012d000af801011d00011a000b2a000b38111111000b2c000006000b3a2428110000300004bc0007980000cc00001000004a00010200010401018d000b42009153001153121111000ad000076c0004ac0001fe0009500050050050070009540090070008360008340008a824e181000000000abc000ab801011d00011a000b2a111111000b2c0004bc000af800009a00013801045d01012d000b38000006000b3a1824510164732424510007ae000102000104,
  0x2d800846d00826d00818d01018d00012d00018d00053e00040a0041530004fa00002200069c10c1911101910ce1810005e8000153000568000ae800d1a3000abe0005b6000228000000000ab800010200010400812d0002d8000a9e00811d000ade00059e000b5e00033600012d0007d200000000812d00811d0001020006de00003a000000000ab8000aba000ac600013801011d00011a000102000b50000104000a9e00086c00812d0002d800846d00845d00826d00818d00811d01046d01012d046121000b520007a2000b5a2111112111212111810d118100040a0004fa0000220006fe00050a00d1a300061e00037a104121000936000153004153088461088261000aea062461221461219461215261000a28001663000000000ab8000abc0004bc000798000b50000102000104000a9e0007a201026d05626104a26101012d04612100812d0002d800846d00845d00826d01046d000b580004ac000ae0221461001153000000000ab8000aba000b50000102000104000a9e0007a20004bc00013801011d00011a00086c00812d0002d800818d00811d004153000b5611018111012120d18100056020512100081e00048600081c000000000ab801011d00011a000b5000881d01081d01012d00011c00010a1c2811000ad6000b540004bc000798000102000104000a9e0007a200013800086c00826d00011300015300076c000afe221811001153000000000102000ac800d9131dd811000000000aba000ab801012d046121000ac600013801011d00011a000102000b50000104000a9e00086c00812d0002d800846d00826d00818d00011d,
  0x13801045d01026d0006fe000b6e00086c00026e000b000007aa00061c00004c00a1a3000000000abc000aba000ab8000b6c00018d00040a00001e00012d00033200033600053e00011d00010200415311012110412100015300061c000ae800004c00008000085e000000000b5001011d00011a01012d000b60000b6a052121000000000ab8000aba01012d01011d00011a000b50000b60046121000138000102000104000a9e00086c00812d0002d800846d00845d00826d00818d00811d01046d01018d000ac6000b620007a2000b682111112111212111810d118100040a000a600ce18100050a00d1a300061e00037a104121000936000153004153088461088261000aea062461221461219461215261000a28001663000000000aba000ab8000b620004bc00079801011d00011a01081d01012d000b50000b6000011c00010a1c2811000ad6000102000104000a9e0007a2000ac601026d05626104a26104612100812d0002d800881d00846d00845d00826d00013801046d000b66000b64221121001153001913000aea1dd81121d811000ae20048530008531dc811000000000abc0004ac000ae0221461001153000000000aba000ab801011d00011a000b5000881d01081d01012d000b6000011c00010a1c2811000b62000ad6000b540004bc000798000102000104000a9e0007a2000ac600013800086c00812d0002d800846d00845d00826d00415311012100011300015300076c000aea221811001153000000000aba000ab801011d00011a000b50000b60000b5c000ac601012d046121000138000102000104000a9e00086c00812d,
  0x1011d00011a00013800086c0007a2000b7c004153000b7a062121000802000810000484002163110181066121266261000153000526000afe000000000abc000ab8000b50000b720007a2000b6c000b280000400004bc01026d04a26101012d04612100010200010401046d0004ac0001fe000afa06246100096c000758000a28002163221461219461266261001663215261000000000aba000ab8000b50000b720007a200013801011d00011a00010200086c01012d00011c00010a01081d000b6c000b2824281100001c00004a1c2811000104004153110121104121000113000b74000b7800040a00061e000b760006fe0008320002d8000000000ab8000b6c000b72000b2800004000001c0004bc01026d04a26101012d04612100010201018d211181000826266181002163000000000ab8000b6c000b72000b2800001c00004a01012d046121000b5001018d00040a00061e0006fe00a1a30002de2661810d1181000000000ab8000ad60004bc000b5400076c21d811221811001913000000000abc000ab8000aba01081d01011d00011a01012d00011c00010a1c2811046121000b6c000b5000010200010400013801046d01026d01018d00011d00012d00018d00081d00053e00033200040a00001e000b70000b2200069c000b0c0ce18100004c00056800a1a30661210662610664610e61810002d80002de0005b608526114526118546100086c000ae600415300067c000ae8000aee000000000abc000ab8000b6c00018d00040a00001e00012d00033200046d00026d01011d00011a01012d00011c00010a042131046121000b50000102,
  0x7a2000b86000b8a0004ac0001fe00096c005005000b882661212461212621210008a000216314a261000000000ab8000aba000b86004123000b50000b840007a200013801011d00011a00010200086c000b6c00004000001c00004a000b820004bc0007ae000b4800010401012d000802000b8826612100094c2621210008f000038800073824612100216300000000010221112100081e221121001113000000000abc000ab8000b50000b840007a200013801011d00011a00010200086c000b6c00007e000040000052000b820004bc0007ae000b4800010401046d01026d00033600d13300500504526104546100096c00083e26626124a26124626125626125a4610004ac26226100a16300a66300052800097e000153000000000ab8000b6c000b82000b48000b5000010200010401011d00011a00013801045d01012d00011d00012d00d1130003360000080006900006de000b6e00d13300095400084400086c005009242451089451009005000000000abc000aba000ab8000b6c00010200010401012d000b720004bc00003000004a00001000001c0000cc000b28000b800040050003320001180444610008f00621210008820008340008240006fe00040a000000000ab8000abc01011d00011a01012d00011c00010a01045d000b6c000b72000b282424510000400000520004bc01026d05626104a261046121000102000b7e00026e00076a000b0000232300a1630007580622610621210004ac00097e0007aa000528000163000000000aba000ab8000b6c000b72000b2800004001026d04a26101012d046121000b50000102000104,
  0x1121011111814510814511c181100086c000b98000b9a0004bc0007c40007a220145120181100072e0004ac0001fe0984510884512054612094612214612194612152610003880004630016631041210000bc0049131dc811000853000c13000ae200d85300dc131de8111c28110000e601ac13000aa219a45105a46114a26101666300000000011d00081d00053e00068e000000000b9600881d1c181100811d10111100011201011d00011a01081d00d913000a960000361de8111c281101a913000000000ab801011d00011a01012d000102000b6c000b94052121000b48252111252121000ab0000ade00033600012d2121210007cc0007ae000000000abc000aba000ab8000b6c00010200010401011d00011a01012d000b82000b48000b840004bc00003000004a00001000001c0000cc000b920040050003320001180444610008f000088200083600082400083400040a0006fe000000000ab8000aba000b6c000b8400001c00004a000b820004bc01011d00011a0007ae000b48000102000104000b8c000b8e004133000336000b900007cc00094c000882000000000ab8000b8e000336000b6c000b840000100004bc000b82000b4800010201011d00011a01012d00080c00083600080a000000000ab8000b6c000b84000006000b820004bc01011d00011a0007ae000b48000b5000010200010401045d01026d00d1330050050452610050090008b4009005242451089451000000000ab8000abc000b840004bc000798000b6c00007e000076000040000006000b8201011d00011a0007ae000b48000b5000010200010401026d01012d,
  0x1026d01018d01012d000ba608145100026e24245100a19300010a000a900008b400a13324e1810ce18114e28100011c0852610892610952611864612464610994610004100007aa00061c00004c000ba00006bc0006e80005b6000000000b9601011d00011a00013801081d01012d000b4800011c00010a1c2811000b22000b9a000694000012000000000abc000aba000ab8000b9c00018d00040a00001e00012d00033600000800033200053e00011d000b9601011d00011a00013801026d01018d01012d000b9e00010a000a900008b400011c000690000ba200d11300086c00d133000b9a00415304526105112111091110412110c18100061c00004c000ba400a19324e1810ce1810006e0000000000ab8000b9c00003201012d01011d00011a00010a00011c000b9601088d01081d01018d2661812668110006e000025a0de88101a913000000000abc000ab8000aba01012d01011d00011a00010a00011c01026d000b9c00012d0003360000080008b4000a9000053e00045d00046d00018000009c00018d00040a00001e00033200026d000b9600013801046d01045d01028d01018d10111126611100a19300a13324e1810ce18114e281186461246461000ba000061c1041210007aa00415300008000001200a15300031424a45100000000004c0005b40006bc00000000053e00081d00011d000b9601011d00011a00013801081d1c28112428112421111c1811101111000ae200086c00067c00d913000a96000000000abc000aba000ab8000b9601011d00011a00013801081d01046d01045d01026d00811d00826d00845d00846d00881d,
  0xa1331462611864612464610162730008580001fe000bb4004153110121000153148261004273000bb80005f6000bb615526124a45100215326245100d4531884510004ea00466300000001046d24646118646101026d14626100013804926105526100070805946100097e000410000000000ab8000aba000b96181451000bae0004bc01012d01011d00011a000bb000010a00011c00073000013800072a000b9c000006000b28000b3a00079800009a0007320002ae188451004473000000000ab8000abc000138000bae0004bc01012d01011d00011a000bb000010a00011c00072a000b9c000006000b28000b3a10512111112101046d000b9610111126611100033600a13324646101026d0008b40000761462610162730008580001fe18646100073000007e01666300001000a153000bb2009163000528004163104121108151000163000000000ab8000aba000b9c000bae000b2801045d24a4510001380004bc01012d01011d00011a000bb000010a00011c00072a000006000b3a00079804926100053a000732000352000180000000000ab8000bae0004bc000798000b9c000b280000cc000010000030000b9601011d00011a00013801081d01045d1c28110007b424245124281124211100020c0006e6000000000b9c000b9601081d01045d01011d000ba8000baa0001120001160002c624211126611125e81124a451000bac000b9a00003200a91300000000001200a153000000000abc000ab8000b9c000ba800018d00040a00001e00012d00033600000800033200046d00026d000b9601011d00011a00013801046d01045d01028d,
  0x162730006c000527300052e001323000000000ab8000aba000bbc000138000bae0004bc01012d01011d00011a000bb000010a00011c00072a000b9c000006000b28000b3a105121111121000bba121121001163004123000b9610111126611100001001045d189461000bc2000bc00003880008f200053a00053200447300000024a45100d453002153262451000000000ab8000aba000b9c000bae000b2801011d000b9610111126611101012d000006000bb0000b3a1051210001380004bc00011a00010a00011c00072a00079800009a0000ba01046d01045d000bb618a45119a45118646100074800256300a4730007321a2461000180000000000ab8000aba049261000b9c000bae000b2801011d26611101012d00011a000bb000010a00011c0000ae00007e0000100000060000300004bc000b9600013801046d01045d01026d0001231101110009740007f800099414626118646124646124a45100053a016663000352000180000000000ab8000aba000138000bae0004bc01012d01011d00011a000bb000010a00011c00072a000b9c000006000b28000b3a105121111121000bba121121001163004123000b9610111126611100007e00007600001000005201046d01045d01026d00a15311015114a26118a45124a26124a4610001230162730006c001666314926104926118946100132300566300052e000000000abc000ab8000aba000b9c000bae000b2801011d000b9610111126611101012d000006000bb0000b3a1111211051210001380004bc00011a00010a00011c00072a00007600001001046d01045d01026d0003360008b4,
  0x72e000000000abc000ab8000bae0004bc000798000bcc00515300013801011d00011a00086c01012d000bb000010a00011c00072a0007ae000b9c000006000b28000b3a00001c00004a000b9601081d01026d01018d0003360008b400d1330452610511210492610091630011632212610001fe00416300052810412100011300015300d113000bb800a13326618126681122118120181110c18100072e000ba4000000000ab8000abc000138000bae0004bc01012d01011d00011a000bb000010a00011c00072a000b9c000006000b28000b3a00007e00007600001c00001000004a000030000b9601046d101111105121111121266111000bca00400500033200011800091c121121262111000974001163002153246461000774189461000000000ab8000abc000b9c000bae000b2801011d000b9610111126611101012d000006000bb0000b3a1111211051210001380004bc00011a00010a00011c00072a00007e00007600001c00001000004a00003001046d000bba121121001163000bc80004ac0001fe000852262111000974002153246461000774189461000000000ab8000aba000bbc000bba000b9c000bae000b2801011d000b96101111266111000bb000007600001000000601026d000bc624a26124626125626100084a00097400a273262261000388004273148261000000000ab8000aba000138000bae0004bc01012d01011d00011a000bb000010a00011c00072a000b9c000006000b28000b3a105121111121000bba121121001163004123000b9610111100007600005201046d149261049261000bbe000bc424a461000508,
  0x11a000b9c000bae000b2801045d000b96000bda08145124245100010a000bd201012d00011c01026d00026e01046d0002a8000bac00007e0000060004bc0001380003360008b400a1330852610892610952611864612464610166630994610016630096630a12610a14610001fe00097e004153000153110121000000000ab8000abc000bae0004bc000798000b9c000b2800001000000601011d00011a00013801026d01012d000bb000010a000b3a00011c00072a000bcc005153000bd800011800072c26226100084a000000000ab8000abc000bae0004bc000798000bcc00515300013801012d01011d00011a000bb000010a00011c00072a000b9c000006000b28000b3a000bce205121004123000526000bd0000bd6209261000bd40001fe000000000aba000b9c000bae000b28000076000010000b9601026d24a26124626125626100084a00a273262261000216000123000994110111000000000ab8000aba000bae0004bc000798000bcc00515301012d000b9c000006000b28000bb0000b3a000bce20512122112121112101011d00011a00010a00011c000052000bd20006c000132300013800072a000526004123000076016273000b9604926100052e000123000bbe1101110007bc00000001026d14a261000508000000000ab8000abc01012d000b9c000bae000006000b28000bb0000b3a0004bc000798000bcc00515322112120512100013801011d00011a00086c00010a00011c00072a0007ae0000cc000010000030000b9601081d01026d26611100070e2668112662610007bc0006e62018110008501de8110001fe000458,
  0xabc000ab801018d000be40d218101012d052121000b9601011d00011a00013801081d1c2811000be6000b4800811d00826d00881d1011111c181100086c000ae2000be8000b9a0004bc0007c4000ad60007a200079800069a0006b820181120185100002000004e00072e0001fe20526100042c000000000b9601011d00011a000a9600025a000000000ab801081d1c2811000be4000b9601011d00011a00013801045d252111242451242811000b9e1011110007bc1c18110004bc000ad60007a2000ae20007982529112014512018112018512521510006e4242851000000000ab8000aba000b9601081d01045d01011d000b9c000bae0000300000280000e4000b28000be20001120001160002c624211126611125e81124a45125a45100291300a91300ac13000bac00a51326245126211126281100072e098451000513000c131101111dc811004913000000000ab8000abc000b9c000bae000b2800007e0000100000060004bc000b9601011d00011a00013801046d01045d01026d01012d000bda0814510002a800026e24245100215300010a000b3a00011c000bd20007ae000be00040050003320001180444610007cc2622611a24612624610a1461089261095261016663099461001663000000000ab8000138000bae0004bc01012d01011d00011a000b9c000b2801045d000b96000bda08145124245100010a00011c00072a0007ae000006000b3a01026d00026e000bdc0007cc004123000bd6089261000526000bde0051130051330007b6061121001163000000111121121121001163000000000abc000aba000ab801011d,
  0x818d000bea01018d000be40d218101012d05212100012d00018d00045d00046d00053e00040a00018000415310c191000aa80003bc0004f20005e8000428045261000bec000000000aba000bea000be4000b9601011d00011a00013801026d01012d25211125212110111100086c000bee0007bc0007a2000bf2004123110111000123000bf400826d26626124a26124626125626100007600227300a273262261000216000000000ab8000aba00013801012d000be40521210004bc00072a000b961011110007a201011d00011a0007ae0007cc000526221121000bea01026d04926100085014926100021600d2730005f600007a14a26115626114626101a273000000000aba000ab801012d000be40521210004bc01011d00011a0007ae000b9625211110111101018d2521812521210d218101026d00033600084000d133051121000bf000826d26626124a26124626125626100004a00007600227300a2730006ba2622610002160005d000061e00040a0005b60006ee000000000abc000ab8000aba00013801012d000be40521210004bc00072a01018d0d218101011d00011a0492610011630612612211810001fe00040a00415310c191000aa80003bc0005e80006f0000000000ab8000aba00013801011d00011a000b96000be425211110111100086c01018d25218101012d252121000bea0d218105212100012d00018d00045d00046d00053e00033600040a00018000415310c191000aa80003bc0005e800d1930d1181000bec0451210004f200d13300000800069000000001018d000be40d218101012d0521210091a30006d4000068,
  0xc0424626100072000085a00a4730001fe000996262451000180000000000abc000ab801012d000be4052121000b96000c0008145100845d000b4825212101011d252111101111000c020004bc00011a0007ae00033600d13305112100084000033201018d0d218100001c00069e00013800072a00004a01045d2424512521810892610091630011630a12610001fe0041630005281041210001130001630006e010815110c181000bf20e1181000148000000000abc000ab8000aba000b9601011d000be401012d052121000c0008145100845d000b4825211110111101045d25a45101026d00026e01046d0002a824245101018d2521810d218100011a00013800012d00018d00026d00045d00046d00053e00033200040a000180000aa80003bc00d19300009c00a4730d1181146261186461246461246261085461089461099461095261000bec00041000061c0007aa000000000abc01012d000be4052121000bfc00400500033200012d000bfe000b4800811d00812d00826d000bf4000000000abc000bfc00033200012d000118004005000bea000be401026d01012d01011d252111252121000bf400826d26626124a26124626125626126226100007600227300000001012d000be4052121000b9601011d00011a000138000bf6000b4800811d00812d00818d00826d10111100086c000bf80007bc0007a2000bfa004123000bf4110111000123000000000ab801012d000be40521210004bc01011d00011a0007ae00033600d133045261051121000bf0000000000ab8000aba00013801011d00011a000b9600811d10111100086c00826d,
  0xc2a000c2c000c18000c1e000c28000c16000612000000000c2a000c18105121000000000c24000c26000c22000c0c0005bc000000000c1e000c0c000004000000000c1c000c1a000c2400076a000000000c16000112000000000c14000c20000aba004153000000000c1200053e000000000c10000ab8000336000000000c0e00846d000000000c0e00845d000000000c0e00812d000000000c0e00811d000000000c0c000ab8000abc000682000000000c0c000c0e000ab800042e000000000c0c00066e000000000c0c00054c00000001011d01012d000be4052121000c0a00011200811d252111000b48000000000abc000ab8000aba01012d000be4052121000b9601011d00011a00013801046d01045d01026d000c0008145100845d000b482521112521212424510002a800026e25a451101111000c020004bc0007ae00007600009a00072a000c060007b6000c0808926108946124626100072000085a00a4730001fe2624612624510001800000000007cc000526001163005133061121000000000abc000ab8000aba000138000c0201012d000be40521210004bc00072a000b96000c0008145100845d00009a00007601011d00011a0007ae000b4825211110111101045d25a45101026d00026e01046d0002a824245125212100033600084000d133051121]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ms_ok : ∀ I : Fin 256, ms.testBit I.val = true →
    ((∀ a ∈ toSet I.val, ∀ b ∈ toSet I.val, ¬ adj a b) ∧
      (∀ u : Fin 8, u ∉ toSet I.val → ∃ a ∈ toSet I.val, adj u a)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prog_ok : check ms 200 prog = true := by decide +kernel

end PEqualNP.Outside.L_meta_137767

open PEqualNP.Outside.L_meta_137767 in
theorem PEqualNP.Outside.L_meta_137767 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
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
