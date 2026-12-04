import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137385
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

def adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance adjDec : DecidableRel adj := fun a b => by unfold adj; infer_instance

/-- The maximal independent sets, as a 256-bit mask over vertex-set masks. -/
def ms : Nat := 92556803802495262081074933105681079205888

/-- The resolution refutation: 200 tokens of 24 bits per number. -/
def prog : List Nat := [
  0x2823b03d15f00000000013b01015b02013b02823b03515f00000000013b01015b02013b02823b02d15f00000000013b01015b02013b02823b02515f00000000013b01015b02013b02823b01d15f00000000013b01015b02013b02823b01515f00000000013b01015b0181ab02013b02315f00000000013b00813b01015b02013b03115f00000000013b00813b02013b03884b02713f00000000013b00813b02013b03043b03e13f00000000013b00813b02013b03043b03613f00000000013b00813b02013b03043b02e13f00000000013b00813b02013b03043b02613f00000000013b00813b02013b03043b01613f00000000013b00813b02013b02823b03513f00000000013b00813b02013b02823b02d13f00000000013b00813b02013b02823b02513f00000000013b00813b02013b02823b01d13f00000000013b00813b0181ab02013b03b13f00000000013b00813b0181ab02013b03313f00000000013b00813b0181ab02013b02b13f00000000013b00813b0181ab02013b02313f00000000013b00813b0181ab02013b01b13f00000000013b00813b0181ab02013b01313f00000000013b00813b0181ab02013b00b13f00000000013b00813b0181ab02013b00313f00000000013b00813b01015b02013b03a13f00000000013b00813b01015b02013b03213f00000000013b00813b01015b02013b02a13f00000000013b00813b01015b02013b02213f00000000013b00813b01015b02013b01a13f00000000013b00813b01015b02013b01213f00000000013b00813b01015b02013b00a13f00000000013b00813b01015b02013b00213f,
  0x1015b02013b02823b03c25f00000000013b01015b02013b02823b03425f00000000013b01015b0181ab02823b02325f00000000013b00813b01015b02823b03125f00000000013b00813b02823b03043b03623f00000000013b00813b02823b03043b02e23f00000000013b00813b02823b03043b02623f00000000013b00813b02823b03043b01623f00000000013b00813b02013b02823b03c23f00000000013b00813b02013b02823b03423f00000000013b00813b0181ab02823b03323f00000000013b00813b0181ab02823b02b23f00000000013b00813b0181ab02823b02323f00000000013b00813b01015b02823b03223f00000000013b00813b01015b02823b02a23f00000000013b00813b01015b02823b02223f00000000013b00813b01015b02823b01a23f00000000013b00813b01015b02823b01223f00000000813b0181ab02013b03884b0271af00000000813b0181ab02013b03043b03e1af00000000813b0181ab02013b03043b0361af00000000813b0181ab02013b03043b02e1af00000000813b0181ab02013b03043b0261af00000000813b0181ab02013b03043b0161af00000000813b0181ab02013b02823b0351af00000000813b0181ab02013b02823b0251af00000000813b01015b0181ab02013b02a1af00000000813b01015b0181ab02013b0221af00000000013b00813b0181ab02013b0381af00000000013b00813b0181ab02013b0301af00000000013b01015b02013b03884b02715f00000000013b01015b02013b03043b03615f00000000013b01015b02013b03043b02615f00000000013b01015b02013b,
  0x1015b02823b03884b01584f00000001015b02013b03884b03484f00000001015b02013b03884b02c84f00000001015b02013b03884b02484f00000001015b02013b03884b01484f00000001015b0181ab03884b02384f00000001015b0181ab03884b01384f00000000813b01015b03884b03184f00000000813b01015b03884b02184f00000000813b01015b03884b01184f00000000013b01015b03884b03884f00000000013b01015b03884b03084f00000000013b01015b03884b02884f00000000013b01015b03884b02084f00000000013b01015b03884b01884f00000000013b01015b03884b01084f00000000013b01015b03884b00884f00000000813b0181ab02823b03043b0354af00000000813b0181ab02823b03043b0254af00000000813b0181ab02013b03043b03c4af00000000813b01015b0181ab03043b0224af00000000013b00813b0181ab03043b0304af00000000013b00813b03043b03884b03743f00000000013b00813b02823b03043b03d43f00000000013b00813b02823b03043b03543f00000000013b00813b02013b03043b03c43f00000000013b00813b02013b03043b03443f00000000013b00813b0181ab03043b02b43f00000000013b00813b0181ab03043b02343f00000000013b00813b0181ab03043b01343f00000000013b00813b01015b03043b03243f00000000013b00813b01015b03043b02a43f00000000013b00813b01015b03043b02243f00000000013b00813b01015b03043b01243f00000000013b01015b02823b03884b02725f00000000013b01015b02823b03043b02625f00000000013b,
  0x84d00000200843d0081ad00813d0000b00000160000d400010800010a00010c005c430058531814310000ea00000000084d00000200884d0000c61e18411c98411dd8410019430000001111310d11a10511a10111310051b300000000084d00000200888d00884d0084ad00843d00825d00823d0081ad00815d00813d0000bc0000b000003a00002a0000d80000ce0000c60000c222184120984121d841001a430019430018630018c31552512152510152310552311111312111310d11a12111511854a12054311cd88120d88100d53300d3530000f400d8c300d8a300d8530001060048531cc8811dc8810008c30008a310815104413118443100453300000008015108815109015109425100035300000001a00519a43100000000e0050ce1a100000000a00508a1510000002261510261310661311261310a61510061730000000898410090050000000050050451310000000891510090050000000040050444310000000000e600043100000005000b00200700000005000b00200500000004800b00100900000004800b00100700000004800b00100500000004000b00000700000004000b0000050000000181ab03043b03884b03688f0000000181ab02013b03884b03488f0000000181ab02013b03884b02488f00000001015b0181ab03884b03288f00000000813b0181ab03884b03188f00000000813b0181ab03884b02188f00000000813b0181ab03884b01188f00000000013b0181ab03884b02088f00000001015b03043b03884b01684f00000001015b02823b03884b03584f00000001015b02823b03884b02584f000000,
  0xf000213100000000013400084d00009e0000a40001100104ad01023d0101ad0164b30166330c61a10da4a114223100012a00000000011001043d01013d04213104613105a43100012a00000000084d00009a0000a400011001013d00012800012c0000f00000f200012e0001300164b304613100600500000000011000084d00009a00012800012c0104ad0101ad0c61a10da4a100012a00000000084d0000d200011001084d01025d22284120a84121e841216251012a4300000001025d01013d00213104213110213120225101653300000000084d0000a200011001084d00012622284121e841012c3300000000084d0000a40000b800011001084d0104ad01043d01025d18243118643119a43118e4a10000f00124b32222510a22511e284101685300000000011001015d0000f00000f200600500600700010000084d00009a0000a40000b801084d0101ad0168530164b31e28410d21a10125330000000104ad01043d0da4a121a4310164b30000000001200000f00461311061312061310165330000000021310421311021312021310165330000000404310000f60000e80000000104ad01013d0001140001180000f00000f200011a0001160060050da4a121a4a10164b30000000001180000f004613110613101e53300000000213104213110213101e5330000000000f00000f201a53300600511213101e5330000000104ad01043d18243118643119a43118e4a11a24a10124b30000000104ad0101ad0c61a10ce1a10d21a10da4a101a5a300000000084d0000ce00000200825d00884d00010e08984109d8410a1841095251001a43,
  0x1001ce8810168530000000001380421310461310060050000f200000000011000084d00004c00014a0000b801013d00013801084d0101ad01015d00014c10213110613110e1a10000f20060070121b30001001e284101685300000000011000084d00004c00014a00007400009a01013d00013801084d01043d01025d0101ad0165330161b301633318243118643119a43100010214a2510000f20125330060070a284100a00700000001013d0001380101ad0521311121310d21a10161b300000000084d0000de0000cc00011001088d01084d01015d22284120a84121e84100012e00013a0129430128c321215120e88100010600484300013e1dc88100084300000000084d00007400009a00009e00004c0000d20000cc0000b800011001013d00013801084d01043d01023d0101ad01015d00013200013c22284120a84121e84100013a012943012a430128530521311121312121312121510d21a12121a115623121623118243120243100011801e33301e1b301e6330000f400011e00014200010600014400435300463300014010413110c1a11984310004a30000001542511402511442310003330000001101310d01a10041b30000000043530046331001311041311101311984a100053300000014825100825100435310815100000000084d0000a40000b800011001013d00013801084d0104ad01043d00013618243118643119a43118e4a10124b30a28411e284101685300000000084d0000d20000840000cc00011001013d00013801084d01023d01015d22284120a84121e841012943012a4311213109215115623101e353000000,
  0x21e84122284120a84120e8810028c322688120d8811cd8810cd8810101ad0000c80129432121a10d21a101043d2024310000f400011e2022311824312021310000da00007a00002c00002400001a0001500104ad10d1b101e1b304d1b10001420050070058a30128a32064a100016200553318543124243100e53300e63300e33300014000014400000000084d00003e00011001023d14223101015d08215101013d00013810213101e35301043d18243100007a00002c00002400015018553101e5330054b3005c3300016014523124223100e63300e3330001400001440000000056330053330001460000000a18410000fc09d84108984100011001084d01015d00084d00813d00815d0081ad00823d00825d0084ad00888d0811510911510952510000ea0000ec001853001943001353001a430000fa0000b80050070c54a11854a11452311051a100015c22284120a84121e84100012e00013a0001480128530018c32021511cd88100010600013e0048430008431dc88120d8810051b30054b3005633005533005333005c3300014600000000084d0000840000b800011001013d00013801084d00015800015a0168531e28411ca8411de84101285300000000084d0000b800011001084d01015d0a284108a15109e84101285300000001013d00013801023d01015d10213108215114223101635300000000084d00004c0000b800011001013d00015001043d00009a00014e0053332055312051b100015400015218243100011800000001043d01013d18643100011a00000001013d0001380000f200014a00015001088d01015d00600701a1b3,
  0x18c30cd8811cd88120d8810058a30058930050090000ee00000000084d00015e0000d60000c40000b400006800003e00002400000a0a184109d84108984100011001013d00013801088d01084d01043d01025d01023d01015d22284120a84121e84100016c0128530028530018530812510811512662512262510a625116625112615122615100e35300010600484300013e0008431dc88120e8812268810128c30128930018c30cd8811cd88120d8810058930011310012310014312261312262312264310000f400011e00016800000000084d00015e00006800003e00002400000a0a18410000fc09d84108984100011001043d01025d01023d01015d01013d1021312021310821512021511422312022512024312022310000f400011e00016824215124225109115109525100016a08115100000000011001013d00084d00000a00002400003e00006810213120213101015d08215120215101023d14223101025d20225120223101043d2024310000f400011e0001680101ad0000c801084d21e84120a8412228410019430129432521a1001a432421310000c400013801088d0000ea0000ec00185300016600500910513100135301e3530001480001060018c30cd1a100484300013e0008431dc88120e8810028c32668810001640051b320d88100000000015000013800e17300e35300e27300e33300010600427300417300014411013100000000500500500700000000011001025d20225101015d20215100084d00003e01023d14223108215101013d00013810213101e35300010600484300013e0008431dc88101088d0000c401084d,
  0x93530ce1a124e88124e4a124e1a10001660050090a11510a12510001060165a31854a10c54a11051a100484300013e0055a30008432218811dc88100000000011001013d00013801025d01023d01015d00084d0898410a184100015e00003e00016e00017e10213108215114223100015800635324215124225108115109115109525100135300000000016e00084d00015e0000b400003e00001a00000a0a184109d84108984100011001013d0001380000f200017a00017800017600017c00185300015a00017200000001025d01015d08125108115124a25126625125625126225125215100235300000001013d0001500101ad01015d10613111213110a15110e1a101200500600700010000a00700010200e00700000001013d0001500001380101ad01015d0061b30061730c61a100010000600700000000084d00015e00003e0a184109d84108984100011001084d01025d01015d0001740a284108a15109215109625100015a00235300185326625108125100000000016e00084d00015e0000b400003e0a184109d84108984100011001025d01015d00017200185308125108115100017024a25126625125625125215126215100235300000000011001013d00013801084d0168531e28411ca8411de84101285300000000016e00084d00015e0000da0000d60000c40000be00003e0a18410000fc09d84108984100011001013d00015000013801088d01084d01025d01015d08125108115124a25126625125625125215100235300a3531e284100010601686300484300013e0018630008431dc8812628810e28810168930168c30168a3,
  0xc41a10001730000000000ea0000ec0000fa00019200019400d1b310513110d1a10091b30000000c51a10cd1a10091b300000000011001013d00015000013800084d00004c01e1b30000001001311041311101311081510001730000000000ea0000ec0000fa00018800011001013d00015000013801e17300d17300917310513100000000011001023d15623114623101084d20a84122284100084d00884d22684100006800227300000001013d00013801023d01015d10213108215114223101e35300000000011001013d00013801084d01043d01025d01023d01015d00084d00018000884d00000a00002400003e0000680000b40000be0000c800018422284122684120a84121e8410028630029430028531061312061311462312062312064310921512121512022510000f400011e00016824215124225108115108915109115109525100018600935301e35300000000018400011001025d00084d00018000884d0000b401084d22684122284120a84121e84100285320225101015d0000c800294321215101088d0000c40028c320e88100010600484300013e1dc88100084300000000084d00018000884d0000b400001a00000a00011001013d00013801084d0001820000f200017a00017824a84125e84126684126284100285300000000084d00018000884d0000c400005a00003e00011001013d00015000013801088d01084d0104ad01043d01025d01023d0101ad01015d10213108215114223118243100015800635324215124225124a84125e8412668412628410000f80811510891510911510952510028c30000ea0000ec001353,
  0x1c22218411e18410058530000000001880018530001be21d84100000000011001013d2121310001bc0000000000ea0018530058531dd84100000000084d00008400011001084d01043d01023d22284120a84120243121623101235300000000084d0000c800006800001a00000a00008400011001084d01043d01023d0001b40001b60001b822284120a84120243121623101235300000001013d0001380001580000f200017a00017800000000011001084d24a84126684125e84126284100294300000001013d00015000013801084d01025d01023d01015d11213121213109215100015801635300617314623115623114a25116223126684100227300000000010600019c1001511402510043530000002218412051310011730000000001100101ad0d21a101015d09215100019c0001ac00019e0001a00001a200019800000000019c0041331101511001511041a100013300000000000e2521710000002218412051a100117300000001013d00013800018a0000f200017a01025d01023d0001a401e35315623114a25101a35300000000018a01025d01015d08a15109625101a35300000000011001013d00015000013800084d00e1b300001a00813d0081ad0001960000000000ea0000ec00018800011001013d00015000013800084d00e17300000a00000e00813d0091730000fa10513100d1730000000001100101ad0d21a100019c01013d00084d2521a125213100019600019a00019800018e00000e2521710000000000e600015100000004c1a10501310401310441310001b30000000001900041730001420041b3088351080151,
  0xea00018800015000013800084d0001cc0001da11135100d17305113100813d25213100000a00e1730000000001ca00011001015d0001dc21215109215101013d2121311121310000ea00084d00008400018800015000013801025d20225100018a0001060001d80001cc0001da21135111135100517305113100813d24213100000a00e1730000000001ca0000ea00084d00008400018800011001013d00015000013801025d01015d0001a60001d61021312021310821512021512022510001060001d80001d22113511113510001da00517305113100813d24213100000a00e17300000000015000013800001001e17300000000019000417300000000011001084d21e84120a84122284100084d0001d42268410001c40000b801285300000000084d0029430028530000c80000b800884d0001c400000000011001015d01013d00084d0001d01021310821510001a024213100018e00000e24217100000000011001084d0001ca21e84120a84122284100084d00008401013d00013801025d0000f201235300017a0962510001a00001ce00000a00000e26617100884d0028530001c40000b800000000011001013d0001380000f200017a0001a001084d20a84122284100018e24613126613100217300000000011001015d01013d00084d1121310921510001a00001aa25213100018e00000000084d00008400011001084d00015c0001580001c400884d00000a00001a0000b40001b824a84126684125e84126284100285300000000011e0040050442310001c60441310000000001c000015c0001c400884d0001ba0000000000ea000188,
  0x11001084d21e84120a8412228410001f40001f21093510000ec00084d00008400018801025d01023d01015d01013d00884d22684100000a0000240000680000b40000d0002a4300285315623109625121625121623110213120215100018a0001680001062421310001d80000fa0001da00d17300000000011001084d21e84120a84122284101013d00084d2121312021310001f80001ec00884d2268410000c80029430000000000b80128530000000001ea0000ea00084d00008400011001084d00015c0001580001ec00884d00000a00001a0000b40001b824a84125e8412628412668410028530000000000e60000f40001310002310001ee00000000011e0001f00001ee0401310441310000e80040050000000402310442310000e80040050000000001ea0000ea0001c000015c0001ec00884d0001ba0000000001881c984120984100585300000000011001043d01013d0001ca0001e80001e600011e0001c82024310000e80001d60401312121310000000000e60000f40001310002310001c600000000011001084d0001ca21e84120a8412228410000ea0000ec0101ad01015d01013d0001dc1121312121312121510d21a12121a10001de0001e00001900001d80801510881510901510001730c41a10041b30001920001e20000fa0001e40081ad0001961111a10d11a100d1b300000000011001013d00015000013801084d00084d00001a0000b400e1b30028530128532668410001c40000000001100101ad0d21a101013d11213100015000013800084d00813d25213100001a00e1b300000000011001015d09215101013d112131,
  0x2014312012312011512011310001900000f400011e00417308015108815109015100017314423118443100463300453300d63300d53300003200009e01263301653319a43100000000084d00008400011000015801023d01013d0001380000f200017a0002060163531562310123531462310002040001fe00135110135100018800015001084d01043d0101ad01015d00000a00001a0000b40000be0001b80028532661312664312661512661a126684104113101617300517300d17301286320143120115120113120135122184121d84100014a0000f400011e0018632051a10c51a100019800d1b300000001025d01015d0921510962510123530000000001fe00135100084d00008400011001084d00020200015c0001580001ec00884d00000a00001a0000b40001b824a84125e8412628412668410028530000000001fe00135100011001084d00084d22284120a84121e8410001fa0002000001f80001ec00884d2268410000b40028530000000001fe00135110135100084d00008400018800011001013d00015000013801043d01025d01015d10213108215120215120225120243100018a00019c00011e0001060001d80001da00d17304113100813d24213100000a00e17300000000018800011001013d00015000013801084d01015d00084d0000ea0000ec0001ea1093511493510001f40001f20001f622284120a84121e8410001fa0001fc1c98412098410001ec005a430059430001f800012e00013a1021310821512021510001060001d80001da00d1730000fa00813d24213100000a00e1730000000000ea0001ea0001f60001fa,
  0x1084d2628410101ad0a284101013d00013800084d0000840001580000f200015001023d00017a01635314623100600700a00700010216223100020c1e28410001fe00135110135100018801015d00001a0000c80161b301694300021225213125215104113100517320115100019c0001f020113100d17300021000000000011001084d00020e0a284101013d00013800084d0000840001580000f200017a1e28410000c80169430101ad00015001023d01635314623100600700a0070001020000380161d326284115623101600500015c0002040001fe0013511013510001880001a601200720135100e0070058530051d324e1a11e18411dd8410d11a10019430000000002040001fe00135110135100084d0000840001880001100101ad01015d00517320135122184121d8410001a60019432521a12521512111510d11a12111a100d1b300019800000000011001013d00013800084d0000840001580000f200017a0002040001fe00135110135100018800015001084d01043d01023d0101ad01015d00020601635314623115623101235300020c00020a00000a00001a0000680000c800020800617300014a0022731de84125e8412661312664312661512661a101694304113100517300d17320143120115120113120135122184121d8410000f400011e0019430d11a12111a100d1b300019800000000011001013d00015000013800084d0000360161730000000001fe00843d18143100813d04113100823d00815d00011001013d00013800084d0000840001580000f200017a00135114135110135100018800015001043d00517300d173,
  0x1f001013d0001380000f200015001025d0101ad01015d00600701286300a0070018630001020451a100e1d300e1b32261a10001420002282162510123532121510001900001d80041b30801510881510cc1a10001d30000000002200001f00001440043330042731041311001310882510001730000000001fe20135100011001084d00021a20a84122284100135114135110135100084d00008400018801013d00517300527300022420613121213101217300000000022000022200000000021e0401310441310000e80040050000000000e600013100000001013d00015000013801025d01023d0101ad01015d00021c2121510123530121732162512162310c61a12061a100e1b300014200014400433300427310413110013108825100017300000001025d01023d0001900001d800433308015108815109015100010600017321625114423101227320623100000000084d00008400011001013d00013801025d01015d0001580000f200017a00021808a15114a25101635300000000011001013d00013800084d0000840001580000f200017a00015001084d00020e0a284100021600000a00021400617300000000011001023d01013d00013800084d0000840001580000f200017a01084d0a284101635316223115623114623100020c0001fe00135114135110135100018800015001043d00813d00815d00843d04113118143100517300d17320113120115120143100019c00019000011e00417308015108815109015100017314423118443100453300463300d53300003200d63301653300009e01a63319a43100000000020e000110,
  0x1e35320135100135114135110135101084d00021a22284120a84100022e00023400533300007400015001e33300018800527300008001e27300517300023601e17300023200000020613121213101217300000001023d01013d0411310412312521312562310123530000000002300002200001fe20135100011001084d00021a20a84122284100135114135110135100084d00008400018801025d01023d0101ad01015d00517300527300021c2121510123530121732162512162312061a10002281101a10041530043330802510882510942511442310002730000000002200401310441310000e800400500000000084d00011001084d00021a22284120a84121e8410001f80001880001fe00135100008401013d00013801e35320135100585300020414135110135100015001023d01015d00022c00813d0081ad00884d0411311e18411dd84100517300527300533300003601e17300008001e27300007401e33300022600001e0051b300010a0c51a10019430018630000cc0129430000c001286321213121215120623100022000021c0001f000000000084d00011001084d00021a22284120a84121e8410001f80001880001fe00135100008401013d00013801e35320135100585300020400015001025d01023d0101ad01015d00000a00001a0000240000380000680000b40000be00e17300e33300e2730028532268411e18411dd8410002260411310412312261312262310002200001f000022a0c61a12061a100e1d300e1b30001420002282162510123532121510001900001d80041b30801510881510cc1a10001d3000000000220,
  0xd1730001da00000000011001013d0001500001380101ad01015d00019200e1b32661a12661312661511011510011310c51a100d1b300000000023000022000024a00018800011001013d00813d00815d00825d00884d2098410001c414125110115100113120115120125100d3530001060001d800d1730001da00000000011001013d00013801084d00084d00008400021a22284120a8410002480000f200020600024600017a00000000021a00011001013d20213100020000000000011001084d00021a21e84120a8412228410002040001fe00135114135110135100084d00008400018801023d0101ad01015d01013d00023a14623115623100018c0123532121312121510d21a12121a100022000023000023c0002400001900001d80801510881510901510001730c41a10041b300019200d1b300024200527322184121d8410002440081ad0c51a10018630000c001286300000000011001084d00021a21e84120a84122284100020400084d00001a0000be00023e0128630018630000000000800122730000000001fe00135110135100018800011001013d00d1730001da0000000001100101ad0d21a10001fe00135110135101013d00015000013800019200e1b300d1b32521a10c51a100000000011001023d15623101084d00021a21e84120a8412228410001fe00084d04113104123100813d1662310000d0002a4300000000011001084d00021a20a8412228410001fe00135110135100084d00008400018801013d00013801e35320135100022e00023400517300023800003600000000084d0001fe00008400011001013d000138,
  0x26613122615122623122625122617100002400006800016800000000023000022000011001084d20a84122284101013d0001380000f200017a00018800015001025d01015d00084d00025e10113110115100813d26613122615100002400006800e33300e3530001d800021c00010600527322625114125100000000023000022000011001084d20a84122284101013d0001380000f200017a00024a00018800015001025d01023d0101ad01015d00084d00535300517314123114125100003600823d26623122623122625100001a00002400006800e33300e2730001680002282121510121730c61a12061a100e1b300014200000000023000022000084d00011001084d22284120a84121e8410001f801013d0001380000f200017a00024a00018800015001025d0101ad01015d00024c00000a00001a00008a000258002a530c61a12061a12268412098410001c400025600025a0002520001d800e1b326625126613114125100125120125110113100d35300010600000000011001013d00015000013801025d00e17326625126613100125110113100025000000000084d00011001013d0001380000f200017a01084d22284120a84121e8410001f800024c0000be00006800001a00000a00015001025d0101ad01015d00600700a00700010200227301286322684120984122184121d8410001c400186300024e00025400025600025200e1732662512661311011310012510002500000002011512261510000002051a12261a10000000002300002200001d80881510801510001900041b30001420c41a100017300000000018800011001013d,
  0x2621312621512622310002200002300001900001d800433308015108815109015115423100035300000001013d00013810213100017a0000f200000000011001084d01015d0a284109e84100026c00000001013d00015000013801043d01025d01023d01015d0a61511662312661311a64310000fe00653300019c22613122623122625100023000016800000000011001013d00015000013801084d01015d1ca84120a84124a15100693300000000011001015d01013d0001500001380000f200600700010001084d01043d01023d00227300286300247315623125623121e84119a43100665300000000084d00813d0000b400002c00001a00000a00011001013d00015000013801084d01043d0101ad01015d0c61a118643124613100653300e1b322284120a84121e8412061312061a100026c00e1730002522021510000fe0028530000000821510a615100285300000000019200d1b300000000011001013d0001500000f00000f200017a01015d00084d00025010113110115100813d00000a00e17324a15124613125213100a17300000000025c00011001084d21e84120a84122284101013d0001380000f200017a00024a0001880101ad01015d00084d000264002a430023530000d02121510d21a12121a100813d0081ad00823d00025200019200010a00019600113110113114123100535300000000084d00011001084d22284120a84121e8410001f82268410002620000ea0001c40001ec00000000023000022000011001013d0001380000f200017a01025d01023d01015d00084d00026000113100115100123100125100117100813d,
  0x1084d0101ad01015d00018800026e00027e0000f200027c00600700a00700010200028226613125213100a1730021730001b61e28412228412621312621510168530161e30002840002860012310001ec00d1330002881051a11111a110d1a10011e32218411e184100585300000024e1a12621a100a1b30002520000000000ea0001c40001ec0000000412310452310000ea0000ec0050050000000001100101ad00084d00815d0000b400027800003400027200027600026e01013d00015000013800000a00002400003e00006800027e0000f200600700a00700010200027c00005400001a01084d01025d01023d01015d00e17300617300e1b322284121e8410028530000fe22613100019c00025200023020e1a12121a12261a10001d800e00701200700028000e3530001062162510002660123a30611a10511a10451a104d1a10552310013a300000015623101600500000000027801013d00015000013801025d01023d01015d14223124213100633320215120213120225120223100019c00023000016800000000011000027800026e00084d00815d0000b40000340002720002760000be00008e00008800006800003e00002400000a01013d00015000013801084d01023d01015d00027a00e1730061732228410002701662310000fe22613122623100e33300e35300019c0002300001900001d800433308015108815109015115423100035300000000011000027800026e00084d00815d0000340002720000be00008e00008800006800003e00002400000a01023d01015d01013d26613125213125623100027000a35300a17300a333,
  0x7e00029800d35300d5331452311552311994310096330000000000ea0000ec0000fa00029600018810513111113110915110d1a10050070110050095330090070d94a100d00700000000011000027801013d00015000013801084d01025d01023d01015d00018800084d00815d00000a00002400003400003e0000680000b400027200027600028a00029000617322284121e84100029200019c00028c0000ea00d1531111310091530001fa00023000029414223120225120223100016800000000018800028a00011001015d00084d00815d0000b400027800003400027200027601013d00015000013800000a00029000617301084d22284121e84100029200028c00028e00285300028622684100000020215122615100285300000000028a00084d00815d0000b40001100002780000340002720002760000c80000c400006800003e00002400000a01013d00015000013801084d01025d01023d0101ad01015d0001882421512661512521510001b600028e00028604113100113110113100028c0002680001ec00515326215120113122184121d8410021730028530023530002200002300c61a11462312462312461a11de84121e8412562510168c30162730163331412312012312012510018c300d33300d2730cd1a120d1a100022800026a00014200000000084d00815d0000b400011000027800003400027200027601084d00017222284121e84101285300000000113110113100d15300000000084d00815d0000b40001100002780000340002720002760000c800006800005000003e00002400001a00000a01013d000150000138,
  0x1013d00015000013800084d00009e01e6330000000000ea0000ec00011001013d00029e2421310000fa01043d24243101023d24223120213100023001015d20215100019c20223120243101025d20225118243114223108215100027800015000013800024a00018800084d00002c00007a0002a00002500001900001d808015108815109015100010600017300d35318443114423114523115523100453300463300011801e63300d53300963319943100000000084d00007a00002c00000a0000ea0000ec00011001013d00029e2421310000fa01043d24243101023d24223120213100023001015d20215100019c20223120243101025d20225118243114223108215100029600027800015000013800024a10513111113110915100018e0001900001d808015108815109015100010600017300935318443114423115523100453300463300011801e63300953300d63319943100000000011001013d20213100023001015d20215100019c01023d20223101025d20225114223108215100027800084d00029c00813d00000a00002400003e00006800016800000000011001015d0821510000ea0000ec00029600027801013d0000fa00029a0001da0002501051311111311091510091730000000000ea0000ec0000fa00011001013d20213100023001015d20215100019c01023d20223101043d20243101025d20225118243114223108215100027800015000013800024a00018800084d0001900001d808015108815109015100010600017300e35318443114423100003e0045330046330081ad00823d00843d0084ad00e53300e633000030,
  0x617300000000011001015d08215100027801013d00015000013801023d00084d00823d24223100000a00617300000000011001015d0821510002780002aa00020c0000ea01013d00013801088d01084d00018800084d0051730002b000884d00028620984122184121d8410000b80168530018c31de8411ce8810000de0128c300000000011001015d0821510002780002aa00020c0000ea00018800517300025001043d18243100029601013d00015000013801088d01025d01023d0101ad00024a00084d00000a00002400002c00003800003e0000460000680000c40000c800617301653301655300027e24223124225124243120513114523120543118543100d35300d53300d5530002ac0002ae2111512211510011d30161d30ce1a10d21a10de8810128c30001b60018c321d8410000000002300002200001900001d80045330801510881510901511984310005530000000002300002202091512092510001d80001060000000000ea0000ec00029600011001013d00018800029e2421310000fa0002a20081ad0002a610513111113110915110d1a10050070110050090070002a800000000d00700d0050000000000ea0000ec00011001013d00029e2421310000fa01043d24243101023d24223120213100023001015d20215100019c20223120243101025d20225118243108215100027800015000013800024a00018800084d0002500001900001d808015108815109015100010600017300d3531844311442311452311552310045330046330002a400963319943100d53300009a01e53300000000011001043d18243101023d142231,
  0x2422510000c80000c400001a0002b60002b400028400020c0000ea00029601088d01084d00024a0001880002500051730002bc2098412091512092511492510001b626684125e84100d35300014a0028c30001060002ac24e88100484300013e2111312211310008430011b31dc88120d88100000000011001015d0821510002780002aa00020c0000ea0002b400028400018800517300025001043d01013d00015000013800084d00000a00617324243101025d2422510000c800001a0002b60002960101ad0002ba2218412214312211312212512211510001b60000f400011e0001d82521a100014a0001062211a10001980001ae00d1b30d11a100000000011001015d0821510002780002aa00020c0000ea0002b40002840001880051730002500002b801025d01013d00015000013800084d00000a00617324225101023d1422310000680162730002b600029600024a0011730012732111312111511552312152510002200002300001d800d35300010600000000011001043d00027801015d08215101013d0001500001380002aa00084d00000a00617324243101025d24225101023d14223100006801627318243100004601655300002c0165330000240163330002b60002b40002840000ea00029600024a00018814523110513118543100d35300535300d27300025000d33300d53300d5532052312051312054310002ae0002200002300002ac21115122115100135321525100022811013100415300433308025108825109425114423100027300000000011001015d08215100027801013d00015000013800084d00813d24213100000a,
  0x1084d00084d1e28410002cc00028600884d26284100000a00617300000000011001013d00013800084d0000b80168530000000002aa0002b60002b400028400011001015d08215100027800020c0000ea0000ec00029601013d00013801084d0101ad00018800084d0002c00081ad00843d0084ad00884d0002860000b80168531de8410002c200025000517322184120984121d8410002c62111312111510d11a12111a10002200002300001900002520001d800d1b300026a0801510881510901510c61a10001730002c80018631452311854312054a10001561844a100d5330045330000000000c00128630000000002c000884d00011001015d0821510002780002aa00020c0000ea0002b40002840001880000ec0002b60081ad0002c200517321d84120984122184100025001084d00084d0002860000b801013d0001380168531de84100888d00825d0101ad00024a0011730001b00013530001a80019430002b20002200002302152510000cc01294320d8810d21a10001960002520001420002c40048430041531cc8811041311001310001b300000008025108825100015300000000029600018810513111113110915110d1a10050070110050090070002a80000000002aa0002b60002b400028400011001015d0821510000ea0000ec00029600027801013d0001500001380101ad00018800084d00000a0000500061730002b80050070002be1111311091510110050090070002a810d1a12461a124e1a12521a12661a10021e30000000002b800011001025d00027801015d08215101013d0001500001380002aa00084d00000a006173,
  0x15000084d0000be0168630002de0018630002780000c801694300194300000a00617300001a0101ad0002520002e42521a10002880000000002960002d80011511011510511a10c51a100d1b30000002621a12111a100000000011001084d0a28411e28412228410002cc01013d0001380000f20002da0002dc0002960002d80011510001ec00015000084d0000be0168630002de00186300027800000a00617300006800002400001a00020c1011510104ad01025d01023d0101ad00024a0001880053530051731412311412510411310454a10451a126223124623125623126225125213126213124e4a12621a100a27300a33300a17300022000023000a1b30002280001420000000002960002d80011510001882218411e18410058530000000002960002d80011510001881dd84121d84100585300000000011001084d22284100027800084d00884d26284100000a00001a00017800000000011000027801013d00013801084d00084d0002d00000f20002d60a28411e28412228410002cc00028600884d26284100000a00001a0001780000000002d000011001084d00084d0002d40002860000b800015a00017220a84121e84101285300000000011001013d0001380000f200027801084d00084d00884d00000a00001a0000b40002d200017820a84121e84122684100285300000024a84126684125e84100285300000000011000027801013d00015000013801084d01015d00084d0821510002aa0002ce0002ca1ca8410002cc00028600884d24a84100000a0061730000000002aa00011001015d08215100027801013d000150000138,
  0x2228410002cc01013d0001380000f20002da0002de0002dc0002960002d80011510001ec10115100027800015001088d01025d00024a00018800084d00000a0000be0000c40000d00061730168630018630002f20002f014a25124a251016a43141251001a4300d35300535321525120115100010600484300013e0008431dc8810e288126288120d8810168c30018c300000000011001084d2228410002780a284100020c0002960002d800115110115101025d01023d01013d00024a00018826613126623126625104513114123100025000517300d3532011510002ea20125100019c0002300001060001d800000000011001084d2228410a28410002781e284100084d0000c80169430002cc01013d0001380000f20002da0002de0002960002d80011510001ec0002dc00194300015000000a0061731011510101ad0002e02011510002e20002ea0002ee0002500002e804113124613100000000084d00001a00011001084d22284100027801013d0001500001380101ad0002520002ec0161b300014a0c61a10ce1a100a1b300000000025200011001084d0a28411e28412228410002cc01013d0001380000f20002da0002dc0002960002d80011510001ec00015000084d0000be0168630002de0018630002780000c801694300194300000a0061730101ad0002e60002e42461a10000000002d800011001013d2011312621310000000002960002d800115110115100011000027801013d00025000a17304113125213100000000011001084d0a28411e28412228410002cc01013d0001380000f20002da0002dc0002960002d80011510001ec,
  0x17800698300002800007e0000300000e40000dc00001e0000e200d33300d63300d533001c830018a30019832194a12051a10002e40001400001420001440000000002960002d800115110115100011000027801015d00024a0001880821510002fe00813d00823d00825d04113114123100025000d35300535320115120113120125100019c0002300001060001d800000000011001023d14223101015d0821510002960002d800115110115100027801013d00015000013801025d00024a00018800084d00000a00002400003e00006800027e0411310002fc00535300517314123101617324223120215120213120225120223100019c00023000016800000000011000027801015d0821510002960002d810115100115100084d00000a00002400003e00006800027e04113100025001023d14223101013d00015000013801025d20115120113100019c0002300001d80002fa00633300e3532022510001060000000002d800029620115100115110115100011001025d01023d00024a00018824223124225114123120125100d3530001060000000002960002d800115110115100011000027801013d00015000013801084d01043d00018800084d0a284122284100020c0002f600000a00002400002c00003e0000460000680002f400617300027e18243124243104113101653301655318143100025000517300d53300d5532011512011312014310002ae00000000011001084d0a28411e28412228410002cc00027800020c0002960002d800115110115100018800813d04113100517320113100024c00000000011001084d0a28411e2841,
  0x20d8810018c30018a30128c30168a31ce8810000000002300002d800029620115100019c0002f80003000002d421d84120984122184100115110115100011000027801013d00015001088d01084d0101ad01015d00024a00018800084d00813d00823d00888d04113114123100d35300010600484300013e0001d800084300025000d1731dc88108a15109215109e84100003620d8810121730018c30c61a10000de0128c31ce88120e8810003060018a30000dc0168a30000000002960002d810115100823d14123100813d04113100115100011000027820115100024a00018800d35300010600484300013e0008431dc88101088d0002f801084d00023000019c0001d800025009e84101015d08a15100084d0003000002d422184121d84120984100888d20d8810018c30000de0128c320e88101023d00d17300003609215101217314623101013d00015000013800030200030401633300d3330101ad0c61a10001b22012310081ad0c51a12051a100026a00014200014400435310413110c1a10001b30000000000282463310000000002d800029620115100024a10115100018800115100823d14123100d35300010600484300013e0008431dc88100011001088d0002f801084d00027800813d04113100023000019c0001d800025009e84101015d08a15100084d0003000002d422184121d84120984100888d20d8810018c30000de0128c320e8811ce88101043d00d17300003609215101217318643101023d1462310101ad0c61a100843d1814312012310084ad0081ad01013d0001380000f2000150006333006633006533006c830068a3,
  0x10115100018800115100d35314125114123100084d0000da00003e00011001013d0001380003000000f20002f800027800015001088d01025d01023d0101ad01015d0c61a10ce1a10de8810060070028a300010026625116623100e35300000000084d00008200011001013d00013801084d01025d01015d00031208a15114a25120a84124a2510062d300000000084d0000b400001a00000a0002d800029620115100011001013d0001380003000000f20002f800027800015001084d0101ad00031000017800e1b321e84100025200285300025400000000084d0000be00008e0000880000680003000002f800011001023d24623126623100027000000000084d0003080000c80000c400007a00004a00002c00002400001a00000a0002300002d800029620115100019c0002f80003000002d421d84120984122184100011001013d0001380000f200115110115100027800015001084d0104ad01043d01025d01023d0101ad01015d00024a0001880048430001d800025000d17308a15109215109e8410121730029530129430c61a11462311864310a625100194314125100d35300013e0008431dc88100030c0001780163330165330166330161b300030a2462312464312464a12461a100d3330002e42051a12054a120123118143100014200d53300d6330001440001400000000002f80003000002d421d84120984122184100011001088d20e8812268810128c320d8810018c300000000084d0000da0000c400001a00000a0002f80003000002d421d84120984122184100011001013d0001380000f200027800015001088d000178266881,
  0x101ad01015d26613100031c2461312521312012310060070029330021b30001f00001001de84121e84124e1a10001ac0168632051a10018630000000002d800029620115100011001013d0001380003000000f20002f800115110115100027800015001084d01043d01025d00018800084d00031e20125100825d00000a00001a00002c0000460000880000b400032000017826625125625124a25100285300265300031009e84119a43125a43100028400025001655301653318143120143100d55300d5330002ae00000000084d00825d0000b40003000002f800011001084d01025d20a84121e8412262510028530000000002300002d800029620115100019c00011001013d0001380003000000f20002f800115110115100027800015001084d01025d01015d00024a00018800084d00030800000a00001a0000240000c40000d000031a0048430001d800030e00028404113100031c00e17300017808a15109625109e841002a430a625100030c1412511dc88100d35300084300013e0000000003000002f800011001023d01013d2462312662312562312521310023330000000003080002300002d800029620115100019c0002f80003000002d421d84120984122184100115110115100011001025d00024a0001880801510881510001060000e800800500d35300400714123114125108417100031600031400186300031824a25100031000000000084d0000be00001a00000a00011001013d0001380003000000f20002f800027800015001084d0101ad00017800e1b320a84121e8410002520128632061a10000000002d800024a000296,
  0x33209115100019400000020e1a12121a10021b300000024a35120a35100004400000008125110115100115104113100d1730000000002300002200001d80000ea0000ec0000fa00d2331492511552510092331051310c51a100d1730911510003300001b200013e00033200014200035315425100435310413110c1a10001b300000001e1b300d1b300000001e35300935300000008125110115100115114125100d35300000000011000018800024a01025d0002960002d810115100115100032600535314123114125100823d00032a00031024a25100000000084d0002d800029600115100024a00018810115100032600535314123100823d0000b400006800003e00002400001a00000a14125100011001013d0001380003000000f20002f800027800015001084d01025d01023d00017820a84121e8410003200028530a625116623122623100e17300e27300e33300032800022000023000022800016811013100415300433308025108825109425114423100027300000000030000084d0002d800029600115100024a00018810115100032600535314123100823d0000b40002f800011001084d20a84121e84100285300000a01013d22613100023604113100517300000000011001013d0001380003000000f20002f80002d800027801084d00084d00032220113100813d00000a00001a0000b400032400017820a84121e84122613100285300000000084d0002d800032220113100813d0000be00003400002400001a00029620115100019c0002f80003000002d421d84120984122184100011001013d0001380000f200015001084d,
  0x36a24613110113100035400023000022001023d14623124623100028414123100036e01043d18643100037218143100036c00037020123120143100037611013110413110013100053300033319843115423100463300000000433314023115423114423100037400000000037000453319843100063300d63300036c0000781864a10104ad00000000843d24643100001201043d00000000d53300035e00002a00000000036400d33300000000036200d6330000000000ea00115100113100815d24613100001201013d0000000c61a10081ad2461a100001a00e1b300000000004c01e1b300000001e33300007600000001e6330000a000000000035600d85301a85300000000d53300009c0001540000000002301001311804310c01b10045a300000000032c0003580008530881511c884100485300000000032c09c8411dc84100485300000000d8530000ba00000001023d24623114123100028414623101013d24613100013d2061312011310003040163330053330000000000f200600700015d00000600003601015d00010001617321215120a1510021730000000084ad25a4a100009800a4b30000000cd1a10d11a118e4a124e4a10d94a100034c0045a31844311844a100043d20e4a10000360161730000000095a30000a801e5a300000024e1a12521a10021b30000000ce1a10d21a10021b30000000000f80851710001660000001492511552510093530000000000fa10513111113110915110d1a10050070110050002a80000f80090070000000001940d11a100000010513111113110915100917300000001e1b30000ea00d173,
  0x38c0c51a10cd1a10011b316123100039000000000038e0000e60001f000413300000000023104023100413300000000036a0051330000ec00037200030400037c00553318543119943100500700038401013d0101ad01023d01043d0104ad0002780001380001500c61a12461a11462312462311864312464a118d4a100038600038800038210013120613101633300533315523100038a00010a0011b31612311a143100023104023114023118043100463300963300036200000000004c0161b30000000000ec0050070003840101ad0c61a101013d0001500001380002781041311041a120613100038000004c0161b30000000000ec0050070003840101ad0c61a101013d0001500001380002781101311101a120613100038000004c0161b300000000000600000200517300815d0000f800000000037200036a00037c0055331854310101ad0104ad0002780c61a12461a12464a118d4a100037e0001b310c1a12061a100038000004c0161b300000000513300010a0051b30011b30e11a100000000036600d1b300034000000000036a00009a00002a01013d0101ad01043d0002780001380001500c61a12461a11864310165330001222061a111013110413110013110c1a10001b300036600d1b300034000000001023d24623100028401043d18643114623101013d24613100015000013800027800037200036a00030418143110113114123100037000036c00036e00035400022000023000037800533301633320623120643100037611013110413110013100053300033319843115423100463300000000027801013d000150000138,
  0x843d00823d0081ad00815d01013d00015000013800027801043d01023d0000ea00039e0050070000f80051732111312211310011b300117320d1a120915100019c0001ac00011e0001f021943121523100153300133300163300009a00007400009e01653301633319a4311a243115623101263300000001013d00015000013800027800003601617300000001013d00015000013801015d0821510001000000f200600700000001013d0001500001380002780101ad2061310c61a10061b300038a00039600000000813d0000fa00843d0081ad00001600002a0003a20000ea0003a000039e00500700038421113122113120d1a10011b300000000113118143120113100553300000000001600813d0000fa0081ad0000ea00039e00500700039c0003842211310000000c51a12051310051b30000000000ea00002a00000600813d0000fa00843d00815d0050070003842111310015330011732194312091510000f400011e0001ac00000000001200001a01013d0101ad0002782061310c61a10001380001500061b300000000813d00815d0081ad0003420000000101ad01013d00037a2461312461a10003941051a11111a110d1a11211310011b300000000036a00037a0000ec01013d2461310000fa00027820613101023d1462310003040163330104ad2464a12462310101ad2461a100037201043d1864310003922051312111312211310013330011b315523121523120d1a118d4a100036c0003901041a11101a100037c00013300153300023104023114023121943100463318043100000000036a0000ec0000fa0051b300010a005333,
  0x23121a43122643121623100263300000001013d21213120213122213101043d01023d0003580003ba00039000413321623100011e0023332264310000001041a110c1a10008a30000000104ad20e4a10101ad20e1a118e4a10ce1a101013d21213120213122213100015000013800027801043d0055330055a30054b301253301e5a301e4b321a4310000f400011e0041331041a11101a110c1a10001330005a31804310d84a10044b300000001013d2121312021312221310001500001380002780104ad01043d01025d01023d0101ad00813d00815d0081ad00823d00843d0000fa0003ae0000ea0003b200004c0121b30ce1a118e4a120e1a120e4a100037e0003b40051730000f800016614523118543100533300553300007400009a01233301253315623121625121623121a43100036e00036c0003900000f400011e1041a11101a100013300014418043100463300000001013d00015000027820513121113122113120d1b100117320915100019c0001ac00011e0441a104c1a10501a10584a12194310005a300034c00000000813d00815d0000fa0003ae0000ea00843d0081ad00039e0050070000f80051732111312211310011b300117320d1a120915100019c0001ac00011e21943121a43100153300009a0125330000000003a800813d0000fa00843d0081ad00815d01043d01013d0003aa0003ae0000ea0003ac00039e1824310050070000f80051732111312211310011b300117320d1a120915100019c0001ac00011e21943100153300009a0001200000000011312011310811510051730000000003a80003aa00813d0000fa,
  0x3a20000ec00016620513118543100553300000000019c0000fc00900525e84108925100a85325625126225100035a00a3530001b200000000013d1011311051311111311211310000ea0000ec00039800001200001a00002400002c00007a00000a01013d01015d0101ad01023d01043d0002780003a60001380001500003a80003aa00617300117310915124215125215124a1512661510000f200217300600726215100a00700019c00010200038a0011b310d1a124e1a12621a100e0070001ac01200700011e0001f00002801a24312624312622310163330165330166330013330015331552312152311994310056330000000003ce1011310003980000ea0000ec00000000013d0003ae0003b00000ea0000ec00000000513110513100039e00000000013d00002a01043d01013d00009a20613122213120213121213121a4310125330000000000f421a4310000e600023121623100019c20a15121213120213122213100025100013d00002400002c00008e00000a0023330125330124730002362261512261312264312262312262510002840003c60000000003c40051311051312051311854310055330000000000e600025100019c0003c00003c21011311211511091511111510011730000000003ae0000ea00553321113122113120925100117300000000019c0000f41814311994311a14310000ea0014730892511091512091510051730000000101ad20e1a101088d1ce8810ce1a101013d2021312221310003a80001500001380104ad01043d01023d0c51b10003b81854311854a124e4a100e85300e8a30003bc0000e60000f4,
  0x533300517301617322223121623101233300000010115100115108115101023d2422312022310001581412312012310053530000001011510011510811510003ec20123100517301617322223121623100233300000025623126223100233300000000019c0003a801013d00015000013800027801025d01023d01015d24a15126615124215125215100217300a17316223122223126223101633301627300028400123114123120123100527300533308125100017c10113125625126213100a3530002300001060001d800000000015000013800e17325213126613124a15100a1730000000000ea00125100000000019c0001f011015110413100014400053300463319843100000000032e0000ea00033e00d1730000000000f800900500815d0893510898510003de0003dc2628510000b60000002623510000400000000090050892512622512562510000f800815d00019c0003d400a35301084d0001b20000ae00035a0000000003d200013d00815d00001200001a00002c0000460000b400003e00008e00000a01015d0101ad01023d01025d01043d0104ad01084d0003a60061b32421512521510003a824a1512661510000f200217300600726215100a00700019c00d1530003d40003d80003d601653318e4a10001041a243100e00700011e0120070001ac0002802621a10160070003cc2562510050070812510000ec00000000019c01043d01025d0101ad26243125a43100011e00a47300a5530001ac0041332621a11101511081511001510003cc0005530050071984310000ec00447308125100017c00010625625100a353000000,
  0x1d801e17301015d10015100040225215125213101025d01023d00423322223121623120223114025120a2510022732662512662310003e60003f400028400040000033e00d17300000000015000013800e1730061730041732121310002300000000000ea0000ec0000f80001661452312052310002840101ad0d21a10003a801013d00015000013800027801088d01084d0104ad01043d01025d01023d08015100019c1051310003fe0002300042330001d814025100e1732521a10c51a10052b30051b30161b322223121623120a2510002d20022730122b30003fc2262510000000101ad0d21a101013d0001500001380002782121310061b300014a2521a10003cc0000001ce88109d8410000ea0000ec0000f80001662052310003460891510002840d21a100015000013808015100019c0002300042330001d814025100e1730a12512521a124e4a100185300033c1854a10168530054330003fa00000000019c0000ec0002840001500001382121312222312162312121a100023000025201e17300d1730000f808915109d8410001662052311854310c51a11452310055330056330052b30126330122b319a43121a4311ce88101e5330003f800035a10015118043100453300000000985301e85300000000032c00019c0888410801510841710080050000e80040070000000002840003e60001500001381011310811511412512012310052730053530051730001da0161732121312121512222312162310002200002300122730001d814a25120a25101e3530001060000001011510011510811510003ee266251266231141251201231,
  0x22730042732622511402510000001001710001710801710041530003e600033600033e00d1730891510911510952510003300013530001b20a12510000000811510911510891512221510a115101635300135300000000039010017111017110417100013300000014223114a25100a1730000001452310000ea0002840002300002200c51a100037e0051b30041b32052312051a10c41a10cc1a10d01a10001b308017114023100427300433300036e14223114623115623114a25100a27326643118543120543118043100453300463300d53300d63301653301a63319a4310000000003a801013d00013800015000027808015100019c0002300001d801e1730101ad1001510004022521a101015d2521512521310d21a10104ad01043d01025d01023d2121a100040414023100435300040e24223124225100018a0002840003360003e209525108915109115100935300000008015100023000019c1402310042730042530001d810015100040c25623126623100a27314a25124a25100033400033600000000028400040a10113100113108115100d1730000000002840002300043330000ea0000ec00033e00033c00d1730041b30001420000f80c41a10cc1a10001661452310c51a100036e15623114a25100a27326643118543100040600040822243118043100453300463300d53300d63301e53301a63319a4310000001854310122b30052b320543118043100453300463300d53300d63301e53301263319a43100000018e4a120e4a10d84a10005a300d5a301e5a30000000003a801013d00013800015000027808015100019c000230,
  0x1a24310124b30000000002780104ad01043d01025d0000f00000f200600501e53319a43118e4a101a5330124b300014a22225100000000823d00028400825d00815d00813d10017100017108017100415304017100023d00025d00043d1402310001b218043100453300463300042600000800003c0003360003e208915109115109525100935300000000825d0003e600823d00028400843d00815d00813d0000f00000f200600501013d01023d01043d0002780003a80001da0003360000ec00033e00d1730000f808915109115109525100016600935314523118543100008601e35300d63300d5331562310000a001a63300009c01e53319a4310000001001710001710801710041530401710000f00000f200600500000c00000401013d01015d01023d01025d0002780003a825213125215101e17300042200023d00025d1402310001b200427300004000006a00041c0003e60003360000ec00033e0000fa00d17308915109115109525100033015623114a25100a2730000000000f00000f200600500000400027800000c0003a801e1730101ad2521a10d21a101015d25215101013d25213101043d01025d01023d10017100017104017100413308017100415300001a00005a00002c00006e00007a0000b400003e00006800041000014a00041c0003e60003360000ec0004200000fa00000008017104017100017100041c00033600033e0003e60000ec1001710041330000f00000f200600500d1730000f800016600041225623100041e14a25100a27300227300427316225114025100000001635300041a00000025625124a25100a273,
  0xe35300e8530001b200035a00000001015d00044c0003a80002780101ad01013d0000f00000f200600500600700a0070121730002360001022121a100e1b300025200000021215120a1510121730000000000f00000f200600501013d01015d01025d0002780003a800044601023d00043c00044800617301635326615126625108115110115114125100535300000001025d01015d00043600043e0004440000000001da00e17326615126625126613100033600000000019c0003a800027801025d0101ad01015d01013d0000f00000f200600500044201253300553310113126613122613100e3530002300001060001d800000000019c0d21a12121312121a10002300002520001d800e1b300010626615126625101e35300032e0000000003a800027801025d01015d01013d0000f000813d00815d00823d10113108115114123100553300535300517300547300009a0125330000840001da0003aa00009201247321213121215100019000043e14a25100022000023000417301e35300010600000020a2512262510124730812510054730000001562311662310126331412310056330000000000a40124b30000000000ea0000ee00000022615120a1510811510124730054730000002054311854310c54a10054b300000000009a01653300000000843d26243100000c00e17300000014523100027801025d01023d0002840000f00000f20060050042531402312052310056330051b30054b300553300009e00004c0000a400009a00042a00453318043100042c0165330001242222312162510126330000000104ad01043d19a43118e4a1,
  0x1101510001a620a2510005530001061984310044730000000003a800027801015d0000f00000f200600500001a00005a00002400002c00003400004600007a0000c40000b400003e00006800008e00000a00045a0003aa0061732661510811511011510051730000000000f00000f200600501013d01015d01025d0002780003a800044601043d01023d00045826643126615126625118143108115110115114125100044a00553300517300555300527300535319a43121a43100044c01e53301e5530000f400011e0002ae0041332121310002361001511101510003f20001a614a25120a25100013314423101e27300010600427300000000032c0000f00000f200600501013d01015d01025d0002780003a800044601088d01084d0104ad0101ad0060070004500004561011311011512261310000fe00022000023000019000045208884109c84108015109015100085300017300e8531ca8411ce88100a00700010200e1b30002520041b32261a12121a10c44a11111a11211a11051a110d1a121a4a12264a100044a0125a31994a10015a30000000003a800027801088d01084d01025d0101ad01015d01013d0000f00000f200600500517308115108125122615116625122625100019c00e3530004420001b20001060000e800035a00e8531e68411ca8411de8411ce8811e688109d8410898410128c30129330121b30059330051b31cd8810018c30004520004540001ac0441a10040050000002261a10e11a100000000019c0002300001d80000000003a800027801084d01025d01015d0000f000044c00019c00044e14a2511ca84120a251,
  0x22615100045a0001020891510a115109115100117300046600046c2261a120e1a10c51a10004600051b300000000032c01015d20a15100217322615100044c0051730891510911510a11510011730101ad0003a80000f00000f200600500600700a00700010200027800023000022000014200046800e17300e1e300046a0041730041b30888410c41a10cc1a10001e300000000023000022000014210413110013110c1a10001b300000001015d2261510911510a115108915120a1510002780104ad01043d01025d01023d0002300002200000f00000f20060052664312662512662311854310952511452310055330013530125330001a601235319a43121a4a115625121625121623101e53300036e00036c0002c40001440001400000000000120002780101ad00001a00e1b300037e2661a100000001015d00044c00019c00843d00823d01013d00013800027801043d01025d01023d0101ad21213100023614a25120a2510004620001ac00011e0001f00441a10501a10003ca21a4312162310001330055330001b21854311994311a143101e35300535315523100163300009e01263300000000888d0081ad00513320e1a10004600051b30003cc0003800cd88100000000004c0121b30000000003a800027801043d01025d01015d01013d0000f00000f200600500045c00813d00815d00823d00843d1011310811511412311814310051730055530053530004400055330054730001da0003aa00003600044c00004800008419a43121a43100009a00009200019c01e53301e55301e47300011e0002ae004133212131000236108151100151,
  0x911510891510811510952510013532214311a14310055330000000411310000fa0000ec00000001043d18243101023d14223101013d00015000013800027801025d01015d0002300002200004820061730001580165330166332421512422312422512424310000f80911510891510811510952510013530000ec0003300a12510001660001b218543114523100048000553300d63300036e20523100047e0003e400433300453315425119843100063300000001043d18243101023d14223101013d00015000013800027801025d01015d00023000022020223120225100016824215124223124225124243109115108915108115109525100047c0003301854311452310001b200036e00036c00047e0004800003e400433300453315425119843100063300000000011800d53300000000023000022010413114423100433300000000047a0000f80811510001660000ec00000000032c01043d18243101023d14223101013d00015000013800027800023000022000047400045208884108015109015100010600017301e35318443114423100032e00d3530004780046331552511994310003620096330000000001380004760002ae00011800d53300000000d55301e55300000000027801013d0001da00d1730000000001380051730055530001da01e5530002ae0000002261a10051b300010a0cd1a10004540c51a10011b30000000000120003a80101ad01015d00000a00008e00006800003e0000b40000c400007a00004600003400002c00002400005000005a00001a0000f00000f200600500600720a15100044c00217300a007005173,
  0x27800043d00002c01043d1a243101013d0001500001382224310165330003aa2624310000b40000e000001a0101ad01015d00a8530004962621510a11510911510891510811510011730000ea0454312054311854310055331051311051a12521312621312461312621a124e1a100022000023000a1b300a98300035800046a0041b30001420009830cc1a100000001043d2624312224311a243100043d00000a0000b400002c0101ad01015d01013d0004942521312521512521a10811510000ea0000ec00048600016600034218543100048a00000000019c01084d25e84126684124a84100043d0000b400a85300035a01043d2624312224311a243100000a00003e00002c00001a01025d0101ad01013d0004920003e60812510000ec00016604543118543100048a1051311051a126213124613100028800a17300000025625126225100a3530001b200000000043d0000b401084d01025d01015d0000f80000fc00900508925100048e0002d226684124a1512521510003e000000000043d0000a600003e0000b400019c01013d00015000027801043d01025d0000f000617321a43120643122243100048c00e85300035a08015110015100040200253316625122625100e3530001b200000001088d01084d1ca8411ce8811e68410024e300000001013d00015000027801084d01025d01015d0000f00061730165330055332054310001660000f80000fc26615124a1512521510002d20003e000000001013d00015000013800027801043d01025d01015d18243100027e000486000484202431006173000158016533242151242251242431,
  0x15330000000002842214312194310011330016331111512111512111a121523100d13300019c0001f00001ac0000002014311814310054730000000003e60000fc0812510001660000ec00000000043d00000a00003e00002c01013d00015000013800027801043d01025d01015d1a243122243126243101653300049a00049809d8410898410004a20001660004380000ec04143120143108115108125118143100017c00037a26215126615124a15125215125625100553300a17300a35310113100010626213100045200000000027800043d00002c01043d1a243101013d00015000013822243101653326243100000a00006800003e0000da0000c800001a0101ad0054310454312054311854310055331051311051a12521312661312621312461312621a124e1a100022000023000a1b300046a0041b30c41a10cc1a100049e0169430004a009115108115100049c00194300000001013d2461312621312661312521310002780101ad01015d2621510003e800028800000001088d01084d1e28811de8410dc88100a8a30008a30000000911510101ad2621a124e1a100a1b300046a0002200002300041b30c41a10001420cc1a10001b301013d00013800027801025d01023d12115100028808015100041400041c0952510a12510003300001b200000001043d2624312224311a243100043d00003e00007a01013d00015000013801025d01023d01015d1422312421512422312422510001580166330911510891510811510002840003e60952510000ec0013530001662214311a143114523100563300000001084d25e84124a841266841,
  0xc61a101043d18643101013d0001500001380002780104ad19943100034c0005a30d84a12064a11a14a100043200153300000000023000022001013d00015000013800027801025d00025d00043d0004ad0001b21804310d84a100004000a3530044730005a309625100009001e47300d47300034c1994310000001011310000ea0000ec1111311051310002780101ad01013d0003a80004ba1091510003420004b200034a00001a00013d00015d0001ad0002520001da0091730000000003a801013d0001500001380000f20060070002780101ad01015d24a15125215100a00700217300010200000a00000c00013d00015d0001ad00025200001c01e1b30004b20091b310d1a10000000000ea0000ec00500500016600813d0051330004ae0004b601013d2661312461310004b400000000000200001400000400013d00015d0001ad00025200000000813d0004b000013d00015d0001ad0091331111a10004b200025200000c00000401013d01015d0002780003a80003e800000000001400001c0101ad00034a00000000813d00000a00001201013d01015d25213124a1510021730000001091511111510090070110050002a800000001013d24613126613124213125213100015000013800027801084d0104ad01043d01025d01023d0101ad01015d00043d00001a00009600002400002c00007a0000b400008e00000a0021b300034a0023330025330002d200217318e4a124e4a115625125625125623121a43100012425a43124a1510166330003e60002840165330164730004340004a60004a80004aa0054730051331994311a14311111a1,
  0x43330000000101ad0c61a101013d00015000013800027801043d00843d24643100001a0061b300000001013d01043d18643101023d1462310004ca0001380001500002780004320101ad0c61a100563300553315523100039824623100001a0061b300000001023d14623101043d2064310004ce01013d1864310004ca0001380001500002780004320000ea0000ec0050050101ad0c61a10015330013330004d00061b300001a00843d00039821943119943100553300000001043d01023d24623124643115523121943119943100563300000001013d0001500001380002780000740163330000000000ea0000ec00500501013d00015000013800027800563300553315523116123100039800133300002401633300000000015000013800009e0166330000000002200002300001a300046a0041b30001b30000ea0000ec00500501023d1462310101ad0c61a101043d18643101013d0001500001380002780104ad00d43318043100453300035e00039800009600002400002c00015400e5330095332462312464a12461a10d94a10004c410d1a12062310164b300038a0004c20054b30011b30d84a12214a100000001013d0001500001380002780003660091b30000000001a30002300002200000ea00028401013d00015000013800027800046a0001b318043114023100463300433300036c0003640093331552310000000002300002200000ea00028401013d0001500001380002780164b300038a01633300d4b30054b30091b30011b30004b322143122123100046a18043114023100463300433300036c0093331552310000000101ad,
  0x39601023d24623100028400037a00036a0101ad2461a10c61a10002780004e800037e0091b310d1a10000000000f400011e00014200046a0041b30cc1a10c44a10004c800000001023d24623100028400037a00036a0101ad2461a10000f400011e1462310c61a101013d00015000013800027800037e00d33300046a0003760000000001500001380000a40164b30000001854311051a100553300000000036a00037a0000ec00027801013d0001380101ad0c61a100015000038a2461a124613100010a01023d2462310002841462310004ce0004de0004d40004da00933300000000027801013d0001380101ad0c61a100015000038a2461a124613100010a01023d24623100028400037a00036a0003960104ad2464a10004d601043d18643119943118d4a11a14a100034c0004c60004dc1211a10003800000000000f400011e00014200046a0041b30d84a10cc1a10c44a10005a300000000027801013d0001380101ad0c61a100015000038a2461a124613100010a01023d24623100028400037a00036a00039601043d1864311462310004ca0004320000f400011e0055330004cc0054b31211a100047e00034000014200046a0004c80041b30cc1a10000000000ea0000ec00500501023d1462310101ad0c61a101043d18643101013d0001500001380002780104ad20643100038a0004320004ca0004ce0004d20004d62214311a14310055330004d400039800933300001a0000960003a60061b30164b30002200002302462312464a12461a10054b30044330004cc1211a10003400e14a118c4a11844a10001420001b300046a140231,
  0x5a300d6a31402311804310d84a10046a300000000013d0001ad0004ad0004dc00000001023d1462310101ad0c61a101043d18643101013d00015000013800027800038a0004320004ce0004d60004ec0055a30004f60061b300001a00813d00815d00823d00825d0003e600d53300d1b30004fa0004d82014310000000003e60001500001380000f400011e0004f80011b320113120115120123120125114125100036c00d3330003761001310003e40000002211a12214a12211310004dc00000000037a0011b30004d82211a12214a10004ea0000000004f001013d00013800015000027801043d1864310004320101ad0c61a100038a0104ad0004f200001a0003a60061b32464a12461a100036a00037a0cd4a10c54a10d11a10055330003400011b30004d82214a12211a10004dc0000000004f00004ec0004d601023d1462310004ce01013d00013800015000027801043d1864310004320101ad0c61a100813d00815d0081ad00823d00825d0084ad0cd1a10d11a10c51a10003e60d94a100553300d5330015a32212312211312214a12211a12212512214312211510002200002300004dc00037e00035c14125100036c00d3330003760003e40000000004ec0101ad0c61a101043d18643101013d00015000013800027800d5a30004ee0061b300001a0081ad0084ad0cd1a10d11a10c51a10d94a100034c0000000101ad0c61a101043d18643101013d0001500002780104ad2464a12461a10cd4a10c54a10d94a10d11a100034c0000000101ad0c61a101043d18643101013d00015000027800005e0165a300000001013d000150000138,
  0x125a30025a30125330055a300025600d5330000ea0000000000f400011e00050e00051400046a0001420041b30c41a10cc1a10001b31804310045330104ad0004dc21a4a12224a10003a801013d00015000013800027801043d01015d0004fe00825d00884d0003e60051b300d53300050400009a0004a601e53300047418243100025201253321215100000001015d01013d0004fe0000f400011e2121312221312021310001ac20a15100051000051200000a00000e00815d00825d0003b60003ae0003e60000ec0000000003cc20a15100217300044c2261510003ae0000ea0051b32091510004f821113100117300000020213122213121213100813d22613100000a0021730000000104ad0101ad01013d00050c2061312061a12064a10004dc00000001013d0004fe0004ec0055a300050a0005062054a12051a10005040004dc00813d24613100039a0000000101ad0c61a101013d0001500001380002780005080061b300001a00813d01113100050200035e00000001013d24613100036a00050200035e0000000004ec0055a30101ad0c61a101013d0001500001380002780005000004fc00001a20d1a120d4a10061b30004ea0000002054a12051a10003cc0004dc0000000000f400011e2111312111a100014200046a0041b30045330cc1a10c41a11804310001b300000001023d14623100825d0003e600d1b30004fe0004ce0101ad0c61a101043d18643101013d00015000813d0004f800823d0000f400011e0004fc20d1a120d4a10004ea0004dc0066a32011310041330000ac0013331041a11101a110c1a1155231215231000133,
  0xf400011e00051c2121a100052600813d00815d00823d00825d00884d0003e60051b32051a12111a12211a120d1a10004a60011b300047420115120113114123120125100019000417300010600d3530000840001a60000000101ad2121a120e1a12221a101015d00001a00002400002c00004600003e00006800000a00051e0051b32051a12111a12211a120d1a10011b300052020113100052400025620215100033a00000000051e0003a80002780104ad01043d01025d01015d01013d00052218243100048200047800047400000000032c0001500001380000f400011e0021b30004460001900041730041b30888410801510901510001731844310c44a100453321a4a100d5330125330000000003a801013d00d13300027e2261310021b30000000003a80002780000ea00125100113100115100143100123100027e0002740021b300000000050e0003a80002780104ad01015d01013d0004fe0000f400011e0005140004dc00014200046a2224a120e4a121a4a10041b30cc1a10c41a10001b318043100453300051a00813d00d13300005a00002400002c00003e00006800000a0000ea00051800027e0011510002520003e80000000000f400011e00050e00051400046a0001420041b30c41a10cc1a10001b31804310045330104ad0004dc21a4a120e4a12224a10003a801013d00015000013800027801084d01025d01015d0004fe00051600001a00005a00002c00006e00007a0000b400003e00006800000a00051800025200041000e1730125a30025a32668412662510055a30003e60005040004740004a6000000212151202151,
  0x2011510811510011511ce8810001ac1001510168530169a32051a12111a12211a120d1a100035a0019a300d8531dd8410000000000f400011e0041330002780003a801013d0001500001380061730004fe0003aa01088d01025d01023d0101ad01015d0000ea0051b300053a00027e2521312661312621310004b00003480021b30023330161d31ce88124e8812562511562310168530169a301635300053c0001ac2051a12211a100052c0000000000ea2111512091512211510011730011d30013532051a11cd8810952511041a11101a110c1a100d85300d9a30003580009a30000000000ea0000f400011e0005040004f821113100052c0011730001ac2091512421510003da2661512621510003480000002421512521510021b30000000ce1a10de8810e21a10028a300000019a43118e4a11824311a24a10024b300000001025d01023d01015d26615126625126623108115100052a0000000004f800050400052c0004dc20d4a12194a10011b30014b300050200011c00d5330000000004fe00050e0003a80005280003aa00813d00815d00823d00825d00884d0003d00003e60051b30005040004f80004a600047400052a00052c0004dc00025220d4a12111510011b30000002111a120d1a10011b300000000032c0003e60003a800047401013d00015000013800027801043d01023d0000f400011e20115114123120123120125100019000045200010608884108015109015100d35300017300008400018a18443114423101e35300453300463315623100d53300d63300043200009e01a63319a43100000000050e0003a80101ad0004fe,
  0x1600014a0161b30121b30101ad0ce1a10000000000ea00055400054e0005520101ad0003480000000451a11051a10003cc0051330000000000f00000f20060050000ea0000ec00016600500500054e0003a800054c0003aa0005500051330051730003da0000f80000000003980003d20004ac0000000000ea0000ec0050050001660004b60003840003980000000000ea0000ec0050050001660000f00000f20060050003a800054a0003aa0003d20003da0051730000f80000000003a80003aa0000ea01013d00015000013800027801088d01084d01043d01025d01023d0101ad00813d00001a00003800002400002c0000620000b400003e00006800000a00027e0061732521312661312621310002d20003480025330021b30023330004b000034a0161d300038a19a43125a4311ce88124e8812562512562311562310004320168530169a30002840163530005480051330004e210d1a10004a60004b80000000000f400011e0041330005460001ac2111512091512211510011730011d30cd1a11051a100053c0000002051a12211a100052c0000000003a60101ad01015d01013d22213100051000033a20a1510001ac0000000101ad01015d01013d0000f400011e20113100813d00001a00002400003e00006800000a0003a60003a800027e00054022213122613100051000033a20a1510001ac00000020113100813d00000a00002400003e00006800001a0003a60003a800027e0000b40000620000f400011e00413301013d00015000013800027801088d01084d0101ad0061732521312661312621310002d20004b00003480021b3,
  0x24243114925120925120915121943119943100036e00036c00019c10015111015100011e00014400463300013318443100000000056c00004c0005580000000003a80003aa0011730011330000ea0000ec0050050003d201013d0001500001380101ad00055c0011b30003b000001a00005a00003800002400002c0000340000620000b400003e00006800000a0005620003da20915100019c0001f00001ac20d1a12661a100034a0000000000ea0000ec00055e01013d0001500001380002780101ad2621310004860003da2211312051312111310011b300117320915100019c0005680001f00001ac2621a120d1a100000001023d2622311622312152310004ce0013330000001492512092510001b200d35301e35300000000d8531c984126684124a84125e84100a85300000001013d0001500001380000f20060070003a800027801084d01025d0101ad01015d0000ea00010200a00714a2511ca84124a25124a15124a8410163530168530169330005602621312211312051312111310019330011730004a61dd84120915114925120925100d85300019c00d35300035a0001b20000000104ad0da4a10101ad0d21a10ce1a101088d01043d01013d0000ea0003480125a30125332661312661a12664a12664312668810004860003cc2211312111310019330011b30015330dd88118d4a121943100d1b300053e00d5a30000000004b60003980003a40000000000f00000f20060050003a800617300000a0003980003b00000000005580000f00000f20060050000ea00055400055600054e0061b30101ad0003480000000000f00000f2006005,
  0xe21a10125a30121b31422311824310004ce0004320005822051a12111a12211a120d1a10015a32194311994310005840003ae00133300057a2152310000000003a801025d00027801013d00015000013800000a00617326625101084d2668410004a60004740003aa0101ad2661a101043d26643118243100043200058201015d26615100004600002c0005320004780011732091510000000051730004e20004a600000001013d00015000013801023d0101ad00e1b300e3330ce1a10d21a10e61a114223100a1b30000000000ea0000ec00500500016601013d0001500001380003a801015d00e1730001da00917300057c1091510000f800047400000024a15125215126615124215100a1730000000101ad01015d01013d00057221213120213100057600057800019c0001f00001ac20e1a100057400046000001a00052c0081ad00000020915100117300003600044c00000001013d20213121213101043d01025d01023d0101ad01015d00815d00001a00000a0003c80001f00005740001ac20a15122615100217300000020e1a100033a0004602261a100052c0000000003900011330000ea0000ec00500500016601013d0001500001380003a801043d01023d0003aa0003d200117300056e1422311824310004ce00043200133300153300057000617300635300627300647300000a00004200006c00009200815d00823d00825d00843d0003c60000f82091511552312092510001f011015100036e00d35300d27300014400010600427300000001043d18243101023d14223100039001013d00015000013801025d01015d242251242151,
  0x4740005920005462014310005420002561814310000f400011e0001900004520005240041a30888410801510901510c41b10001730000000003a800058e01025d26625101084d2668410101ad2261a10005900004a600047401043d2664312121a12221a120e1a100052000027801015d01013d00047018143100045a1824312021512021312024310004780000002051a10c51a10051b30000000101ad2121a120e1a12221a10003a800027801043d01025d01023d01015d01013d0025a30021b319a43121a4311422312021512021312022312022510000f400011e00048200016800047400d15324225124243100047800047c1854310000000101ad00014a2121a100000000000a00006800003e0000da00004600002c00002400005a00001a01013d0001500001380003a800027801088d01043d01025d01023d0101ad01015d00058800053600038a2221a120e1a10025a30121b319a43121a4311422312021512021312022312022510000f400011e00048200016800047400d15324225124243100047800047c18543100000000000a00006800003e00007a00004600002c00002400001a0003a800027801043d01025d01023d0101ad01015d01013d0005862221a120e1a10121b314223118243120215120213120223120243120225100019c00023000048800016800047400d15326643126625100047800047c18543100000000000a00005a00001a01013d0001500001380003a800027801084d0104ad01043d01025d01023d0101ad01015d0003aa0061730161b32661a12664312661512668412662512662312661310ce1a10da4a1,
  0x1ac00011e0003ca2264310004900003d600000001013d0001500002780003a800000a00013800e17300059800006800003e00002400001a01025d01023d0101ad01015d00022000023000059c22223122215122225100025200016800e1b314223114a2510001020000f200a0070060070000000051b300513300059800000a00008e00006800003e0000b40000c400007a00004600003400002c00002400005a00001a01015d00059a20215100046e00000000032c00023001013d0001500002780003a800013800e1730104ad01043d0101ad00019000045200025208884108015109015100e1b30001730ce1a10da4a10e61a10e64a10c41b10125a300010a0cd1a10c51a10003400d94a10095a300045a0045a320243118443100000000000a00008e00006800003e0000b40000c400007a00004600003400002c00002400005a00001a0003a801013d00015000013800027801025d01023d0101ad01015d2221a120e1a12121a100052000058a00058e2261a100059000059400e17300059600047000045a14223120215120213120223120225100019c00023000016800000000032c0101ad2261a12121a120e1a12221a10104ad01015d2111a12211a120d1a10005460002562011310001900004520002300041a30888410801510901510001730c44a121a4a12264a10125a32194a10015a300000000032c0101ad2121a100058a00001a00005a00002400002c00004600003e00006800000a00058e2261a100059020e1a12221a100008e0000b40000c400007a0000340003a801084d01043d01025d01015d2664312668412662510004a6,
  0x5a40005b40002520003660ce1a101a1b314223120223120225100016800000022215120215100046e00000001013d0001500001380002780101ad01015d0d21a121215100e1b300025200000000059800000a0003a801013d00015000013801043d01025d01023d0101ad01015d2221312021310003c82121310001ac0005a60000f200413320a15100517300600700217300a00700045e2261510001020000ec0000f80001660005ae0005ac0005a400000001013d2121312021312221310000b40000da00007a00002c00002400009600005a0004600003be00000001013d26613101025d26625101084d26684101015d2661510101ad2661a100059800000a0003a80005a80005aa2011312221312021310003cc0001ac22113121113100057800000001013d00015000013800027801025d01015d00046a00037e0004460002560001900000000003a801015d0051b30c51a10004a60004740051730005a600019022215120215100044c00000001015d01013d2221312021310001ac00044c00000000032c0051b300513300059800000a00008e00003e0000b40000c400007a00003400002c00005000005a00001a0003a801013d0001500001380002780104ad01043d01025d01023d0101ad01015d00e17300059e2221312021310003c80000f20004580004500060070000ec0051730005a020a15122615100a0070000f800010200016600e1e30c54a12264a11a64a100e47300e5a30005a20041331041a11101a110c1a10001e30005a30888411984a10044730000000501a10441a104c1a10584a10005a300000001013d20213101043d,
  0x2521510811510004740001900051730104ad00034e0cd1a100022000513301043d01025d01023d1412510052330052730003f414423100047e0042b300036e15623114a25101227300a2b32224312664a12664311844310d94a11814310045a300463300563300034c01a63319a43100000000023000022000014200046a0041b30cc1a10c41a10001b300000001023d0005b626623101025d26625101084d26684101043d2664310101ad2661a10005b000022000059800000a00006800003e00007a00004600002c0000240003a801013d00015000013800027801015d0005b40005be0003f60001da0004460004740005820004880004a61855310005ba0c51a114523100014200046a0041b30053330cc1a10c41a10005bc0001b300433300042e14025100000000032c01015d0005b401023d26623101025d26625126615101043d2664310101ad2661a100059800000a00008e00006800003e0000b40000c400007a00004600003400002c00002400005a00001a0003a801013d0001500001380002780004520002520005b80888410801510901510001730842710005ba00045a1412312222510053330005bc0003f200022800000001013d00015000013800027801023d00036e01a33315623100000000001a01013d0001500001380101ad0004660ce1a101a1b30051b300034000000000027801043d01025d01023d01013d18243120223120243120225100048800047800047c1854310000000005b000022000059800000a00006800003e00002400001a0003a801013d00015000013800027801025d01023d0101ad01015d00e1730005b2,
  0x884d00058220115122115120915100117300000000032c00047e0002200005d811013110013100033300017315423108884100425300000000032c00023000022000433300417314023115423108884100025300000000032c0002300002200001900004520005ce00433308884108015100025315423100000001015d08215101013d0001500001380002780004740005d200e17300000c00825d00884d0004a600000001013d00027801015d0821510001da01025d24225124215100033608925100917300000001015d24215101023d24223101025d24225114223100d1330003a800027801013d0c51a10d11a10005cc0005ce0001da00033600057e24217100000000023000022000019000045200433309015100014400000001013d00015000013800027800036e00036414123115523100933300000001043d01025d01023d01015d20223120243120225124225124243124215100047c00000000032c0051330003a801013d00015000013800027801043d01025d01023d0101ad01015d0d21a12121510004100005c200e1b301e1b30003322521a125215100010a0003400c51a10811510004740004520888410901510001730c41b10005c620223120243120225124225124243100047c00000000027801013d0001500101ad0d21a12521a10c51a100013800023001015d2121510003a82521510811510004740001900051730104ad00034e00022001025d01023d0005c424a2512562512662510022d300a2b32222310042b314423100000000027801013d0001500101ad0d21a12521a10c51a100013800023001015d2121510003a8,
  0x1422310c51a10d11a10005f200013d00015d00023d00025d00d1330005d00005d40005d60005cc00e33300823d0000260000000c11b10d11a10c51a100001801043d00004e0101ad01013d00013800027800015001e1b30c61a10d21a10ce1a101a1b31824310003a80005e80005ee2021310003aa0004320005f000058a0001ac0501a10441a10401b10001330000000d11a10c51a100813d00825d00843d0084ad00884d0d94a10005820015332211310000000d11a10c51a10005ea0005e801043d18243101013d00015000013800027801023d00d1330005d40005d62022310003aa0004320005ec00823d00825d00843d0084ad00884d0d94a100058200153322123100000001023d1422310005ea0005e800d1330005d40005d62022310004ce0003aa01013d00015000013800027800002400002c00004600007a00003e00006800000a00633300048824223100517322123121523100133300000001023d14223101013d0001500001380002780005cc00823d24223100002400e3330000000000ec00016601043d18243101023d14223101013d00015000013800027801015d2021510003aa0004320005dc0000240063332421510005de0000f800000000d1b300034000000000015d0005e201015d0101ad00059820215122215121215120e1a100815d00825d00884d00046000054600059000047000010a0004a60003520005de0000000004b600001600002a00000600825d00843d00884d00054600058200000000023000022000014200046a00014400433300000000517322115120915100117300000000815d0081ad00825d00843d,
  0x1402510000240081ad00823d00825d0084ad00060200453318043100060414125120125100533300000001023d2062310004d600027801013d0001380001500101ad0c61a100038a14623101043d1864310004ca0004d800010a21523122123121943100163300000000035e18143119943118d4a10095330014b300010a2212310000000005c200046a01043d18643101023d1462310101ad0c61a100d13301013d0001500001380002780104ad2462312464312464a12461a10d11a10005fa00001a00006e00037a0005fe1402312062310004ca0161b30004ec0162b300010a2152312212310012b300163320d4a118d4a12194310004dc00d5a300000001043d18643101023d1462310101ad0c61a100d13300023000022001013d00015000013800027800433300036e1552310005fc1804312064310004ca0161b300010a22143121943100163300000001043d18643101023d14623100023000022001013d00015000013800453300463300035e0003621994310096330000000005c201043d18643101023d1462310101ad0c61a100023000022001013d00015000013800027800023d00025d00043d0004fe0005e014023118043100005c01e5a300036e00463300d5a314123115523100036219943100963300000001013d0001500001380002780101ad00004e0003320c61a10ce1a10d21a101a1b300000001013d00015000013800027801023d00013d00d13300023d00015d1422310005d40005d60005cc00002624223100e33300000000001801023d00004e0101ad01013d00013800027800015001e1b30c61a10d21a10ce1a101a1b3,
  0x27814123100036e0043331402312062312012310004ce00533300000000061610013101043d18643101023d1462310101ad0c61a100023000022001013d00015000013800027800e1b300001c0000200081ad00823d0084ad00d1b31412310c51a10cd1a10d11a10d94a100036e00034c00433300035c14023100043d00060600000010013101023d14623100023000022001013d00015000013800027824623100037a14123100023d00036e1402310043330000000001ad01043d0006120005c200060a0006102464310000000101ad0c61a101013d00015000013800027800060e0081ad2461a100001c00e1b300000000043d18043100060c00000001013d0001500001380002780005e600004e01e1b300000000023d00015d01023d14623100023000022001013d0001500001380002781001511402310005fc00433315523100036e0000000005c200046a01043d18643101023d1462310101ad0c61a100023000022001013d00015000013800027800060800023d00025d00043d0004fe1402310005e018043100e5a300036e00453300005c00035e00823d00843d1814311552310005fc0000000005c200046a01043d18643101023d14623100d13300023000022001013d00015000013800027800060614023100433300036e00e3330000240081ad00823d00843d0005cc1412311552310005fe0005fc00001e2061b118043100010a0004ca22143121943100163300000001043d18643101023d1462310101ad0c61a100d13300023000022001013d0001500001380002782062310042330004ce00043200038a0063330004d60004e4,
  0x3800051b30cd1a100000001043d18643101023d1462310101ad0c61a101013d00015000013800027800061e00062200037a0006240005c22061a100043200038a0063330004d60000241814310081ad0084ad0004f40004f000553300052e20143100000000062200037a00061e01043d18643101023d1462310101ad0c61a100023000022001013d0001500001380002780104ad00036600036800e1b300d1b30c51a10d11a100001c00823d00843d1412310005cc18143100036c00035e0004f42062312064312064a100047e0003761101310003330005331542311984a100463300000000061e01043d18643101023d1462310101ad0c61a100023000022001013d00015000013800027800015d0001ad00023d00025d00043d0005c200062000001c00e1b324623124643114123118143100036e00036c00035e00047e0003e400433300453315423119843100063300000000043d00025d00023d00015d00061e01043d18643101023d14623100023000022001013d00015000013800027800823d00843d14123118143100036e00036c00035e00047e0003e400433300453315423119843100063300000001043d18643101023d1462310101ad0c61a101013d00015000013800027800061600061800061c0001ad00023d00025d00043d0004fe0005e000e5a300036e00005c14125100825d00000000061800061601043d1864310101ad0c61a101013d0001500001380002780104ad00061a00823d00001a00005a0061b300e5a32061a12064312064a10004dc00000010013101023d14623100023000022001013d000150000138,
  0x62e0004d60006380004f00005300006040004d81402310005fe00000000063600825d0003e600037a0000ec00039800027801013d0001380001500101ad0c61a100038a00039600823d00028400061200023000022000062c00014200046a0041b30006300c41a10cc1a10005c22461b10084ad00062e01043d1864310004e40004d619943118d4a10004c00014b30005fe22123114023100000000062e01013d01043d1864310101ad0c61a10004e40004d600027800013800015000038a0104ad00001a0061b32461312464a100037a0006341051311111a110d1a10004d80004c60011b30004e00004f60004f819943100034c00000001023d01013d0001380001500101ad0c61a100027800001a0061b32462310002840003a600023000022000037a00036a0004d61462310004ce00061200062c00046a0001420041b30006300006322052312054311854311452310004e600000000037a01023d24623100028400036a00062c00061200001a0003a600022000023000046a0041b30c41a10cc1a10001420104ad2464a10006000004d80004c818d4a10004c000000000037a01023d24623100028400036a00062c0c41a10cc1a10104ad2464a101013d24613100062e0004d60002780001380001500101ad0c61a100038a01043d18643100043200553300010a0004e218d4a10004c000000001023d14623101013d0001500001380002780101ad0081ad2461a100002400633300000001023d1462310101ad0c61a101013d0001500001380002780001ad2061a100038a00062a0081ad2461a1000024006333000000000590000546000628,
  0x1111311051310101ad0c61a101013d0001500001380002780003680004c610d1a10000000000f400011e0005c200046a18043100453300000000063600813d00825d0003e60006440003981011310000ec00000000063600825d0003e600823d00028400813d0004d601013d00013800015000027801043d1864310004320006420003a200062600000000063c00063600825d0003e600823d00028400884d0084ad00813d00062e01013d01043d1864310101ad0c61a10004e40004ec0004d600027800013800015000038a00043201023d1462310004ce0000ec00061200062c00063e00060a0001660004a600064019943118d4a10014b32211310053330051b314925100d00500900700000000063600823d00028400825d0003e600062c00061200063c01013d00013800015000027801043d1864310004320101ad0c61a100038a0004d60004ec0004e400062e00813d0084ad00063e00060a0004f40004f000553300052e2111310004d80000000c51a10004e218543100043400d5a300050400000000063600825d0003e600823d0002840004d600027801013d0001380001500101ad0c61a100038a01023d1462310004ce00039600037a0002200002300000ec00039800061200062c00046a0001420041b300063000063a2052312054311854311452310004e600000000063600825d0003e600037a0000ec00039800027801013d0001380001500101ad0c61a100038a00039600823d00028400061200023000022000062c00014200046a0041b30006300005c201043d1864310004e42464b12461b10004322465310084ad00813d,
  0x15000013800027801043d0006462062312061a12064312061310000f400011e0006500006540000ea00065e00813d0081ad00823d00843d00048600037e2061b10005c200046a00064814023100035e0043331854310005fe0005cc0000000006540000ea00065001013d00064620613101043d2064310101ad2061a10c61a100015000013800027801023d00001a00005a00065c2462312464312461a100028400063200037e18543100064800035e00000001013d2061310104ad2064a101043d2064310101ad2061a11864310c61a100015000013800027800e1b300e5a30004dc00000000032c09c84100000000032c1c884100000000032c08884100000001013d0006462061310104ad2064a101043d2064310101ad2061a11864310c61a100015000013800027800037a00065200813d00001a00005a00e1b300e5a30004dc00000000065001013d00064620613104113100113100062600000001013d0006462061310104ad2064a101043d2064310101ad2061a11864310c61a100015000013800027800064e10115100037a00815d00001a00005a00e1b300e5a30004dc00000001013d0006462061310104ad2064a101043d2064310101ad2061a11864310c61a10001500001380002780000ea0000ec00039800001a00005a00064c24613100e1b300e5a30004dc0000000000ea0000ec00039800005a01043d0006462064310000f400011e01013d2061310104ad2064a10101ad2061a11864310c61a100015000027810513111113100064a0004dc0004e800046a00014200e5a30041b32464312464a10cc1a10c41a118d4a10004c0,
  0x463300453300007c00d63300002e00d53301a63301e53319a4310000000006720003a801015d00000c00047400057c08115100000001043d01023d01013d00066000013d00066c24623124613124643100028400067000143110113100062600000001023d00066c2462310002840101ad2461a101043d24643101013d24613100066600066000013d0002300002200001ad00015d1864310c61a101015d0000ea0000ec00066810513111113100034210d1a100016601100524215124a1512521512661510091530002a800900900066e0005c200046a0001420801510041b30cc1a10c41a10004be0000000101ad00066c2461a101023d24623100028400066810d1a101013d2461311111311051310006660c61a10001500001380002780091b300001c01e1b300000000066600066000043d0101ad0c61a101013d00015000013800027800066a0004fe00e1b300001c00000000066601043d1864310101ad0c61a101013d00015000027800005c00e5a30000000000ea0006660006600004ad00043d00025d00023d0001ad00013d01043d18643101023d1462310101ad0c61a101013d0001500001380002780006120004dc0005e000005c00036e00e5a324623100061414523100000000066000043d0001ad00013d0101ad0c61a10081ad00823d00825d0002840003e60006640000ec00066200039800064800060e00000000825d0003e600823d00028400815d00066000013d10115100062600000000825d0003e600823d00028400843d00066000013d0000ec00039800035e00061418543100000001023d1462310101ad0c61a101013d,
  0x594a104d4a10511a100034c00035c00035a0000b601e8530005640006801101310d01a10041e30091e300005201e1e300000000013d00023000023d00047e0002200001ad00025d0005e000043d00035c0000e800400700015d0005d60003f60004ad00014400433301000510c1a11081510005a30080070d84a100c00700000000002600a33300000000013d00023000022000043d00023d00015d00067201013d00015000013800027801043d01023d00067a00067818143100843d25a4312664312424310006740004520005d600065608015109015100036e00017315623114423118443100463300007c00a63300000000023d0001ad00015d00013d0006720003a801013d00015000013800027801088d01084d01025d01023d0101ad01015d14123114125100823d24223125623126623124a2510006740004520005d600025200065600065a08015109015100002600a33300001c0008530009430d21a12521512521a10003320000b600a8530000ca0811510d11a11de84125e88101e85301e9430dd88100056400994300000000013d00023000022000043d00023d00015d0006720003a801013d00015000013800027801043d01023d00067600815d0811510004740001900004520005d600065608015109015100036e00017314223115623114423118443100463300453300d63300d5330000a001a63300009c01e53319a43100000000013d00023000022000043d00023d00015d00067201013d00015000013800027801043d01023d0006740001900004520005d600065608015109015100036e000173142231156231144231184431,
  0x1023d15623125625100036e14125100000000067201025d01015d00028c24215125215126615108125100a33325625100000000045200065609015100065a0009430801510008530006880000b40000c800001a0006720003a801013d00013800027801084d01025d01023d0101ad01015d26613125213124213100067e2562512562310003e608125100028400d1331011510004b024a15100028800a8531111a11de84125e84101e85301e94300056400d8530099431dd8410000000006720003a801013d00015000013800027801088d01084d01025d01023d0101ad01015d00013d00015d0001ad00023d00022000023000068400068210113110115100813d26613125213124213124a1510000f200600700a0070001020006860004520005d600025200065600065a08015109015100067e00001c00085300017300094315623125625125623100a1b30000b60c41b11442310000ca0812511412510002841ce88124e1a124e8810042b301e85301e9431111a100007001e2b300d2b30005640099430dd88100000000067201015d00000c00057c00000000023d00015d00013d00067201025d01015d01013d0003e600113100115100825d25625126625124225125213100067e0005d600000c00057c00000000013d00023000022000043d00025d00023d0001ad00015d0006720003a801013d00015000013800027801084d0104ad01023d0101ad01015d00067c00028404113100823d24223125623126623125213100067e0005e00005d600001c0003f600000c00057c00a17300a1b30811511ca8410ce1a118e4a124e4a124e1a10454a1,
  0x68800000a0000240006720003a801013d00015000013800027801025d01023d01015d00044600057c10115108115100115100047400028404113124223125623125213100a33300000001013d00015000013800027801025d01023d00068a10113104113100113100069814223124225100036e14125100000000068a00068e00068800002400068c08115100113104113110113100045200065609015100065a0009430801510008530000680000b40000c800001a00067201025d00069624a25126625100a33300069000000000068a00068e00068800002400068c08115100113104113110113100045208015109015100065600017314423100065a00094300085300019000019c0001f000000a00006800003e0000b40000c800008200007a00006e00004600002c00005a00001a00067201013d0001500001380002780104ad01043d01025d0101ad14125100d23300d33300036e0005bc14a2510d21a12521a10006902664a12664311814310006920006940005980002520c41a10005c80003322014310c51a10cd1a10d94a11844310045a300463300034c00d63319a43101a6330000001814310811510006720003a80003aa00517320143100052a0000000101ad0d21a101013d0001500001380002780d11a10003320005c200058c2111a100010a0000000101ad2521a10d21a10006720003a801013d00015000013800027801084d00227300a8531de84125e84101e85301e94300056400d8531dd8410099430d11a10003320005c20002e200058c00010a00000000113104113110113101013d00015000013800027801025d,
  0x1500001380002780104ad01043d01025d01023d2562312622310022b300227300263318e4a124a25125a4311412511814310052330004762011312014310002ae00d53301e53300000000068800003e0006a800002400006800000a0006720003ea0003f00011510811511011510003a801013d00015000013800027801025d01023d01015d0004460004740002840411310003ec25213100000000019c00068800000a00003e00007a00002c0000240006720003a801013d0001500001380002780104ad01043d01025d01023d01015d0001f00006a00006a400047e0005d60003f600044600057c10115108115100115100047400028404113104143124223125623125213125a43100233300a17300041400a53300a63300043024a2510006a60001a60163532222512224a10001b20001400003e415423100453300063319843100000014125100115108115110115100047e00019c0001f000032e0053532012510001b20003e40043330045331542311984310006330000000006880000da0006720003a801013d00015000013800027801088d0101ad01015d0001ac0006a21011310411310011310005980003aa0003ae25215126615100058a0005360003da00000000068800000a0000b400002c00001a0006720003a801013d00015000013800027801084d0104ad01043d01025d0101ad2661312521312421312621310005440002d20021b300253300217300034a0004b00004ac0003aa18e4a125a43124a25110115100115100054200043204143100058200000000069c00069e00000000069a000390110151100151104331000133,
  0x812511412511011512011510053530000000006b60006bc00068800000a00067201015d0006c624a15126615126215100217300000000068800000a0006b60006c20006be0006bc00006800003e0000240006720003a801013d00013800027801025d01023d01015d10115108115100115120115100517300028404113125623126623100a3330023332221512621310006c414a25124a25101635314125100535300000000047e00023000022000a17300a2730005da0002281101310043331402311542311482510002730000000006720003a801015d0003aa0006c000000000044c2221510000000006b60006bc00068800003e0006ba0006b80000000006880006720003a801015d01013d2121512521512521310003aa10115108115100115120115104113100517300000001015d2421510003f00000000006b600068800000a0000240006720003a801013d00015000013800027801025d01023d01015d0006b424a15126615126215100217300000000068800000a00006800003e0000240006720003a801013d00015000013800027801025d01023d0006a80003ea0003f00006b00006b40000000003f20002840006b20000000003ec26623100000000068800003e0006a800002400006800000a0006720003ea0003f001023d01013d2521310006ae2662310006ac0000000011510811510006720003a800027801025d01023d01015d01013d1412312012310003f40052530000000411310006aa00068800003e0006a800002400006800000a0006720003ea0003f000115108115110115100007a00006e00004600002c0003a801013d,
  0x46330000000006d00006ce0006ca00815d08115100813d00113104113110113100068800067201013d00015000013800027801015d20115122215100517300045e0003520000000006d00006ce0006ca00823d14123100815d08115100813d0011310411311011310006880006720003a801013d00015000013800027801023d20123122223100517300535300533300527300045e0000360000840000740000800003ee0006ae0000000006ca00813d0011311011310006720003a800815d0811510411310004740004520801510006560901510001730001900006d00006ce00843d18143100823d1412310084ad0081ad00068801013d00015000013800027801043d01025d0101ad0005d614423100d33300036e00068e00007414a25101a3330d21a12121a10002520c41a100036600d1b30c51a10cd1a10d11a10d94a10006d218443121a4312224310004a820143100045e00247300009200000000023000022000067201013d00015000027801043d0045a300463300034c00d63319a43100009e01a6330000000006ce0006ca00813d0011311011310006720003a800815d08115104113100047400823d14123101013d00015000013800027801023d14223100036e0006cc2021312022310005d60000000006ca00813d00113104113110113100843d00825d00823d00815d0006880006720003a80003aa0006940003ae0000000006ca00815d08115100813d0011310411311011310006880006720003a801015d2011512021510051730003aa00000000068801025d01015d00003e0006b60006c82422512421512021510001580003e6,
  0x1013d00015000013800027800002600e3330000000006ea0006720003a801013d00015000013800027800815d00823d08115114123100047400036e0005d600000001013d0006e00006e820213100000001013d0006e022213121213100013d00067200015000013800027801023d01015d0006e62162310006de20a15100051010113120113100045e0003520021730003ae00000a00815d0000000006e00006e41011312011310006e200000001013d22213121213100013d00067200813d22613100002400233300000001013d0006e022213121213100013d00067200045e00233300002400002800823d00533314123100000000013d0006da0006720003a801013d0001500001380002780061730003aa00000a00813d00815d1011310003ae00000000019c0001f00001ac00013d0006720101ad01013d2221310006dc10113100813d22613100001a00033a00000001013d22213121213100039010015110815100041611015100017314423100019c0001f00001ac00013d0006720003a800015000013801025d00059800813d00815d00823d0003ae20113108115114123100003601217300535300527314a25120a2510000840001a600008001e2730001060042730000000006720003a801013d00015000013801043d01025d0006880006ca00813d00815d00823d00843d1011310411310011310811511412311814310004740006ce0006d00006d60006d800019c0006d40001f00003900003ae2121310003a222213111015110015110815100003601217300009a0003ca01253300017314a25118443119a43114423100036c,
  0x67201023d01015d0007021562310006f022215121215120a15100025600217300000001013d0001500002780006da0006720003a800013800000a00e17300001a0000240000f200600701015d0007002221510002560006fc00000001013d0001500002780006720003a800013800000a00e17300001a0000b400023000022001088d01025d0101ad0006f00001d814a25101600500065600065a08015100a00700085300010200e85300e1b31ce8810005c200e0072121a10120070000000006f80006ea0006da0006720003a801013d00015000013800027801023d00023d0006fa00002400002c00003400004600007a0000c40000b400003e00006800008e00000a00001a00005a00e1730061732162312222310006fc22623100045a2012310000000006720101ad00233300033a0005b200000000023d0006f80006ea00067201023d00813d00815d00823d00825d00843d1011310811511412312012310006940053530051730053330052732162312222310000840000360000740000800006ae0123330000000006ea0006da0006720003a801013d0001500001380002780006f20061730006f600023d00000a00813d00815d00823d00825d00843d1011310006940000000002780006da01023d14223101013d0001500001380006f20063330006ea0006f400813d00815d00823d00825d00843d1011310006940006ec00015d0000000000240006f000015d00000001023d1422310006ea0006da01015d2022312021510006f000813d0006ec1011310000000006720003a801013d0001500001380002780006ee0005d600000c00e173,
  0x10113100823d00843d00815d00825d0006ea00071200069408115120115100070600517300000e00000000071000813d10113100823d00843d00815d00825d0006ea0007120006940006720003a80811510004741814311412310084ad0081ad0006fe01013d0001500001380006f80000f200600700023000022000027801043d01025d01023d0101ad0006ec0001d800019000025215623114a25100065608015109015100a0070001730001021442310c41a100036600d1b30c51a10cd1a10d11a10d94a10006d218443121a4312224310004a800009201247300000000071000813d1011310006720003a800815d08115100047400843d18143100823d1412310006fe0006f80006ea0002300002200006da01013d00015000013800027801043d01023d00015d00043d0006ec0001d800019015623100065608015109015100017314423118443100453300463300d53300d63300009c0000a000e53301a63319a4310000000006fe01013d0001500006720001380006f80000f20060070006ea0006da0003a801025d0101ad00070c00070e00015d0001ad0006f000025214a25100070a00a0070001020000000006da0006720003a801013d00015000013800027800000a0007080061730000000006720003a801013d00015000013800027800000c00e17300000001013d00015000013800027800e1b300001c0000000006fe01013d0001500006720001380006f80000f20060070006ea0006da01023d00000a0007040007060006f00007001562310000000006f800067201015d22215121215120a15100045e00217300000000000a0006da,
  0x1013d0001500001380006720104ad01043d01023d2422312562312662310022b300263300053424e4a125a43100012400043400000000028404513104543100823d0004b601043d0006720007222624310003a80004ac00000000067201023d0101ad0006da0007240007180003e600113100123100143100825d00072200070c00013d00015d0001ad00023d0002520005d60006f000070a1422311562311662310d21a100067e0000000006da00067201023d0101ad00028404113104143100823d00070c00072200013d00015d0001ad00023d0002520005d60006f000070a1422311562311662310d21a100067e00000000823d00070c0006720003a801013d00015000013800027801043d01023d01015d00002400002c00003e00006800008e00000a00027e00617300072022215121215120a1510005100021730002200002302262311662311a643122643100e33300e27300e53300e47300047e0005da00022811013100417300453300065608025119843100047300000000027801013d0001500001380006720003a800823d00000a00617300002400006800003e00027e00001a00070c0101ad00019c00071a00071c00071e0005b200025200070a00a1b30ce1a100000001023d0006e40005442162310001f00000000006720101ad2221a100033a00000000823d01023d01013d2262312261311662310006f00000000006720003a80101ad0006ea0006f80006fe00071000813d00815d00823d00825d00843d1011310811511412310004740007120006940007160005d600071400d3332121a10000740005bc00000000071000813d,
  0xf80161730164730004e40d21a10025a32661a10003420051732214a120925121943100147300000000023d00072800073800073a0004b600009400813d00843d0084ad0051310004340000000006720003a800000000023d00072800073400073600813d0081ad00823d00843d0084ad0051312052310004340004e20000a400009400011400009a01013d01023d00027800013800015022223101653300000000023d0007280004b600000a01013d01023d01043d0104ad0002780007260001380001502222311a24310e24a10000ea0061730004e42624a126243100043400000000023d0007280007320004b600008800000a00009600073001013d01023d01025d01043d0104ad0002780006720007260001380001500000ea00617320225121623120a25121a43120e4a10026530124b32264312264a100043400000000023d00072800813d0081ad00823d00843d0084ad1051310051310c51a12052310004340051b30004e20000a400009400011400004c00009a01013d0104ad00027800067200012c00013800015000055800012420e4a10124b300000000023d0007280004b600006e00007a00009601043d0104ad0006720007260004ac0000ea10513100072a20523100072e25a4312664312424310054330024b31854a124e4a10000000004b60007260000ea0006720104ad0101ad00005a00072818543100553300072c0004340054b325a4a12664a124e4a10c51a10025a32521a10000000004b601013d0001500001380006720002780104ad00009600002c00011400012c00043200012420e4a10124b30000000007260000ea,
  0x21a4310164730161730007521422312422512421510162730000f80007440000000004b60006720101ad00074e2661a100034a0000000004b60007260000ea0000ec00016600500501013d00015000013800073a0002780104ad01025d01023d0101ad01015d18e4a124e1a120e4a101647301617300074e1422312422512421510162730000f80007440000000004b60007260000ea0000ec00067201084d01015d0002d20000fc0051730003420004bc2661510000000004b60007260000ea0000ec00016600500501013d00015000013800073a00067200027801084d01043d01025d01023d0101ad01015d00023d00009600000a00008e0000680000b400074801617300074a1422311824312422512421510162730164730000f80007440000000002d20024b30000fc2661a12661510051730003420000000004b60007260000ea0000ec00016600067201084d01025d01023d00023d00009600008e0000680000b420225121623120a2510002d20024b30122730124730000fc2662510007440000002214a120d4a12194310014b30000000000ea0000ec00500500527300547316125119943118d4a10014b30000000004b601013d00015000013800073a00067200027801023d00023d00009600000a0001140001240007400124b320223100617324213100073e0000000104ad0101ad01013d0ce1a120e4a10004e40000000004b600023d00009600011401013d00015000013800012400073c0007260000ea0000ec00016600500500073a00067200027801025d01023d0101ad01015d00005a00000a00008e0124b3242251242151202231,
  0x73a0006720002780104ad01043d01025d00023d00009600000a00073c00075c00076000617325a43126643124243100075e0024b324e4a100000020225121a43120e4a12264310024b30000000004b60007260000ea0000ec00016600500501013d00015000013800073a0006720002780104ad01043d00009600001a00000a0000b40004ac25a4312664312424310005340024b320e4a10007400161730007522214a120d4a12194a10014b30000000004b601013d00015000013800073a0006720002780104ad01043d01025d00023d00009600000a00075800075a00617320225121a43120e4a12264a10024b300000000075800073c0004b60007260000ea0000ec00016600500501013d00015000013800073a0006720002780104ad01043d01025d01023d0101ad01015d00023d00009600005a00001a00000a0000aa00007a0004ac25a4a12664a124e4a10005340026a30025a30005381562312162312562512521a10000f80166330161730003420051732152512212512194310016330000000004b601013d00015000013800073a00027800023d00000a0007560061730004ac00075400000000073c0004b60007260007420007460000ea0000ec0001660006720104ad01043d01025d01023d00023d00009600008e00006820225121623120a25121a43120e4a10024b301227301247322625100074408925100900500000000073c0004b60007260007420007460000ea0000ec00016600500501013d00015000013800073a00027801043d01025d01023d01015d00023d00001a00000a00008e0000680000b400075000074c19a431,
  0x15000000a00617300019c0007260000ea0000ec00008e00002c0050050007721a24312621512621312622510165330164730003c60000000004b60007260000ea0000ec00500500073a0003aa00027801013d00013800015000000a00617300067200003800005a00001a00006800003e0000b400006200003400002c0000240004ac00055000076e2214312111310005e800117320915100077000055800000000027801013d00013800015000073a0061730007260000ea0006720005620003da0000000004b60007260000ea0000ec00016600500501015d0051730007520000f824215100000000023d1984311984a100073c00076400823d00825d00843d0084ad00884d0002840004a600076801013d01023d00013800015000073a00076622223100076a00000000023d00073c00076400825d00843d0084ad00823d00028400884d0004a60007680007260006720104ad01043d01025d01023d20225121623120a25121a43120e4a100024200043a0007460007440000920124730000000003e600008c0000940000640004a800074600074400000000825d00884d0004a60003e600823d0002840084ad00843d0007260003aa0000ec0003980051732214a12092512194310007460014730000a400011400009201647300000000073c00023d0004b600006800008e00000a01013d01023d01025d01043d0104ad00027800072600073a0001380001500000ea0000ec0001660007622222311622311a24310e24a10061730162730164730004e42624a12622512624310007460007440892510090050000000004b601013d000150000138,
  0x3aa00027801013d00013800015000000a00617301043d01015d00001a00008e0000b400077e1824312421512421310164730000f800076e0054730004ae18d4a10000000004b60007260000ea0000ec00016600500500073a0003aa00027801013d00013800015000000a00617300067200001a0000b400075200054a00d1332661310004b40091331111510000000004b60007260000ea01013d00015000013800073a00067200027801084d01043d01025d01023d0101ad01015d00023d00001a00000a0000b400007a00002c00076c0007640584a100443300019c0002200003c80061730003aa00077a26243125a4312664312424310004ac0004bc0003480026330002d200055800253300034a0004860003da2562510003fe00055a0004a62111310005de0000000004b600027801013d00013800015000023d00000a00073a00067201015d01023d01025d01043d0002200003c80061730007260000ea0000ec0104ad0101ad0000960007740007281854312054310007780005500007760055330c51a10c54a10004322661a124e1a125a4a11824310024b30000000004b600027801013d00013800015000023d00000a00073a00067201015d01023d01025d01043d0002200003c80061730007260000ea0000241622312621312622310163331051311452310053330000000004b600027801013d00013800015000000a00073a0061730007260000ea0000ec00067201043d00001a0005500055330051b30004320005581824310000000004b600073a00067201013d01015d01023d01025d01043d0002200003c80003aa000278000138,
  0x2092510012730000001612511552311492510012730000000892510090050000000004b600027801013d00013800015000023d00000a00073a00617300077c00072601025d01023d00006800078400078000078e1422312422510162732212512152512092510012730000000007820d84a10007800004b60007260000ea0000ec00500500073a0003aa00027801013d00013800015000000a00617300067200001a00055800078c00054a00d1332661310004b40091331111510000000004b60007260000ea0000ec0050050000f400011e01013d00015000013800067200027801025d0101ad01015d00078600078a00034800034a00060e00062a0041b300046a1185a100053a0000000000ea0000ec0050052661a126625100062a0005e62212512092510041b300117300046a21113100000024a1512661510024730000000004b60007260000ea0000ec0006720101ad01015d0004bc2661a126615100034200000000023d0004b600073a0003aa00027801013d00013800015000000a0061730007260000ea0000ec0006720104ad01025d01023d0101ad01015d00009600005a00001a0000680000b40000aa25a4a12664a124e4a10026a30005380024b30025a31562312562512562312421312521a101627300034200076e2212312152512092510012730000000004b600027801013d00013800015000000a00073a0061730007260006720104ad01025d00009600008e0007802214a120d4a12194a10014b30001140004e40007400164730da4a100043a0014732422512092510000000004b60007260000ea0000ec00016600500500073a,
  0x2840000ea0007940004a600527322123121523120925100127300000000077c0004b60007260000ea01013d00015000013800073a00027801025d01023d00023d00001a00000a00006800003e00002400617300079600079e0007a01622312622312622510163530162730163332052311452310052730053330a12510892510952511051a11051310013532421311111510004a00000000004b600027801013d00013800015000023d00000a00073a00617300079e0007260000ea0006720104ad01023d0101ad00001a00006e00002c00002400079c2052312422312562312662310006b200055800034a0022b32521310003fe1051a100062a0005e618e4a124e4a10006480165331854a100d5330000000004b600067201023d01013d00023d0000240002840451312422310006b22521310000000004b600027801013d00013800015000000a00073a0061730007260000ea0006720104ad01043d0101ad00009600005a00002c00079a25a4a12664a124e4a10024b30025a318243124243100012c2521a10004e20000000004b600027801013d00013800015000000a00073a0061730007260000ea01043d00002c0c54a11854a100079818243124213100012c1051310055330000000004b600027801013d00013800015000000a00073a0061730007260000ea0006720101ad00001a0005580051b31051a12661a100034a0000000004b600027801013d00013800015000023d00000a00073a0061730007260000ea0000ec01025d01023d000068005005000166000790162231262231262251016273000792000794005273221231215231,
  0x23d00006400008001013d01023d00073a00013800015016223101627300000000825d0003e600823d00028400843d0081ad00813d00023d0007b02052311452311051310c51a11854310004e20053330051b30055a300002a0004ce00004c0004ec01023d00027814223100055800000000825d0003e600823d00023d0007ae2012310000ec0007a800039800006400008000064401013d01023d01025d00073a00013800015001627314223115623114a25100024200000000825d00884d0004a60003e600823d00028400843d0081ad00813d0007ac00002a00000600054e00058210113100000000825d0003e600823d00028400072600073a0003aa0000ec00517300039800000000023d0004b600003e00006800001a01013d01015d0101ad01023d01025d00067200072600073a0001380001500000ea00077c0000f400011e0007a220225121623122223120a2510000f200024200227300600722623122625100a0070002840001020007a600070c00070a0007a82052311452310005b60052731051a11051310a12510892510952512261a10006e40005b20002520123532261510013531111510000000002840000ea0000ec0001660007940007920052732212312152312092510012730000000004b601023d22223100067221623101025d20225100023d00006820a2510022732262310002842262510002420007260000ea0000ec01084d0101ad01015d01013d00005a00001a00000a00003e0000b400008200007a00006e00004600002c0002d22661a12661512661310003420005980007a42052310005b00005c00005c8000000,
  0x617300423300023000011e0584a10007c60007ca0e24a100038a00056a00000000023d0007c60004b600027801013d00013800015000073a00000a00617300001a00006800006e0000240007260006720104ad01023d0004ac2111312211310007c80163330013332152312422312562312662310005580022b30011b324e4a120d4a10000000007260006720002780104ad01025d01023d14223115623114a2510005580022730011b32664a120d4a10000000004b600027801013d00013800015000073a00000a0061730003aa00001a0000b40007260000ea0000ec0001660050050104ad0007c42621310e24a10003d200038a0003da0051730000f80000000004b60007260000ea0000ec00500500073a0004ac00055000076e00000015423115425100023d0007aa00813d0081ad00823d00825d00843d00884d0002840003e60007b80007c02052311452311051310c51a11854310004e20053330051b30054b300563300009a00002a00007400004c0000a400009e01023d01043d00067220223121623122223100042a0005f80123330126330003fe00058c21a43100064800000000028400023d0007be0000640007bc0007a820123100000001023d0007ba2222310000000003e600002a00000600054e00058210113100000000023d01023d01025d00067200072620223121623120a2510007a800024200000000825d0003e600823d00028400843d0081ad00813d00023d0007b20007b62052311452311051310004e200533300002a0004ce01023d1622310000000007b20007b400825d00823d00023d0007ae0007a8201231000000,
  0x14925115525100927300000000067201025d24a25125625126625124225100227300000022125121525120925100127300000001013d00015000013800073a00067201025d01023d01627314223115623114a2510002420000000004b600027801013d00013800015000073a00000a0061730003aa00001a0000680007260000ea0000ec0001660050050007d20007d40942510042730007d80007920051730007d62421312621310091331111511111a10004a000000000067201025d24a25125625126625100a27324225100000000027801013d00013800015000073a0061730007260000ea0000ec00500500067201015d0003d211113100057e0001d82621511091511211510011730000000007260000ea0000ec00016600500501013d00015000013800073a01025d2622511622510007920162730052731612511492511552510012730000000004b600027801013d00013800015000073a00000a0061730003aa00001a0000680000b40007260000ea0000ec00016600500501025d01023d01015d0007d01422312422512421512421312422310007ce01627300079200076e0942510052731091510042731552310092730000000004b600027801013d00013800015000073a00000a0061730003aa00001a0000b40007260000ea0000ec00016600500500075200077e0004ac0000000007260000ea0000ec00016600500501013d00015000013800073a01025d01023d1422312422512422310162730007920007940052730000000004b601013d00015000013800073a0007260002780104ad0007c200023d0007aa00000a0003aa014251,
  0x73a00027800003e01025d0007ec16225101635300015000000a00617326225100425300001a00008e0007260000ea0006720104ad0101ad0007ee2661312521312621310051331051a124e1a12621a10004a000a1b311115110915100046a0005c20041b30801510d84a11211511a24a12624a10013530164731854a10952510054730000000000240004b600027801013d00015000013801025d0007ec16225101633300073a00003e01635300000a0061732622510007aa0003aa00007a0007260000ea0006720104ad01023d01015d1051310051730053330007920892510a12510952511452310004a400135325623126623119843109115100463325215100068600a63300067e0da4a10005da00038a0003da0000000004b600027801013d00013800015000073a00000a00617300001a00067201023d0101ad00079c0002840451a124223126623100034a0000000004b60007260000ea0000ec00073a00067200027801015d0007c20050050001660007cc0142310542310007e800013d00015d00025d09425100045200070c00000c00057c00057e0000f81111510004740000000004b601013d00015000013800073a00072600067200027801025d01023d00006800000a0061730007da0007e20007e40942510042730007d80007e601e27315623114a25101a2731422310000000000ea0000ec00016600079200500500d27314925115525100927300000001013d00015000013800073a00072601025d2622511622510007de0162730000000007260000ea0000ec0001660050050007dc0007e00007920007de09425100427300d273,
  0x34a0000000007aa0542310007c20142310042530007fa0007ea0007f40004b600027801013d00013800015000073a00000a0061730000240007260000ea01023d0007fc1422312421312422310163331051312051311452310005da00d3330000000007aa0542310007c20142310042530007fa0004b600027801013d00013800015000073a00000a00617300001a0007ea0007260000ea0006720101ad0007f80004ac26613100054a00034a00d1331051a10000000006560003f60801710901710001530000000007c20007ea0007aa0142310542310007f42051310004b600027801013d00013800015000073a00000a00617300078600001a0006720005580000680007e020925121525122125100003e0000240007260000ea01025d01023d0101ad01015d0005da1143310007f614523125623126623100067e00034800227300034a25215114a25100060e00062a0163530002520013532111510000000007260000ea01013d0001500001380006720002780104ad01025d01023d0101ad00d33300036e0005bc15623114a2510d21a12521a100227300060e2664a10041b32054a10d84a10000000004b600027801013d00013800015000073a00000a00617300005a00001a0006720104ad01023d0101ad0007ec0007f20002840451310451a10454a100072824223126623125213126213124e1a12621a12624a125a4a100a1b30004dc00a5a30000000004b600027801013d00013800015000073a00000a00617300002c0007260000ea01043d0007f01824312424312421310165331854311051310055330000000004b601013d000138,
  0x101ad2661a100034a0000000000ea00062a0005e60005e00000000004b600027801013d00013800015000073a00000a0061730000240007260000ea01023d00080c1422312421312422310163331051311452310053330000000004b600027801013d00013800015000073a00000a00617300001a0006720101ad0007980c51a12661a100034a0000000004b600027801013d00013800015000073a00000a00617300009600001a00007a00006e0000240007260000ea0000ec00067201023d00023000011e0584a10004ac00055000072a2051310003fe1452310053330004ce1422311562310123330000000004b600027801013d00013800015000073a00000a00617300001a00003e00004600002c0007ea00072600067201025d01023d0007c20007aa0142310542310042530007f40007fa00080026225116225122125121525120925101635300135300080600028404513124223125623126623125213126213100067e0005da0000000004b60007260000ea00073a00027801043d01015d01013d0008041824312424312421512421311854312054311111510911512111512051310004780000000004b601025d1622510007260000ea00073a01013d00080226213100d1331051a11111510004a00000000004b60007260000ea01013d00015000013800067200027801023d0101ad01015d1051312051310005da00036e14523125623126623100067e2521512521a10006922111510801510000000004b600027801013d00013800015000073a00000a00617300001a0007ea00067201023d0101ad0007fe0002840451a1242231266231,
  0xea00067201023d0101ad1051a11051312661a12521a124e1a12621a10004a026213100a1b31111511091510005e000046a00067e00435315623125623101627300033014523109525100d2730000000004b600006800027801013d00013800015000073a00000a0061730007d80003aa00007a00002c0000240007260000ea00067201043d01023d0051730007920004a419843100463300081e01633300533314523125623126623100a63319a43125a43101653318543100553300000001013d0001500006720001380000f20060070007260000ea00073a00027801025d01023d0101ad15623114a25100a00700a2730001022661a100038a0c51a10051b30000000004b600073a00423300011e0584a10007360000000004b600027801013d00013800015000073a00000a00617300001a00067201023d0101ad0008180002840451a124223126623100034a0000000004b600027801013d00013800015000073a00000a00617300007a0007260000ea01043d01023d00080a00423300080e00081614223118243124243124223101663318543120543114523100d63319843100463300000000080e00080a0004b600027801013d00013800015000073a00000a0061730003aa00001a00006800003e0000240007260000ea0006720005580008120008141051a10004ac00d13300054a0000000004b600027801013d00013800015000073a0061730007e00007260000ea00067201025d01023d01015d00078620513100062a0005e600081000046a0005c20041730007f600057c00041e14523115623114a251266231002273000000000672,
  0x67200027801023d0101ad0007c200000a00001a00617300080801425109425100081a00081c0008300002840451310451a124223125623126623125213126213124e1a12621a100067e00a1b30005e00000000007c20007ea00080801425109425100081a00081c0542310004b600027801013d00013800015000073a00000a00617300007a0007260000ea01043d01023d00082e14223118243124243124223101663318543114523100d6330056330046332054311984310000000008080942510007c20142510007ea00081a00081c0542310042730004b600027801013d00013800015000073a00000a00617300001a00006800003e00082200082000082c26213120513100000000003e00006800000a00001a0142510942510542310042730008220004b601013d0001500006720001380000f200600700027800073a0061730007d800007a00002c0000240007260000ea01043d01025d01023d0101ad00082a15623114a25100a00700a2730001021662312661a100038a0004662051a100046a00417300041200000005423109425101425100027801013d00013800015000073a0061730007260000ea00067201015d01633300082400082811433100d33300417300435314925115525100057c0004740003300911510000000006720101ad0008262521a124e1a12621a100a1b30005e00000000007260000ea0c51a12051a10008100005e00005f80000000007260000ea01023d0101ad2661a12662310c51a12051a114523100d3330008100005e00005f80000000004b600027801013d00013800015000073a0061730007d8000726,
  0xea0000ec00016600500520a2512162510002420022732262510007920007de00527316125114925115525100127300000000006800083c0004b601025d01023d0007c20008442222312222510142310542310942510042730007d800084000000000006800083c0004b600072600067201025d01023d0007c20007e000083e0942510008420142510000000004b60000680007e000084000001a00081200008e00002c0000240007260000ea0000ec00500500073a0006720104ad01043d01023d01015d01013d00427300023000011e0001f00584a10003ca21213121a4310004ac21623120e4a101233300078800043a0025330003420121b32664a126643100074600553300533300010a1a143115525100133300000001013d00015000013800073a00072600067201025d01023d0007e601e27315623114a25101a2730000000000ea0000ec00016600079200500520a2512162510002420022730007de2662310052730007940000000004b60006720104ad01023d0101ad0007c20007ea00083200013d00015d0001ad00025d00043d0004ad0002200002300942511984310d84a10004520046330044b300070c00007c00083400001c00083a0002840451a10454a124223126623124e1a10003500000000007260000ea01013d00015000013801043d01023d00083814223118243124243124223101663318543114523100d6330000000006720101ad0008362661a12521a124e1a100a1b30000000007260000ea1051a10c51a10005e60005f800000000023000022000046a0041b30000000007ea0004b601013d00015000013800073a,
  0x9115100935300000000001a00006800085200083c0004b60007260000ea00067201025d01013d0007c20007aa20a2512162512222510142310542310022730008120042532661310451a11051a10007fa0008540003cc2051310005ae0000000004b600001a01025d2222510008120451a10007260000ea0006721051a100059801023d20a2510000682162510022732662311452310008360007aa00002401015d00046a0005da0002520007f621215100046e0000000004b60007260000ea0000ec00073a00067200027801015d00500500016600085000013d00015d00025d09425100045200070c00000c00057c00057e0000f81111510004740000000004b60007260000ea0000ec00500500083c00073a00027801025d01023d01015d01013d00002400002c00004600003e00006800000a00084e14223100027e2022312022512021512021310142310542310942510001680004520005ca2421510001da00033e00000000083c0004b601025d01015d01013d00084600070c00084c22225122215122213109425100045200000000084600001a00006800007a00002c0000240004b60007260000ea0000ec00500500083c0006720104ad01043d01025d01023d01013d0007c200084801425109425100084a00427300023000011e0001f00584a10003ca21213121a43121623120e4a101233300043a0025330126330006e40121b32262312264312264a10007460005a412113111113100153300133319943115523100563300000001013d00015000013800073a00067201025d01023d00084000e27315623114a251166251002273000000,
  0x101ad01015d00023000045200427300417321215120a15100e27300a00715623101600500010201200700070a00e00700046a20e1a10000000004b600083c00085200002400002c00004600003e00006800000a0008620008600007260000ea00067201025d0007aa20a2512162512222510542310022730008640006e41051312051310005b60004860000000004b600083c00085200002400002c00004600003e00006800000a0008620008600101ad00073a01013d0001500006720001380000f200600701025d20a25100a00700010200070a0007aa05423101423121625100070c0002780104ad01015d0007000005da21215100e3331143310160050041b30120070d84a100e00720e4a10000000007260000ea00073a01043d01025d01015d01013d00027e20225120243120215120213100048610513109425100048200045200047400000000005a00001a00085200083c0004b60006720104ad01023d0101ad01013d0007c200085601425109425100085e0002840451310451a10454a100072826623125213100085a24e1a10008122624a125a4a100071c00a1b30004dc00a5a300000000001a0004b60104ad0101ad01013d00083800085c2224a12221312221a10d84a10008340000000004b600001a00083800005a00000a00006800003e0000b400007a00006e00002c0007260000ea0006720007e00008121051a100059800085800085a0003cc2051310005ae00000001013d26613100071e0000000007260000ea00073a00067201015d00023000046a0005c200417300415300435300041000057c0004740001a6089251095251,
  0x884d0004a600047401013d0001500001380006720002780104ad0101ad0007ac0003aa0008780004520003b000004c0161b30005580e21a10e24a10001ac0584a100000000825d00884d0004a60003e60000ec00039800823d00028400815d0005de21115100000000825d00884d0004a600072600067201025d0003e600823d00028400087420a2512162512222510002420007de00079400527300000000825d00884d0004a60007260007ac0007de0000800007dc0007e40000000007c20004b601013d01023d01043d0007260001380001500000ea00085200086e00013d00015d0001ad00025d00043d0004ad0002200002300942511984310d84a10004520046330044b300083400070c00001c00087014223118243124243124223100036204543118543114523100d6330000000006720104ad01023d0101ad0008380002840451a10454a126623124e1a100035000000000085200083c0004b60007c200002400002c00004600003e00006800000a00086200086000086601425109425100086c0002840451310454310007220000000004b601013d0000680001500006720001380000f200600700086822213121213100001a00002c0007260000ea0104ad01043d01023d00086a00011e0001f00584a121a43121623120e4a10025330006e40121b31051312051310005a40000000004b601013d0000680001500006720001380000f20060070008682221312121310000240007260000ea00073a01023d00427300e2731562310023330006e41051312051310005c00000000004b600070c01013d00015000013800073a00027801023d,
  0x22000088a00425300000000825d0003e60007260000ec00039800067201013d0003b60000360002360000000006720101ad01015d0002200002300042330007fa0005da00d3330000740005bc2121a121215100025200000000087200823d14523100825d0003e60007260000ec00039800067200027801025d00028400813d0007c20007b80142310542310042530007fa0008860005da0003b020513100004c0053330005580004ce16225100000000087200823d0002840081ad0008361452310c51a100825d0003e60007260000ec00039801013d0001500001380006720002780101ad0084ad11433100d3330041b30000740005bc0d84a10d21a12054a100038a0051b300000000087200825d0003e60007260000ec00039800073a01015d01013d00823d00028400884d0004a600047400087e00088009425100088220215120213100045200000001043d18243101023d14223100825d0003e600823d0002840007260000ec00039800073a00884d0004a600047401013d00015000013800027800813d0007ac0003aa0004ce00043200087800045221113122113100117300153300133300057021523100000001025d20225100087400000000087200825d00884d0004a60003e60007260000ec00039800073a0006720104ad01043d01013d00823d0002840084ad00843d0007c200087601425109425100087a00087c00427300023000011e0584a10003b622213121a43120e4a100003600023600043a0003380007460004640000000007260008400007e600006c00000000825d0003e600823d0002840007260000ec00039800073a,
  0x20543105423119843100463300000000088400089001425100087200843d18543100823d14523100825d0003e60007260000ec00039801013d00015000013800073a0006720002780104ad01023d0101ad0002840084ad0081ad00815d00813d0007c20008360008940008a00003b622213120513100034600003600088c0004640003380000000c51a100023000423300089c00089e00000000089a2224a12221a10d84a10008340000002051a12054a10008340d84a10000000056330051b300009e00089820e1a12121a10004600000000005e000083400036e0d84a115623121a4a101263300000000023000825d0003e60000ec00039800823d0002840081ad00813d0004520041730005e400046a00000001013d0001500006720001380000f200600700087200823d14523100825d0003e60007260000ec00039800073a00027801025d0101ad00028400813d0008920003b020513100004c0161b30053330001020004ce00a00714a25100000000087200823d0002840081ad00083600089001425100825d0003e60007260000ec00039801013d0001500001380006720002780101ad0007c20002300042330008860008100005e000004c0161b30e21a100055800000000087200823d14523100825d0003e60007260000ec00039801013d00015000013800027801025d01023d00028400813d0007c200088e14223120225100036e0004ce0007b80053330142310542312051310042530007fa0005da00000000087200823d14523100825d0003e60007260000ec00039801025d0002840081ad0007c200083600088820a25122225100088c,
  0x942510008b60008b82021512021310004520000000007260006720104ad01043d01013d0003e600087c00427300023000011e0584a121213122213121a4310003ca20e4a100043a0004600007460051b300010a0d94a10e14a10015330000000008720008ae0008b409425101425100825d0003e600823d0002840007260000ec00039800073a00884d0004a600047401013d0001500001380008a601023d00813d0007c20003aa0007ae00087a0008781422310004520062730004ce21113122113100006c0013330008aa21523100427305423100000000072600067201025d0008b020a2512162512222510008b220225100024200000000825d00884d0004a60003e600823d0002840008a800079400527300000001013d00015000013800073a01025d00825d0007ae0008a80000800007dc01627316225100000000087200825d0003e600823d0002840084ad00843d0081ad00813d00001600002a0000580000940008ac1051310c51a100063e00d1b300000000006400009400087200823d00028400884d0084ad00843d00825d0081ad00813d0007c20007bc0008a80142510942510008aa00427300023000011e0584a120113100074600000000825d00884d0004a60003e600823d0002840007e600d2731412310000000007de20125100000000087200825d0003e600823d00028400843d0081ad0007c201013d01023d01043d0002780001380001500008841452311854310008900142510008a214223118243100036c0008a40004e200009a00043200012020243100023019843100463300000000087200843d00823d0007c2205231,
  0x1025d0008c822225100084800000000000a00006801013d00015000013800073a0002780061730008c60007e40007dc0007e00008a800000000027801013d00013800015000000a00073a0061730000680007d00007d40000000007c200087200813d00815d0081ad00823d00825d0002840003e60008c000013d00015d0001ad00025d00043d0004ad0002200002300942511984310d84a10004520046330008340008c200001800000800033600033e0005e600000000825d0003e600823d00028400884d00843d0081ad01013d01023d01043d00072600073a0001380001500000ec0003980004740004a614523118543100083600d63314223118243100036200000000087200825d0003e600823d00028400843d0007c20008ae01013d01023d01043d0001380001500008ba1452311854310008900142510008bc0008be14223118243120223120243100036c05423119843100463300000000843d18543100823d14523100825d0003e60007260000ec00039801013d00015000013800073a0006720002780104ad01023d0101ad0002840084ad0081ad00815d00813d0008360008a00003b62221312051310003460000360004640053530000420000000008ae0008ba00089001425100087200843d18543100823d14523100825d0003e60007260000ec00039801013d00015000013801043d01023d0002840008941422311824310004ce00036c0053330008a400000000087200825d0003e60008ae0007260000ec00039800073a01015d01013d00823d00028400884d0084ad00843d0081ad00813d0007c20004a60004740008b4014251,
  0xea0000ec00500512113111113100133300153315523119943100563300000000001a00006800007a00002c00002400072600067201043d01023d01013d0008d600427300023000011e0001f021213122213100085a21a4310003ca2162310123330007e00007860126330025332664310008d82111312211312194310015330000000000ea0000ec0050050055330053331994311a143115525100163300000000087c0007d80000000008cc09425101425115425100000a01013d00015000013800073a0007260002780008c40061730007e800023000011e0001f00008ce0008d22621312111312211310005680000000007260000ea0000ec00500500027801013d00013800015000000a00073a00617300023000011e0008d00008ce0001f00003aa00005000003800005a00001a00006800003e0000b400006200003400002c00002400016600067201084d01025d0007e00008120002d20005580004ac0007ca00079200062a0005620007702111312211310444a104c4a10501a10161e30005de0011b30011730004330cd1a11c984100056600d1e314a2510001e30006580048530005640003600168531de8410000000007260000ea0000ec00073a01013d0003d200055026213100000000027801013d00013800015000000a00073a0061730003aa00002c0007260000ea0000ec00016600500501015d0007d02621310003d20051730000f800049026215100000000006800007a01013d00015000013800073a01043d01025d01023d0008ca1422311824312022510162730066330007ce0008a8242251000000000068000726000672,
  0x47400843d00813d01013d0001500001380002780003aa0007ae00088200043200087800627300045200006c0008ea0008aa00011e0042730000000007260000ea0000ec00016600815d0000f800039800843d00825d00813d00500500073a00067201043d01023d01013d00087c00427300023000011e0001f00008e80003b622213121a4310003ca2162310000360008ea0004640055330000421994311a143100535315525100163300009e0126330000002111312211312194310015330000000007260000ea0000ec00039800823d00813d00067200027801023d0007ae0003b021113122113121523100004c0005580013331622310004ce0000000007260000ea0000ec00500500073a00067200027801023d01015d01013d00002400002c00004600003e00006800000a0008cc0942510008e214223100027e0008e42022312021512021310006f00005ca00045211113100057e00000000000a00002400003e00073a0000680008e200027e01043d18243101023d1422310008cc01425115425101013d0001500001380007260002780061730007e80004ce0004320004ca24243124223100023000011e0008e00000000008cc09425101425115425100006800007a00002c00002401013d00015000013800072600067201043d01023d0000f20060070008d40008da00086821213122213100084a00427300011e0001f021a4310003ca2162310126330025330006e40123332262312264310008e00000000008de2111312211312194310015330000000000ea0000ec0050050008dc0055330053331994311a1431155231001633000000,
  0x8f01051310007260000ea0004860002300002200008f600027801013d00013800015000000a00073a0061730003aa00006800003e0000b400067201084d01023d01015d00080e0051730008f809425100427300081e0007d80004ce01635308925109525100533314523125623126623100a2731ca84124a84124a15101685309d8410911510004180098530093530001b200013e00035800085300000000073a0003aa0007260000ea10513100048600517300080e00023000022000423300027801013d00013800015000000a00617300003e00002400067201025d01023d01015d0042532622511622510a12510007fa0892510952510004ce0163530005da00135300533309115114523125215126615125623100a33300000000027801013d00013800015000000a00073a00617300001a00003e00007a0008f00007260000ea00067201043d01025d01023d15423115425100079e0008f40007ec0008f22622511622512622310007b41051a11051310163531452310004a00052731111511091510a12510952510013530000002052312562312662312622310026330007a025a43120543100000000027801013d00013800015000000a00073a00617300079e0007260000ea01025d01023d0007ec1622512622310004ce1452310053330000000007260000ea0000ec00073a01015d01013d0050050001660008e600815d0003980008b40000f81542510142510942510004740008ec0008ee20215120213100045200000001043d0008ec18243101023d1422310007260000ea0000ec00500500039800073a00016600815d0000f8,
  0x1084d01025d01023d0101ad0042530006560007fa0005da11433100067e15623125625125623101635300028400083800d1330041b31051a124e1a10008122621a10004a00002880001420cc1a10c41a11111511091511211510001e300049e00135300a1e301685321525109525124a8410001be0000000002300002200008f600423300027801013d00013800015000000a00073a0061730003aa00005a00001a00006800003e00007a00006e00004600002c0000240008f00007260000ea00067201025d01023d01015d0008c40004861051310008380008fa00090009425100082c0007e00008120c51a10008262051a11143310008340005c20001420cc1a10c41a10041730005a300057c00041e0008fc15623114a2511452310022732662310000000007260000ea00048600023000022000423300027801013d00013800015000073a00617301025d0008c40042530007fa0005da1143310008fe0008062622511622512212512152512092510163530013530000000007260000ea0004860008380002200002300041b30042330042530007fa0005da01013d00013800073a00067200027801025d01023d01015d0007e00008122212512152512092510c51a12051a10005c20001420002520cc1a10c41a10005a30008fc14523125623126623100233300227325215114a2512111510163530013530000001051310007260000ea00048600023000022001013d0001500001380006720002780104ad01043d01025d01023d0101ad00036e00d33315623114a2510005bc0022730d21a12664a12664311854a100040800d5a318e4a10165a3,
  0xa01013d00015000013800073a00072600067200027800617300090800090e00054a2621310004ac00000000090800027801013d00013800015000000a00073a0061730003aa0006720000f200600700002c0008f00007260000ea01015d00048610513120513100080e00517300090a01425100090c00011e0004a40000f800049026215100000001013d0001500006720001380000f200600700090800090a09425101425100073a0003aa0007260000ea0008f010513100048620513100517300080e0008f600027800000a00617300006800003e0000b401084d01023d01015d0041330042731143510007d800081e0892510952510004ce00533314523125623126623100a2731ca84124a84124a15109d8410004180003f80001b200013e00035800085300000000073a0003aa0007260000ea0008f010513100048620513100517300080e00001a0003fe00027801013d00013800015000000a00617300003e00067201025d0101ad01015d0008f22622511622510a125105423108925109525101635300135309115124a15126215100a0070001ac00010200058a0003da0000000008f600027801013d00013800015000000a00073a00617300005000001a00006800003e0000b40000da0008f00007260000ea00067201023d0101ad00022000023000423300090226613125213100090409425100427300090624e1a10008122621a100a1b30005e000067e25623100028400d1330008220000000451a11051a100d13300000000027801013d00013800015000073a0061732521312661310002300002200042330007260000ea000672,
  0x11e0005a421a4310025330000000008f01051310007260000ea00048600091c00091001025d00092022225100091e00000000023000022015425109425100086a00000000070c0007260000ea00067200059800001a0005b200023001013d0001500001380000f200600700000a00003e00073a01025d0101ad01015d20a25121625100a0070021730123530001022262510005b600070a22125121525120925100025200135322615121115100000000091000001a00000a00002c0008f000067201043d01025d01023d01015d01013d00091800091a0003c800085a00000001013d26613100071c2521310007260000ea00015000013800067201043d01025d01023d0101ad01015d00022000023000090624e1a100081200a1b32222312222512224312221510005c21542310005e009425100064818043100045200067e00a53300463300041425623119a43125a43100028414523100036c18543100000000091000001a0008f00007260000ea00067201013d0004861051310009162221312051310008120005ae0005540000000007260000ea0004860009100006720008f010513100059800001a00083800005a00000a00006800003e0000b400007a00006e00002c01025d01023d0002200002300009142222312222511542310942510008580042730007d80000000002200007260000ea0004860009100008f000091215425109425100085c0000000002300002200008f000001a0007260000ea00048600083810513100091000006800067201025d01023d0007a620a25121625115423100227300085c26623100088a145231000000,
  0x2054312051a100064800046a0005c21805310041730043530046330004260000000002300002200007260000ea00092e00813d0004860081ad0008f000083600843d18543100823d1452310c51a10000ec0003980084ad01013d00015000013800067200027801043d01023d0101ad0007b81542310042530007fa0005da00d33300036e0000741562310005bc0d21a100038a00062a0051b30005c220543100050418043100d5a300463300005e0165a300d63319a43100009e01a6330000000008f00007260000ea01013d00015000013800073a00027801043d01023d0008c400002400002c00004600003e00006800000a00092c14223118243100086200027e0063330004320004ca00048610513124243124223118543114523100553300048000d63300036e20513120543120523100047e00022000023015423100463300433318043111013100053300000000005000001a0000680008f000067201043d01025d01023d01015d01013d00091000091c00092400092a0003c800071e22613100000001013d0001500006720001380000f20060070007260000ea01025d00090600092822225100092600000000022015425109425100086800000000023000022000070c01013d0001500006720001380000f200600700073a00027801025d0101ad20a25121625100a0070022730001022261a100070a00e1e300046a0008340001420041730cc1a10c41a10006560001e300000000091c00091000002c0008f00007260000ea00067201043d01025d01023d01015d01013d0004861051310009220003c82121312221312051310005b00005ae,
  0x9320051b30053330052b30055a300005e0009422224312221a100064800046a0005c21805310043530046330004260000000000720000740002300002200007260000ea01013d0001500001380006720002780104ad01023d0101ad0009400005e00008340001420c41a100036e0005bc0cc1a11562310d21a10122b300040600000020e1a12121a100046000000001263301233319a4310da4a121a4a12121a101e5a30004dc0000000007260000ea00092e00813d0004860081ad0008f000083600093800843d18543100823d1452310c51a10000ec00039800067201043d01025d0101ad21625122225100093a1542312052310051b30053330004e20054b300563300004c00007400009a0000a400042a00009e01263301233321a4312121a10006480000000002200007260000ea00088a0042530000000008f000092e00843d18543100823d1452310007260000ea00813d0004860000ec00039801013d00015000013800027801043d01023d0008c40009361422311824310004ce00036e00043200036c00533300d53320513120543120523100022000023000047e1542310046330043331804311101310005330000000008f000092e00823d1452310081ad0c51a10007260000ea00813d0004860000ec00039801013d0001500001380006720000f20060070009342051312052310009301542310942510009320000000007260000ea01013d00015000013800073a00027801025d0101ad0051b300533300001e0161b30004ce00010214a25100a0070000000002300002200007260000ea00813d0004860081ad00083600843d000672,
  0x1da00070c00068600033e00000c0000ea00015000013800067201025d01023d0101ad00023d0001ad00094e2661a12521a10004b20004140005e000036e00000000072601013d00027800094c00015d00013d00025d09425100045200073a0001da00070c00068600033e00023d15423100023000022000427300006a0000ea00015000013800067200043d0001ad0c51a10008360008260004fe00046a0005c200083400064800002600d33300036e00005c0c02b118043100002e0005bc2052b100463300042400007c1662b10008fc0000000009480004b600001600002a00005800009400006400813d0081ad00823d00825d00843d0084ad00884d0002840003e600094a0007bc0008aa0008a815425101425109425100427300023000011e2011310008ea0000001051310c51a100063e00d1b30000000008c401013d01023d01025d01043d0002780007260001380001500000ea0000ec0008f000092e00813d00823d00843d00039800048614523118543100093800094614223118243120225120223120213100036e15425101425105423100047e00433311013110013100053300048000d5330000300000000009380008f000092e00823d1452310007260000ea00813d0004860000ec00039800815d00073a00067201013d0009440003b62221312051310003460000360004640053530000420000000007260000ea00092e00813d0004860081ad0008f000083600093800843d18543100823d1452310c51a10000ec00039801013d00015000013800067200027801043d0101ad00022000023000093c154251094251004233000896,
  0x23000022000427300006a0007d800015000013800067201084d0104ad01043d01023d00043d0001ad0008360005e00005c200064800002600036e18043100002e0005bc15623100463300042400007c2664a12664312668411854a100058200563301653301a63319a43100000000072601013d00027800094c00015d00013d00025d09425100045200073a0001da00070c00068600033e00067201023d0101ad00023d0001ad0009540009581452312562312662310009522521a100067e0005e000082800001c00000000094c00015d00013d00025d09425100045200000c00070c0007260000ea01013d00015000013800067200027801025d01023d0101ad00023d0001ad0009562661a12521a100041400036e0005e000082800001c00000000094c00015d00013d00025d09425100045200070c0007260000ea01013d0001500001380006720002780104ad01043d01023d00023d15423100023000022000043d0001ad0008360008260005c200064800002600d33300036e18043100002e0005bc15623100463300042400007c2664a11854a100d53300d63301653301a63319a43100000000072601013d00027800094c00015d00013d00025d09425100045200073a0001da00070c00068600033e00067201023d0101ad00023d0001ad0009501452312562312662310009522521a10004b200067e0005e000000000094c00015d00013d00025d09425100045200070c01023d26623125623100067200023d0001ad0008360008260005c200067e00042400000000072601013d00027800094c00015d00013d00025d09425100045200073a,
  0x15623114a2510001a600a2730d21a12521a12121b12664a12662310c51a100040c1854a114523100d5a32222b100d63300d33300093e00000000094c00015d00013d00025d09425100045200070c00068601013d00027800073a0001da0007260000ea00015000013801043d01023d00023d1542310002300002200004ad14223118243124243124213124223104543118543100033e14523100036e00036c00433311435100014000002e00048000000000094c00015d00013d00025d09425100045200070c00067201023d0101ad01013d00023d0001ad0009620002840451310451a125623126623125213124e1a100067e0005e000001c00a1b300000000094c00015d00013d00025d09425100045200070c00068600023d15423100023000022000427300006a0007d800000c0007260000ea01013d00015000013800067201043d01025d01023d00043d0001ad00095e00046a0005c200064800435318043100002e00004000463300096026613125213100d1330004140001a600a53311115100034419a43125a43100036c18543100000000094c00023d15423100025d09425100013d0002200001ad00015d00045200070c00095e00046a0043530000400005c200068600023000427300006a0007d801013d00027800073a0001da0007260000ea00067201023d0101ad00033e0004740892510952510911510093530001a62521a100042400095c26623114523100000000001c0008380000000007260000ea00095a01013d00027800094c00015d00013d00025d09425100045200073a0001da00070c00068600033e00533300023d154231,
  0x23000022000427300006a00070c0008400007d80000000007260000ea0000ec01013d00015000013800027801043d01023d00094c00023d15423100013d00023000022000043d00025d00015d00096c00813d00823d00843d00039800048614523118543100096e14223118243100036e00036c0043331001310003e400097000000000048000d5330000320000000007260000ea00096c00813d0004860081ad00067200094c00015d00013d00025d0942510004520001ad0004280008360005c200000000067201023d0101ad01013d00094c00015d00013d00025d09425100045200023d0001ad00070c00096600096a0002840451310451a125623126623125213124e1a100067e0005e000001c00a1b300000000096600094c00015d00013d00025d09425100045200070c00068600023d15423100023000022000427300006a0007d800000c0007260000ea01013d00015000013800067201043d01025d01023d00043d0001ad00095e00046a0005c200064800435318043100002e00004000463300096826613125213100d1330004140001a600a53311115100034419a43125a43100036c18543100000000094c00013d00022000023d15423100023000043d0001ad00015d00025d09425100045200070c00096600095e0005c218043100463300007c00046a00435300004000064800002e0008340c02b10005e00000260004fe00005c00096400068600427300006a0007d801013d00027800073a0001da0007260000ea0001500001380006720104ad01043d01025d01023d0101ad00033e000474089251095251091151000330009353,
  0x67201025d14a25116225100227300000000095e0009860009880001ad00098400001a00000000023000022000046a0005c20041730802510000000007260000ea00067201043d01023d00025d00007a00001a00098400098000d2330052330008f400000001013d0001500006720001380000f20060070009820c51a12051a10009340000000101ad0008122621a100000000025d00005a00001a00006800003e00007a00006e00002c00002400095e0007260000ea00d13300046a0005c200097e0008f80008f21402310000000007260000ea00d13300023000022001013d00015000013800027801025d2052311402310005da00036e1622510007f60008fe00000000094c00013d00015d00023d00025d0002200002301542310942510042730004520009780004b600006600000800813d00815d00825d0008aa00033600033e0451310003e600d17308925109525109115100097a00035a0001b200003c0093530000000009780004b600884d00094c00015d00013d00025d09425100045200023d1542310002300002200042730000660008aa00813d04513100825d0003e600000800815d00033600033e00d17309d8410892510000b200985300000000094c00015d00013d00025d09425100045200023d15423100023000022000427301013d01023d00072600073a0001380001500000ea0000ec00097200500500016600097600006a00070c0009740007d81422310007e601e2730000000007260000ea0000ec00073a00815d0003980000f800047400000000097200094c00015d00013d00025d09425100045200023d154231,
  0x15623114a25100081e0001a600a2732051b10d21a12521a126623100041200000000023000099a0007fa00095e0002200007260000ea00067200025d00425300099c0007a60005981402310005c20000000007260000ea01013d00027800073a00099a0001da00d17300025d00006800098e0952510006860891510911510a125100135300001a00003e00007a00002c00095e0001500006720001380000f200600701043d01025d01023d0101ad01635315623114a25116225100098c00a00700080e0008120005582662310001022051a100041200046a00000000095e0007260000ea0006720009960009980009880001ad00059800000000099600095e0002300007260000ea00067201025d01023d00025d0007a620a2512162512222510000680005980005da0022730005c214033126623100093a14523100000000095e0007260000ea01013d00015000013800067200027801088d01023d0101ad00098a1452312662310009940009880001ad0000da00001a00053600098200038a00062a00000001023d00098a1452312662310007260000ea01013d00015000013800067200027801088d0101ad00025d0000da00001a00099200053600098200038a00062a00000000072601013d00013800073a00027800025d00003e01023d00098a14523125623126623100006800098c01635300098e1492511552511612510013530003aa00095e0000ea00d13300023000022001015d00046a00025200417300099000080e00517326215100041800000000025d00001a00007a00067201043d01023d0008f400080200000001025d2622510007e0,
  0x7260000ea00d13300023000022001013d00015000013800073a0006720002780104ad01043d01025d01023d0101ad00095e00099a0007fa0001da00000c00d17300068608915109115100099e0009a40009a600015d0001ad00023d00043d0004fe0005c20008340005e000064818043100005c0001b21402510c02b100002600002e00463300004000427300007c00006a0007d80952510093530003300001a61562310d21a12521a12121b10004240c51a100040e2664a12662312222b11854a114523100d63300d5a300d33300093e0000000002300002200007260000ea00067200002c00006e00007a0000b400003e00006800001a00005a0005980005c21402510008580042730007d800000000099e0007260000ea01013d00027800073a00099a0001da00d1730006860911510891510002300007fa00095e00d1330002200001500001380006720104ad01043d01025d01023d0101ad0009a200015d0001ad00043d0004fe0005c218043100005c0001b214025100463300004000427300007c00006a0007d809525100041e00935315623114a2510001a600a2730d21a12521a12664a12662310c51a11854a114523100d63300d5a301a6330165a319a43100000000099e00099a00068600095e0007260000ea00067200002c00007a00003e00006800001a0009a000098200062a00058a00014a0000000007260000ea01013d00027800073a0001da00d1730911510891510002300007fa00d13300022000015000013800067201043d01025d01023d0101ad00046a0005c20041530001b21402510042730007d809525100041e009353,
  0x2300002200007260000ea01013d00015000013800073a00067201025d01023d0101ad01015d00095e2661a12521a10009b600003e00006800000a00001a0009b40009820008120005c22222312222512221510004a00801510001b214023100098811115110915100041c0001a600935300427300041400034409525101e27300d2730000000002300002200007260000ea01013d00015000013800073a00067200027801025d01023d00015d0001ad00023d00025d0002520005c214023108025100000c00068600041400a1730001b200427311115110915124a2510000400001a600033000006a01e27300034409525100d27300000000097c0009ae1051a10101ad24e1a12521a12661a100095e10513100023000022001013d00015000013800073a00067200027801025d01023d00005400003e00006800000a00001a0009820008120005c20008340001420004a00cc1a10c41a10003a300a3a31562312562512562310163530162731452310009b21402510802510042330042730008220000001091511111510008120101ad2521a12661a10007260000ea00073a0006720009b000135300049c2212510052730000002152510952510052730000000007260000ea01013d00015000013800073a0006720002780101ad0009a800070c0009aa0009ac00000a00001a0061730005980009880005b200083600070a0ce1a10e61a100a1b300000000070c00067200027800015d0001ad00023d0005d600025200002600001c00083600058000000001013d00015000013800073a00027801025d00025d00000a00617322225100091e000000,
  0x9d020513122213121213100007a0007260000ea0005b00005ae00011e0001f00005a421a43121623100263300000000013d01013d22613100071e0000000009be00013d00001a01013d0009cc1051a11051310008122621310000000009be00013d00001a0007260000ea00067201043d01025d01023d01015d01013d0009ca0003c822213100085a0008122051310003cc0005ae0000000009be00013d00001a01013d0001500006720001380000f20060070007260000ea0009c42051310003fe0009c81452310009c600098200062a00058a0000000007260000ea00073a00027801025d01023d0101ad0009340053330c51a10004ce24e1a115623114a25101600500a00701200700010200e00700000000097c0009be00013d00001a0009c40003fe00005400002400067201023d0101ad2562312662310006b20009c200039024e1a11041a11101a110c1a100a3a30003a300000000013d00073a00072600067201013d26213100054a0004ac00000000097c0009be00013d00001a00005401013d00015000013800067200027801023d0101ad2562310009c02621312622310003cc0003fe00039000038a1041a11101a110c1a10ce1a10003a300a3a30000000009be00013d00002400067201013d00080e00233320513125213100000001013d00015000013800073a0006720002780101ad0009ae1051a10009b80009ac00006800000a00001a0000500061730009ba0009bc2221a100033a2261a100000000070c0006720101ad0005b200098800070a0ce1a10e61a100a1b300000001025d0009262222510000000009ae1051311051a1,
  0x9e00000000009e60009de0000680008d60008cc00000a0000b40000c80002300002200007260000ea0000ec00016601013d00013800073a01084d01025d01015d0003aa0009e41111a100913300034200078624a1512521512661512621510007d60003e000915300065600065a08025109015100094300035a00a9430005641de8410168530000000009de0000680008d60008cc00001a0006720101ad2661a12521a124e1a10009820009d80009e00000000009de0008cc00001a0007260000ea0000ec0050050006720009e20009e000062a00058a00014a0000000007260000ea0005e60005f80005f40000000002300002200009880005c20007fa1402510042730000000006720002780009d40002840451310451a10454310009dc00070c00072200013d00015d0001ad00023d0005d600025200002600001c0005800000000009d404513100028401023d2562310009da0009c40006e40000000006720009d400028401023d26623104513101013d2521310451a10101ad24e1a10009d825623100067e00079e0009d60001ad00025d0005e000000000001c00a1b30000000009d40454a10104ad25a4a10451a10101ad24e1a104513101013d25213100028401023d26623100067200002c00001a00072800a53300098200a1b300064800000001013d00015000013800073a00067200027801043d01025d01023d01015d0009be00013d00000a00001a0009ce0061730003c80009d00009d21051310000000009be00013d00001a00027801013d00013800015000000a00073a0009ce00617300067201015d01023d01025d01043d0003c8,
  0x3ca0008d80126330000002111312211312152310013330000000009ee0009f20009de00013d0008cc0009f600002400072600067201023d0009c40009f40006b20009fc0007d02111312211312152310013330004ce0123331562310000000009f20009c40009ee0009de00013d0008cc0009f60009fa0008ce0009f80000f400000000013d0007262211310005682111310000000009f200013d00073a0003aa0007260000ea0000ec0009de00016600500501015d0008ce00517300011e0000f80001ac2621510000000003901041a11101a10001330002510402311402510802510042730000000009f20009c400013d00073a0003aa00001a0007260000ea0000ec0009de0001660050050006720002780101ad01015d0d21a125215100014a0000f800517321113122113100056a0005de00057a00019c0001ac00011e0501a10441a10007ca0001330584a10801510008d20000000009ee0007260000ea0000ec0009de00500501013d0001500006720001380000f200600700073a0002780101ad01015d0009ec0001ad00025d0009e000001c0009f00009e21111a110d1a10091330091b300034201e1b324a15100010200a0070000000006720101ad2661a12521a124e1a100a1b30000000009de00006a0007d80008400000000009de01013d0001500006720001380000f20060070007260000ea0000ec00073a0101ad01015d0000680008cc0008d60009e60009e80009ea1111a110d1a100913300034200078624a1512221a100a0070009e00001020004c60000000009de0008cc0007260000ea0000ec0050050006720005980009e2,
  0x2261510001ac00011e21a4310003ca2264310126330008e000000000067201013d01015d01023d01025d01043d0003c800013d00000a00002c0007260000ea00073a0051730005a00000f8226151000000000a0a00070c01013d0001500006720001380000f200600700073a01025d0101ad000a1000015d0001ad00023d0006f000025214a25100070a00a007000102000000000a0a0009de01013d00015000013800073a0007260006720002780101ad00000a00001a006173000a0c000a0e2221a100033a0009402261a11111a110d1a11211a10011b3000000000a0c00027801013d000138000150000a0a00073a00000a0061730009de0008cc00001a00070c0007260006720101ad0009880009bc0005b200070a1111a110d1a10ce1a10091b301a1b300000000027801013d000138000150000a0a00073a00000a0061730009de0008cc00001a00070c0007260000ea0000ec0050050006720005980009880009bc0009e20000000007260000ea0000ec0009de00500500067201043d01025d01023d01015d01013d0009f200013d00001a000a06000a080003c82221310009d00007860000000009c40003d20000000009f200013d00001a0007260000ea0000ec0009de005005000a02000a0400098200062a00000000001a0007260000ea00067200058a00058c0000000009de0009f200013d0008cc00001a00006800007a0000240009ee0007260000ea0000ec00500500067201043d01025d01023d01015d01013d0009f60009fe2162312222310003c82121310009d00023330123330007e00006b2266431000a000005b000011e21a431,
  0x97c000a1a0007260000ea000a1800813d0004860000ec0003980081ad0009e20002300002200001420008340c41a10cc1a10003a300823d1452310c51a100d3a300005600843d18543100046a0005c20084ad00815d01013d00015000013800073a0006720002780104ad01043d01025d01023d0101ad01015d0d21a121215101e3a30002520801511562311523510001da00d17300042e0852711402510008a00009320042330005a30006a30004e20052b30055a30056a300563300009a00007200005e01e5a30000ac00009e00040e00040619a43126627100a6a3000000000a1800843d18543100823d1452310081ad0c51a10007260000ea00813d0004860000ec0003980009e200046a0005c200023000022001013d0001500006720001380000f200600700027801043d01023d00093420523120543114023100064818043100433300d53300463300036e00043200d63315623119a43100009e01a6330000000007260000ea0000ec01013d00015000013800073a00067200027801043d01025d01023d0101ad01015d0009de005005000a0a000a1200013d00000a00001a0061730003c82221310009d0000a1600059800033a0009401211311111312261a10011b310d1a1000000000672000a0a00070c00027801013d00013800015000073a000a1200013d00000a00617300001a0000b400003e2221310004500000680009de00084a01015d01023d01025d01043d0003c80009d02121310008cc00007a0000240007260000ea0000ec0001660050050009f6216231002333012333226231000a00000a14121131111131001173109151,
  0x3980081ad0009e20002300002200001420008340c41a10cc1a10003a300046a0005c2000672000a2a000a280084ad00843d00823d01013d0001500001380002780104ad01043d01023d0101ad01015d0c51a1145231185431000a1a000a2000d3a30d21a121215100005600e3a308015115623100042e1402510008a00009320005a30006a30055a30056a300005e01e5a30000ac00040619a43101a6a300000000015d0001ad0002520005c20004280000000007260000ea000a1800813d0004860000ec0003980081ad01013d0001500001380006720002780101ad000a2400062a00004c000a2600038a0005580e21a10000000007260000ea000a1800813d0004860081ad0000ec00039800062a0006720101ad2221a10009400000000007260000ea000a1800813d0004860000ec0003980081ad0009e2000a220001660008b40009760009880000000007260000ea000a1800813d0004860000ec0003980081ad0009e2000a1a000a202121b1000a1c000000000a1800823d1452310007260000ea00813d0004860000ec0003980081ad0009e200046a0005c2000230000220000672000a1e1402510802510009320043330053330000740005bc00000000097c000a1a0007260000ea000a1800813d0004860000ec0003980081ad0009e20002300002200001420008340c41a10cc1a10003a300823d1452310c51a100d3a300005600843d1854310005c201013d0001500006720001380000f200600700073a0002780104ad01025d0101ad00093a20a25121625122225114023100a0070123a32052310001020004060055a300005e000000,
  0x18243101013d0007260000ea00000a00002400073a00006800003e00027e00048624243118543100097000015000013801023d14223124223114523100036c00027800036e00005a0006720104ad0101ad20523120543100047e000648000a38000a3a2661a12521a124e1a100d1a300a5a30c54a125a4a10000000007260000ea00000a000024000a3600073a00006800003e00027e00048600005a0005ee00060e00d5a300011200000000097c00023000035c0003330006330d01a11101311984310045a30000000007260000ea0000ec01013d0001500001380006720002780101ad000a1800813d0081ad000398000486000a3000013d000a3400062a000a2600004c00038a0005580e21a1000000000a3000013d0007260000ea0000ec000a1800039800825d00067201023d01015d000a320008b400087c0009f60008e82222310003b600088c00003620a1510005a600019c0501a10441a10001331402510802510008ec000000000a3000013d0007260000ea000a1800813d0004860000ec00039800843d00823d0081ad01013d0001500006720001380000f20060072051310c51a11452310004e20009340003ca0003b60000f400011e0000360005a60000000007260000ea000a1800813d0004860000ec0003980081ad0009e201013d0001500001380006720002780101ad000a2a000a28000a2e00062a000a2600004c0061b30005580e21a1000000000672000a180007260000ea00813d0004860000ec0003980081ad0009e2000a2a000a2c0001660008b400097600098800000000097c0007260000ea000a1800813d0004860000ec,
  0xa4211115110915100034210513101100500057e0091a32661a12521a124e1a10001660008cc0000f800098800900700d009000a4620223120243120215100045200019000065608025100010609015100017300018a0003440c41b11442311844310042b30045a300d2b301e2b300a5a30da4a10000000007260000ea0000ec0001660000f810915111115100023000022001023d000a3614223101013d00015000013800073a0006720002780104ad0003aa0163530162730011731211510004520001900006560802510001060901510001730003440c41b10052732212312214311442311844310042b30045a300d2b301e2b300a5a30da4a100000001043d000a3618243101023d14223101013d00015000013800073a00027801015d00070c00663300e53300e5532024312021510002ae0000000007260000ea00000a000024000a3600073a00006800003e00027e00048600004600002c01043d01025d01023d01015d242251242431242231242151000a3e000a400005ca2021510000000007260000ea00000a000024000a3600073a00006800003e00027e0004860000ec0001660000f80004740005ec0008cc00004600002c01023d14223101013d0001500001380002780003aa01635301627300517321115100045200010600d35315523114925100127316123122143100047c000000000a3601043d2424310007260000ea00000a00002400073a00006800003e00027e00048600004600002c18243101013d00015000013800027801015d185431000970000a3c00553300043220243120215100048200047200000001043d000a36,
  0x96331994310000000007260000ea000a4800813d0004860000ec000a4c0001660009760008b400039800843d00823d00023000022001043d000a3618243101023d14223100073a01013d0003aa0004ca0007ae000878000452000190000656080251090151000173000a50000a4e184431004533000a520009701994310000000002300002200016330096332212310046331442310000000007260000ea00813d0004860000ec00039800823d01023d000a3614223101013d00015000013800027815523121523100036e00047e0000002214312194310016330000000007260000ea0000ec000a4800039800813d00048600073a000a360081ad0005ee00843d00823d01043d18243101023d14223101013d0001500001380006720002780104ad01025d0101ad14523118543100036e00036c000a4a2022512022312024310008100005e000047e000366000a380ce1a10d21a10da4a100d5a300005e01a5a300000001013d0001500001380007260000ea000a4800813d00048601043d000a3618243101023d14223100823d14523100843d18543100036c0000ec00039800097000027800036e00073a0081ad0005ee0006720104ad0101ad0004ce00533320523120543100047e000648000a380005e600060e00d5a300004c00014a0ce1a10da4a100005e01a5a300000000023000022001023d000a361422310007260000ea0000ec01013d00015000013800073a0006720002780104ad01043d01025d0101ad01015d00002400002c00004600006e00007a00003e00006800000a00005a00027e000486000a44242251242431242231242151,
  0x18243101023d14223101013d00015000013800073a0006720002780104ad0101ad000a5c00815d0081ad00823d00843d0005ee00062a2051a114523118543100004c00058c0055a30004e200036e00097000036c00005e00009a00043200012c2221a120e1a10005e42022312024310125a30005d60da4a121a4a10001da00033c000a5e10013118043100453300000000097c00047e0002300002200003e40006330041b30d84a1000000000a5601023d000a361422310007260000ea01013d00015000013800073a00067200027801088d01084d01025d0101ad01015d00002400002c00004600007a0000da0000b400003e0000680000be00000a000038000598000a040063330163530162730003aa0005902422512422312421512661a124e1a12621a114523100053600080e0028a300036e0161d32052311de84125e881016853016863000a58000a5a0004880005d600047400000001023d000a3614223101013d0001380001500002780007260000ea00036e00047e00023000022000073a2091512111512211510011d30013531cd88109525100d85300d86300047400d2730003580008630002280006561101310041730000000000ea0005da0009b020925122125100d17300135309115100000000023000022001043d000a3618243101023d1422310007260000ea0000ec01013d00015000013800027801015d000a4800813d00823d00843d000398000486000a4c0001660008b4000976000a542022312024312021510005d600045200019000036e000656080251090151155231000173144231184431004633004533000362000970,
  0x2400002c00004600007a00003e00006800000a00005a000a4400027e2421511051311111310003420008cc00057e2661a12521a124e1a12621a10025a3000a6a20215121a4a10004520001900006560802510901510041a30001730c44a10000000007260000ea0000ec000a68000a6600039800000a000024000a3600073a00006800003e00027e10513100016601015d00002c00007a000046000a442421511091510090050090071111310110050002a801088d0000da0101ad00034224e1a1000672000a562621a12661a10028a325e8811cd88101084d1de84100027800057e0008cc0000b400022001013d0001380003aa01685300117300d85312115100035a000452080251000000000a360007260000ea0000ec01023d000284000486005005045431242231000722000000000a5600023000022001043d000a3618243101023d1422310007260000ea0000ec01013d00015000013800067200027801025d01015d000a60000166000a6400059820225120223120243120215100823d00843d0009760005d600045200019000036e0006560802510901511552310001731442311844310045330046330009700003620096331994310000000007260000ea0000ec000a60000166000a5601023d000a3614223100073a0003aa0004ce000a620081ad00823d0009760007ae0008782211a12111a10005ea0013330005d621523100000001023d000a3614223101013d00015000013800027801043d01025d01015d000024006333242251242431242231242151000a400000000007260000ea00d133000a5600023000022001043d000a36,
  0x1043d000a3618243101023d1422310007260000ea0000ec01013d000150000138000278000a72000166000a7600843d0009760004520001900005d600065608025109015100036e000173155231144231184431004533004633000970000362009633199431000000000a74000284000a72000a6c00043d00025d00023d00015d00023000022001043d000a3618243101023d1422310007260000ea01013d00015000013800073a00027801015d0006f00005f62424312421510911510004740004520001900005d600065608025109015100036e000173155231144231184431004533004633000970000362009633199431000000000a6c00023d00015d01023d000a3614223100823d2422310006f0000000000a6c00043d00025d00023d0001ad01043d000a3618243101023d1422310007260000ea01013d000150000138000278000a700081ad00823d00843d0c51a114523118543100036e00036c00047e0005e0000a3800060e00d5a3000060000112000000000a6c00043d00023d0001ad00015d01043d000a3618243101023d1422310007260000ea01013d0001500001380006720002780104ad0101ad0006f024243124223118543114523100097000036e00036c00064800047e000a3800005c000a6e2661a12521a124e1a100d1a300a5a30c54a125a4a1000000000a6c00043d0001ad01043d000a3618243101013d0007260000ea00097000064800025d00023d00015d0006720005d000060e00d5a3000112000000000230000a360007260000ea0000ec00073a0006720002780104ad0101ad01015d000a56000a68000a66000398,
  0x18243101013d000138000278000150000a7e00013d20213100043201023d1422310004ce00073a0003aa000a6801025d00002400003e00006800000a00633300027e242251242231000792005173211131221131000a0000153300117300057000000001043d000a3618243101013d000138000278000150000a7e00013d20213100043200073a0003aa000a680007260000ea000a8000813d0081ad00825d00843d00884d20513100058200000001023d000a36142231000a7e00013d01013d2021310004ce000a680007260000ea00015000013800073a00027800002400003e00006800000a00633300027e24223120513114523100533300000001023d000a361422310007260000ea0000ec01013d0001500001380006720104ad0101ad01015d000220000230000a6c00015d0001ad00023d00025d00043d000a74000284000a780003980006f02421312421511051311111311091510003420001660110050091a30090050090072661a12521a124e1a100d009000a7c0009880004520001900005d6000656080251090151000a7a0001731552310c41b11442311844310042b30045a300007000d2b300005c00a5a30da4a101e2b3000000000a3601015d01023d142231000a6c00015d00023d0007260000ea0000ec000a780003980006f024215101013d24213100073a0002780001da00033e000000000a78000a3601013d01023d142231000a6c00015d00023d0007260000ea0000ec0003980006f0242131111131105131000150000138000278000364009333000000000a74000284000a6c00043d00025d00023d00015d000230000220,
  0x15d0001ad00025d000aaa0004520009880001060000180005e600003c00032e000000000a88000a9c000a9e00000800d173000000000a8c000a90000a96000a9a000a88000a9c000a9e000a94000a8e000aa40004a600000600003a0000640007bc00d1730008a8000aa600032e201151000106000452000000000a9a000a96000a8c000a94000a88000a90000a9c000a9e000064000aa40007bc0008a80004a600000600d1730000160005e20005e6000988000000000a90000a92000a88000a9e000a9c0c51a1145231000aa00001ad00023d00025d000aa20005e000001800d1b3000000000a88000a9c000a9e00002200d333000000000a88000a9e000a90000a9c000a98000a8c000a960c51a100001600002a00005800009400d1b300063e000000000a940003e6000000000a92000284000000000a8a00884d000000000a8a0084ad000000000a8a00843d000000000a8a00825d000000000a8a00823d000000000a8a0081ad000000000a8a00815d000000000a8a00813d000000000a880004b600000001013d01023d01043d0007260001380001500000ea0000ec000a36142231182431000a7e00013d202131000a68000a86000398000a0800007a00663300000001013d01023d000a3614223101043d182431000a7e00013d2021310004ca0001380002780001500004320004ce00073a0003aa0007260000ea0000ec0006720101ad000a82000a8400813d00823d00843d0007ae0003b00008e0000878211131221131000a0000038a0000f400011e0001ac00057a0e21a10000000007260000ea0000ec000a8200016601043d000a36,
  0xab8000ab6000ab0000aae000a9c000a8c000a960003a2000000000ab4000a9e0000ec000000000ab2000a8800002a000000000ab0000a88000ab200055e000000000ab000013d000000000aae000aac000000000a8c000a8a000a9e1011310003980000ec000000000a8e000a94000a88000a9e000a9c000a90000a9a000aa40004a6000aa8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ms_ok : ∀ I : Fin 256, ms.testBit I.val = true →
    ((∀ a ∈ toSet I.val, ∀ b ∈ toSet I.val, ¬ adj a b) ∧
      (∀ u : Fin 8, u ∉ toSet I.val → ∃ a ∈ toSet I.val, adj u a)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prog_ok : check ms 200 prog = true := by decide +kernel

end PEqualNP.Outside.L_meta_137385

open PEqualNP.Outside.L_meta_137385 in
theorem PEqualNP.Outside.L_meta_137385 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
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
