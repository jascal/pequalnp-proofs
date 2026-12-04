import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138447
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

def adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance adjDec : DecidableRel adj := fun a b => by unfold adj; infer_instance

/-- The maximal independent sets, as a 256-bit mask over vertex-set masks. -/
def ms : Nat := 6277101735386680764516354157049543343324252571104100483072

/-- The resolution refutation: 200 tokens of 24 bits per number. -/
def prog : List Nat := [
  0x3881b01716f00000000816b01015b02015b03044b03616f00000000816b01015b02015b03044b02616f00000000816b01015b02015b03044b01616f00000000816b01015b02015b02829b03516f00000000816b01015b02015b02829b02d16f00000000816b01015b02015b02829b02516f00000000816b01015b01819b02015b03316f00000000816b01015b01819b02015b02b16f00000000816b01015b01819b02015b02316f00000000816b01015b01819b02015b01b16f00000000816b01015b01819b02015b01316f00000000015b00816b01015b02015b03816f00000000015b00816b01015b02015b03016f00000000015b01015b02015b03881b03715f00000000015b01015b02015b03881b02715f00000000015b01015b02015b03881b01715f00000000015b01015b02015b03044b03615f00000000015b01015b02015b03044b02e15f00000000015b01015b02015b03044b02615f00000000015b01015b02015b02829b03515f00000000015b01015b02015b02829b02515f00000000015b01015b01819b02015b03b15f00000000015b01015b01819b02015b02b15f00000000015b01015b01819b02015b02315f00000000015b01015b01819b02015b01b15f00000000015b01015b01819b02015b01315f00000000015b01015b01819b02015b00b15f00000000015b00816b01015b02015b03115f00000000015b00816b01015b02015b02915f00000000015b00816b01015b02015b02115f00000000015b00816b01015b02015b01915f00000000015b00816b01015b02015b01115f00000000015b00816b01015b02015b00115f,
  0x1819b02829b03881b03f29f00000000015b01819b02829b03881b02729f00000000015b01819b02829b03881b01729f00000000015b01819b02015b02829b03c29f00000000015b01819b02015b02829b03429f00000000015b01015b01819b02829b03229f00000000015b01015b01819b02829b02a29f00000000015b01015b01819b02829b02229f00000000015b00816b01819b02829b02929f00000000015b00816b01819b02829b02129f00000000816b01819b02015b02829b0351af00000000816b01819b02015b02829b02d1af00000000816b01819b02015b02829b0251af00000000816b01015b01819b02015b03a1af00000000816b01015b01819b02015b0321af00000000015b00816b01819b02015b0301af00000000015b01819b02015b03881b02f19f00000000015b01819b02015b03881b02719f00000000015b01819b02015b03044b02619f00000000015b01819b02015b02829b03d19f00000000015b01819b02015b02829b03519f00000000015b01819b02015b02829b02d19f00000000015b01819b02015b02829b02519f00000000015b01819b02015b02829b01d19f00000000015b01015b01819b02015b03a19f00000000015b01015b01819b02015b03219f00000000015b00816b01819b02015b03919f00000000015b00816b01819b02015b03119f00000000015b00816b01819b02015b02919f00000000015b00816b01819b02015b02119f00000000015b00816b01819b02015b01119f00000000816b01015b02015b03881b03716f00000000816b01015b02015b03881b02716f00000000816b01015b02015b,
  0x3881b01b81f00000000015b01819b03881b01381f00000000015b01015b03881b03a81f00000000015b01015b03881b03281f00000000015b01015b03881b02a81f00000000015b01015b03881b02281f00000000015b01015b03881b01a81f00000000015b01015b03881b01281f00000000015b00816b03881b03181f00000000015b00816b03881b02181f00000000015b00816b03881b01181f00000001015b03044b03881b03744f00000001015b03044b03881b02f44f00000001015b03044b03881b02744f00000001015b03044b03881b01744f00000001015b02015b03044b03c44f00000001015b02015b03044b03444f00000001015b02015b03044b02c44f00000001015b02015b03044b02444f00000001015b02015b03044b01444f00000001015b02015b03044b00c44f00000001015b01819b03044b02b44f00000000816b01015b03044b03944f00000000816b01015b03044b03144f00000000816b01015b03044b02944f00000000816b01015b03044b02144f00000000816b01015b03044b01944f00000000816b01015b03044b00944f00000000015b01015b03044b03844f00000000015b01015b03044b03044f00000000015b01015b03044b02844f00000000015b01015b03044b02044f00000000015b01015b03044b01044f00000000816b01819b02829b03881b0272af00000000816b01819b02829b03044b0262af00000000816b01819b02015b02829b03c2af00000000816b01819b02015b02829b0342af00000000816b01015b01819b02829b0322af00000000015b00816b01819b02829b0302af00000000015b,
  0x8215108a15109a44101a45300000000010c0011510000000000540161d300000002200522219100000000c00500c00700000001e0051de8110000000000b401654300000001200511215100000000011200215100000000a00508a15100000000600504616100000001a00519a44100000000800508844100000001100511115100000000900508915100000000010600029100000001c81119cc01004c1300000005000b00200700000005000b00200500000004800b00100900000004800b00100700000004800b00100500000004000b00000900000004000b00000700000004000b00000500000002829b03044b03881b025c0f00000002015b03044b03881b024c0f00000001015b03044b03881b03ac0f00000001015b03044b03881b032c0f00000000816b03044b03881b039c0f00000000816b03044b03881b031c0f00000000816b03044b03881b021c0f00000000015b03044b03881b030c0f00000000015b03044b03881b03681f00000000015b03044b03881b02e81f00000000015b03044b03881b02681f00000000015b03044b03881b01e81f00000000015b03044b03881b01681f00000000015b02829b03881b02d81f00000000015b02829b03881b02581f00000000015b02829b03881b01581f00000000015b02015b03881b03c81f00000000015b02015b03881b03481f00000000015b02015b03881b02c81f00000000015b02015b03881b02481f00000000015b02015b03881b01481f00000000015b01819b03881b03b81f00000000015b01819b03881b03381f00000000015b01819b03881b02381f00000000015b01819b,
  0x1e28112228111a2c01016c4300000000011200011400081d08115100815d00000201016d00012201015d24a151000144010c0d01081d01044d0102ad01029d0000f80000d60000c200009600005a00001e08944108916125a44124616100255300a4530060071e28112228111a2c0126244126215126216100a007016833016c2300014e005833001c230452a124e2a12562a100e00500a3930168930058930c12912622910001180044531884411984410004530c029114029110015100439300000000014e0041730040050441610000000001582218111e18111a1c01005c1300000020181121d811219c01001c1300000000010c0018110000001c18111dd8111d9c01001c130000000009130049130001501dcc0100081d2628111e2811222811262c011a2c010000f02218110218111e1811016c131a1c01005c130000000000e000a9130000000009130049131dc81100000008015108815108416100010600010800800500400500400700000000014a0041530049130884410901611c08110001530000001081611101611001910001530000001de81125e8110168531c18110058530000001121510d21910061730001322521910051d30c119100000001016d00012201015d00012408616100600700000000000400004a00517300013a00500500000000881d00819d0001120c11911c18110051d30058530059130000100000ce0168530000e201291301081d1de8110000000001120058530059130168530129131de81100000000002a0121730000000452a10c52a10051b30000000000680121b300000001044d01015d00009c,
  0x881d000134001c1300015a0001560811511011510c11911412910051d300539300589300007e0000d80128930ce19114e29120e29101e39320e19120e1a100018000005401e1d300000000011800014e00016a00017e00016e0041d30000000cc2910d42910d01910003930000000000f6012c130000000000e2012913000000001c0301044d20a44101016d20a16101015d20a15110a15100012601081d202811000114000122010c0d21ac0121e8110001660101ad01019d00081d00001400005a0000a20000b00000d60000de0000f0000102002c13012c13226811001c1300015a00015800015600017000e54300e463000176012913012d03005913001d031011911111a12261910e61912261a100e1d300017400000000016601015d0001260101ad01019d0d21912121912121a100e1d300017400000000017200010600019100000000014e00016a00016c00016e00000001016d20a16101015d20a15100014e10a15100016600012601029d0101ad01019d24a1512661912662910811511011510c11911412910059130051d30058930053930129130128930d21912121912121a114e29120e29101e1d301e39300011800016a00016e0041d30cc2910d42910d019100039300000010816111016110c1a10001d30000000045430041d31884411984410c41a10004630000001001510c01910041d300000018a44119a44119ec01012c4300000001015d00012608215100014400011400000000011200011400081d08115100815d0000020000ba0000de01081d010c0d000144000160001c430001620029131de81121e81119ec01016c43,
  0x5c1300000000081d01015d00012601081d1e2811222811010c0d1a2c0100019601044d00018e262811262c0100015800015a000156005c1319dc01199c01000192001c1300844d2664410000ca0001900168532421512521510058530001640000000000f6016c1300000000015800015a005c1300000019dc01199c01189441001c4300000000015800081d0000ca0000f0016853016c1300015a000156005c1300585319dc01199c01081151001c1300000000081d0000fe0000b801081d010c0d00016600018c00016200000000081d0000b800016601015d000126010c0d01081d01044d01019d01016d0000fe000168000188016c431c28111de8111dac01000114012c4300017c00012210a1511ca85100018a0000080000de0000f0006173002c1324a151266811266c0100013400015a000156005c1319dc01199c01001c1308115110115100014600013e00000000016601015d00012601019d00081d00815d00819d00881d008c0d00013400015a000156005c1319dc01199c01001c130811511011510c11910001400051d30d219100013200000000081d0000fe0000b801044d010c0d00016801081d20281121e81121ac01012c43000186008c0d226c010000f0002c1300000001081d010c0d21ac0100018400015800081d20281121e81100017c00015a000156005c1319dc01199c0100018200000021e81120281100081d00881d2268110000f0002c1300000000081d01081d20281121e811010c0d21ac0100017c01016d20a16101015d20a15110a15100016600012601029d0101ad01019d001c0300017800815d00819d00829d,
  0x1ae20281121e81121ac01000114002c130001222264411a644126644100018200e46301285300585308115108916122615112615122616100e543000176012913012d03005913001d031011911111a12261910e61912261a100017400e1d30000000001260001ac1c28111de8111dac01000114002c130001221a644126644100646300000000012600685301685324a44125a44126644100585300254308115125215100000000081d00844d0000f00000ca0001a20001a000685324281125e81126681124a44100285300000000019c01015d00012600016600019a010c0d01081d01044d01029d0101ad01019d01016d00018e00081d00019400881d0000ca0000f00001a00001a200685324281125e81126681100285324a1510001a60000000001a400013400000000881d0000ca00685324281126681125e81100285324a441005813219c0121dc01001c43001c1300019e00000021ac010001840000001c28111de8111dac011e6811002c1300000010915120915120944108944100881d0000f80000d60000ca0000c20000a200685324281125e8112668110001140028330028930028530001221061610c61a12461a124616124e29124e19118a441016c2300012a0001322091610491610c1291201191016463001c2300d54300d1d300d4632051a100017400000000018e00081d0000020000ec00815d00844d00881d008c0d00013400019200015a000156005c1300000000018e00081d01015d01081d010c0d0001261e28112228111a2c0100019600019800645300009600815d00844d00881d008c0d00013400019200015a000156,
  0x1c430000ba0cd29114d29120d29110d19120d191089441209151002c4300d1d300d3932661612661a120916120d1a100018000000001015d00012600016600001c0163530000000082ad0081ad00816d00081d00019c01015d00012601081d010c0d00016600019a0001b00001b20000f60001b40001b800017c10215101019d0c219101029d1422910001c01c281101044d0001b600018e0001920001bc0001be01689324281100015824229124219124215100013220181121d811219c01001c4308944120915110915120916100189314d2a120d29120d1a120d1910cd2a100d39300d1d300018000000000007e0163930000000000d824289100000000081d00019c01015d00012600016600013200018e0068530068930063530063930000ca0000ce0000d800001c00005e00815d00816d00819d0081ad00829d0082ad00881d0001340001ba20181121d8110018530018930894412091511091512091610cd2a114d2a120d29120d1a120d19100d1d300d393000180000000000134005c430058930811510891510911510d529100135300000001015d000126010c0d01044d19a4411dac0100019600000000844d0000ba00002600012600017c1021511c281100695324a441266441002c4300000001015d000126010c0d01081d1de81119ec01016c1300000000081d20281121e81121ac0100017c00000000019c01015d00012600016600019a010c0d01081d01044d0101ad01019d01016d00018e00081d0001a819dc01199c01000192001c43001c1300844d0000140000a20000b00000ca0000de0000f00001020001aa00015800015a,
  0x1b400017c00000001015d00012600016601081d1021511c28112421510069530000000001d000019c01015d00012600016600019a01081d01029d00081d0001ce00829d0000260000f00001d20001b80001b400017c1021511c28112422910069530000000001340001d00001c61ddc0100018e1d9c01001c4300019c01015d00012600016600019a010c0d01081d01044d01029d0101ad01019d01016d00081d000156001c130001aa0001a000019200019e00000000019c00016600019a010c0d01081d0001a20001b200015a0000000001340001c61ddc0100018e1d9c01001c4300019c01015d00012600016600019a010c0d01081d01044d01029d0101ad01019d01016d00081d0001cc000156001c1300881d0001aa0000f00001920001a000019e00000010915108915120915100013401015d00012600016601081d01044d01029d0101ad01019d01016d0000f61c1c110001b80001b400189300017c0cd29114d29120d2911021510c21911422911c28110001320001c0016c1300d1d300d39318a4410001ca0000000001c800816d00819d0081ad20916120d19120d1a10001800000000c21910000140000ba0061d3002c432421912661612661a120d19120916120d1a100018000000000019c01015d00012600016600019a010c0d01081d01044d01029d0101ad01019d01016d00018e00081d0001b00000f60001b20001b40001b800017c0001b61021510c21911422911c2811000192000132016c1318a4410001bc2428112421512421912422910001580001be0168930001c00001c40001ba20181121d811219c010001c2001893,
  0x20d19120d29120d1a121115121116100d1d300d3930001800000000001341c18111dd811001c130018930018330018530994410cd19110d19114d29100013a20916100d1d300d39320915120d19120d29120d1a1000180000000008c0d0000f00000ba00002601015d000126000166010c0d01081d01044d0001b80001b40001d81021511c2811006953016c13266c0118a441002c4300000000019c01015d00012600016600019a01081d01019d00081d0001c61ddc011d9c010001de0001e20000d81c1891001c130000f60001d80c21911c28110168930000000001c61ddc0100018e1d9c01001c4300081d00019c00016600019a0001de0001dc10915108915100013401015d00012601081d01029d01019d0001da0001e01c18110001560018930000f60001d81021510c21911c28110001320051d30cd29100829d2422910000ca0068530000000001c61ddc0100018e1d9c01001c4300081d00019c00016600019a0001de0001dc08915100013401015d000126010c0d01081d01044d00881d0001aa0000960000ca0000f00001920001a000545300685301645324281118a44119a4410124530000000001c600019c00016600019a010c0d01081d0001a20001b200015600000000815d0000f00000de0000ca00002601015d000126000166010c0d01081d0001d60001d80001560001a000685325e8112668112521510029130000000001c600019c01015d00012600016600019a010c0d01081d00081d0001d00001d400815d0000260000ca0000de0000f00001d60001d80001560001a000685325e8112668112521510029130000000001b8,
  0x1fc00000001019d01015d0001f221d81120181100189300185300020200020020915122615100000022619120d1910000000001fe0001060001910000000048130001fa1dcc0100081300000001029d01019d01015d0058930058530058330001f800010e0811510c11910c12912261512261912262910001180048131dcc010008130001fa00000000016a08015100000001044d0101ad01019d01016d01015d0050050451a10451610050092261a122616100900500011a00900918944122615100d0052264410cd19100017422619100000000012210616110e19100012800600700a0070001f400000000e00700e00500000000081d00019c01081d010c0d00016600019a0001e4008c0d0000f00001f020281121e81121ac01226c01002c1300000000081d0001e4008c0d0000f000009600019c01015d00012600016600019a010c0d01044d0001ec0001ee00645318a44119a4411a6c0100245300000025ac0125ec01266c01002c1300000000081d00019c00016600019a0001e40001e6008c0d0000f80000de0000d60000ca0000c20000ba00009600004c00002601015d000126010c0d01081d01044d0102ad01029d0101ad01019d01016d00018e1021510c21911422911c28110001d60069530169130001320001c00001c401689301685300013424281124219124229125ac0125ec01266c01002c23002c430461612462a12461a124616118a44124a4410161b30168330164530001e80001ea21d8110058930001ba0c1291199441189441001453000000000134001c030994410058532018110018930019130cd19110d19114d291,
  0x22644122619100481300014a1dcc011d8c0100016c000d0309016100000000081d00000201015d01016d01019d00016600012601081d2028110001140001f622281101044d01029d00001400020000014e2121912261910121d30120070cd19110d1910160070051d321629109944100011822644100016c10015100016e00000000081d008c0d00000201081d22281100018421e8112028110000f0002c130000ca0128530000d601289300016601015d00012601016d01019d0001140001f6010c0d0001ee00001400e00500e1d30002040001f40000b01a6c0100e5430001021e6c0100ed0300009601245302200501e00701a0070000a200012200e46300015800017c01044d0102ad01029d0101ad0000de0000c20001f20128330002061c18111dd811001c130018930018330018530002080002002121912261910129130121d30120070001380cd19110d1910019130051b30051d300013a09116104d1a10994411662a12261612261a122644101600700014e21629100011800016c10015100016e00000000081d00000201081d20281122281101044d01029d0101ad01019d01016d01015d0000142121512261510121d300013c0891511091510054530051d30051731994410cd1910cd2910cd1a10451612264412262912261a12261610001180048131dcc011d8c01000d0322619100014a09016100016c00000000081d008c0d000002010c0d01081d2228110000f02028110001ee0001660000b021e811002c131a6c0101015d01016d01019d0001260001140001f600e5430000ca0128530000a200012200e46300018400015800dc03,
  0x21c00021a19cc011dcc01004c43000000198c011d8c01004c43000000000e03000d031542a10542a11101610043630000000048131dcc011d8c01000e03000d031542a10d42a10901610042d300000000010600015100000010015100016e00000000081d008c0d00000201081d2228110000d621e811202811012893010c0d0000f00001ee0001660000b0002c131a6c0101015d01016d01019d0001260001140001f600e5430001021e6c0100ed030000ca01285300009601245302200501e00701a0070000a200012200e46300018400015800017c01044d0102ad01029d0101ad0000620000140001f20001f400e00500e1d300020400020a1462a12061a120616100020e00dc0300589300021000020000014e2121912261910125930120070c11910cd1910d119101600700159321629119944100011822644100016c10015100016e00000000081d00000201081d2228110000ca21e81120281101285300585301015d01016d01019d0001660001260001140001f601044d01029d0000de0000140001f22121512261510129130121d30120070891510911510811510059130160070014530011d310d19121629119944122619100011822644100014a00481300016c1dcc011d8c01090161000d0300000000081d00000201081d2228110000ca21e8112028110128530000d601289300020401015d01016d01019d0001660001260001140001f600015801044d01029d0000140001f21c18111dd811001c1300189300185300020c2121512261510121d30120070891511091510160070054530051d32162911994410cd191000118,
  0xb00000ba0000c20000ca0000d60000de0000f001015d01016d01019d01029d01044d01081d010c0d00016600012622281120281121e8110001140001ee00012200022419a4411dac0121a44100e45300ec4300e4630002260001060001d100011800021600019120e29120a1512121510028930128930121d30128530001f601291322681122615122619100020400e5430002200001580128330002281dd8111c18110019131111510d11910911510051d300000000191300183311115100013a00000000081d008c0d00000201081d22681100015800dc030001fc0000000048131dcc011d8c01000c4318844108844100445300000000081d008c0d000002010c0d01081d2228110000f02028110001ee21e81101015d00012600016601044d01016d0000ba0000960001f2002c131a6c011e6c0100e45300ec4300022220a15120a16120a44100014e00021600445300021c19cc01188441000c4300000000081d008c0d00000201081d22281121e8112028110000f0002c1301016d01015d000126000114000122010c0d0001ee00016601029d01019d00005a0001f20001f600022000600700a0070002120ce19114e29120e19120e29100e3930001180048131dcc010008130c019110019114029100439300000000081d008c0d000102000002010c0d1a6c0101081d2228110000f02028110001ee1e6c0100ed030000ba00016600ec4301016d01015d0001260001140001220102ad0101ad0001040000780000380c61a11462a12061612062a100e2d300ee0300e36300021800010600010a00021e084161088161004005008005004007,
  0x1c28110001140001220001f600e1d30ce1910c61a100e00500600700a00700000001015d00012601044d18a44100016600645320a15100e45300024600021601016d20a16100014e00445318844119844100045310015104a16110a1510000080000a200e17300e46300417300046304416100000001044d18a44101015d00012600016600044d20a44100009600645300000019a44121a4410064530000002224411a244100645300000000a39300005c00000008916108516100900500500500500700000001016d01015d26615126616100011a08516100500500500700000000007c01e2d300000000011200011400600500600700012400081d00023200022e0001f20002160048131dcc0100081308015110015100181300022c0041d30c02912262910cd29114d29100023601016d01019d0002340000000000820000ec005a930001560000000001f200011200011400600500600700012400081d00023200022e0002000002302121910101ad0121a30000020081ad0000000000c40128330000000001120001140060050001f200081d00183300022e0002160002000048132121912261911dcc010001380cd19110d1910008130051b300013a08015104d1a10451610082ad2662a11662a12262a11261a12261610000380000ba00010200010400ec4300ee0300e36300021e00ed030000000001120001f200081d20a15121215122615100017a00013808915110915100022a0082ad2662a10000140000960000ba00e45300ec430121d30002260051d30001180cd2912262910000000001f200081d008c0d0000020000140000960000a2,
  0x1a644100000000015800016601044d00481300025c1d8c0100046300e4631a644100025e2218111e18110a1151005853000000000158000192000156005c1321d81120181121115100191300000000015c0001f200000001015d000126000166010c0d01081d00e91300e9630049130009631c08111dcc0121e8110001f20001a20001b221ac01002d0300015c226c0100000001016d00012200025201015d000126000166010c0d01081d01044d0102ad01029d01019d00014e0002561001510001fa0041d300417321219120e1910001300c02910441610481610501612162910001e304c2a12062a100600700a0070001f401200701600501600700012000e45300e463004453000463198c0121ec0121ac0101a00700012c01e00700000000010800015e10816111016110416100017300000000024c00025200024e01015d0001260001660102ad01029d00015d00016d00019d0001ad00029d0002160001fa00018000021400010800005c00015e00e39300000a1422911462a100e17300011400600500000001015d00012600016601019d01016d1021510001f600011400000000015d00016d00014e0002160001ad00019d0001fa0002140041d30cc1a10d01a10001d300000001015d00012600016600001600e1d300000001015d0001260001660101ad01019d01016d0c21910ce1910c61a100e00500011400a00700012200600700000001015d00012600016601081d0101ad01019d01016d00009600009800015d00016d00019d00044d00081d00021600014e0044531884411984410004530001fa1c08110000160048530000cc00e853,
  0x1015d00012600011400025200024c0001660061d300025800027000000000026c00026e00015308816110816100415300000009016111016100415300000001015d00012600025200024c0001660061d322215102200521215101016d000114000122010c0d01081d0101ad01019d0002641081611101611041611001910001e320e19110c1a10021d32061a12261a122615100600700013c00a0070001f401200700026800e83300e96300096300026a00481321e8112268111dcc0101285301291321ac01226c010001b2012c4300026000000001015d000126010c0d01044d0102ad1c081100483304c2a12162a101600501600700012000ec1300011621ec0121ac0101e00701a00700000000013401016d01015d000126000114000122010c0d01081d1de8111dac010001a01e6c0101285301291300017c012c430124530002601c0811000262000156000266005c1300591319dc011011511111510019130000002011512091512111512051a100117300000001015d21215122215101016d000126000114000122000252000166010c0d01081d01044d00415309016108416108816100025a1de8111dac010001a0002d0301285301291300017c012c430125530124530001582261511e6c010002601c081100491300026200015600d91310115111115110915100191300155319dc0100dc13005c13004c13219c01198c0119cc01000463000c4300e46300dc431a644109944100000000015800016601044d2211510a11510058530054531e1c011ddc011d9c011c1811009c13004c13000116198c01000c43000463009c4300e463189441,
  0x22c00029000028c00017c0000000001580611610a116112116122181100517300000000015800015600028e21d811211161209161205161001963000000005c1300591319dc0111116110916110516100196300000001081d22681100015800027421e81101015d000126000166010c0d01044d0102ad01029d19a4411dac0121a44100e45300ec4300022600011800021621629120e291226291226151012a1301289300028400020400028a1ddc011c1811001853001893000238000000005a1300585314129100023e00010e00000001016d01015d00012600011400012200025200024c0001660061d3010c0d01081d0102ad01029d01019d00027200010600011800021600010a00019100081121629122229120e29121215100013021e811002353012a1301289301285301291322615122681122629100013400027400027a00027e0002760120070001f400a0070060071462a12062a100022000e36300028400020400028600017c1dac01000280000000000156005a13005c1314129114d29119dc010018930000000001342218111e181112115100591300000008816100800500000000016601044d19a44121a44100e54300ed0300ec4300ee0300027c00021e004005004007088161008005000000000166010c0d01044d00012000027800e46300e5431dac0121a44100ec4300027c00400500400700011e00021c00446300046318844100000008416110416100454300021c18844119cc01000c4300000000012c01e00700000000012001a00700000001600501600700000001081d226811010c0d226c010001b200025c000000,
  0xe85300e83300e91300e95300ec1300ec430002aa2261510002ac2264410002440125530124530125630002b2219c112111612091612051610015630000000002b000010e00023e0002a0005453199c01189441001553000000181c110811510054530000000001060008110000000002a61c0811004853000116088441098441000c430000000002160002a80002980049130001161081510008530000000002160801511001511c081100495300000000010800029800485300483300011e00400500400900000000015801016d22616122216121216120616100013c01015d000126000114000122000166010c0d01081d01044d00029c1de81119ec0121ec0100e85300e83300ec1300029e0002a21c1811181c1100591311116110916100029a22644100024401254301245300154300545309944100000001044d00010e00023e0002a000191319dc011ddc0100545300591301245300029a21a44100000011116105116100517300000021dc11201c1121116100191300000001016d22616122216120616101015d000126000114000122000166010c0d01044d00023200017c19a4411dac0121a44121ac0100ec1300e85300e83300029a00029621dc11201c1120516100183300000001019d01015d1111611091611051610011731011511011912261512261910002160001fa00010800029800485300483300011e0040050040090000001dc8111d8c01000c130000000001580059131ddc011c181100183308516104516100517300000001016d22616122216121216120616100013c01081d21e811226811012853012913012963000292,
  0x2261510002b60002ce0002d20002d622644100ec430002ac0000000001580002d4001c030015431dd81118944100dc030000001994410994410054530000000911510002a000000000015801016d22216121216101015d0001260001140001220002cc01254320616100013c0002b40001560002ca00000000015819ec011a6c0101291301296300017c00028e0001560000000002ae01015d000126000166010c0d01044d19a4411dac0121a44121ac0100ec1300ec4300e85300e8330002ac00000001016d22616122216121216101019d01015d0002b80002be0002c6005c13199c010002c80015430911610002a000000008916110916100d1530000000002ae211161209161001153001543199c01219c0100dc130002c40001fa000298004c13000116198c01000c130000002261912011910000000002ae0002c00801511c08110048530000000002ae00029800485300011608815100085300000000025201081d0002ba211161209161205161001543001173199c01219c0110115108115100dc130002bc1de81101285301295301291300d85300d95300d9130002aa00000001015d00012600016600e85300e91300e9530002aa000000005c1319dc01199c01001c131011510811510051730002a00491610015430000002261510002b6005c1319dc01199c01001c131011510811510051730002a00491610015430000002011512111612091612051610011730000000001580002ae01016d22616122216121216120616100013c01015d000126000114000122000252000166010c0d01081d01044d0002a400017a1de81119ec0121ec01,
  0x1040061d30002e82021512021911422912022911c28112028110002160001fa00e35300e39300e85300e89300017e0048931dc81100085300089308815110815114c29100435300000001015d00012600025200024c0001660061d3010c0d01081d01016d00011400012200e17300e1e300028820616121216122216100013c0021732261610002940002cc0125430124530002dc0001a000e85300e83300e95300e8930002de00d8130002e60002e42211612111612091612051610015430011731d9c011a6c01226c0100ec130002bc2261512011510000000002ae01016d22616101015d000126000166010c0d01044d0a11610911610891610015431d9c010994411a6c01226c0122644100ec1300ec430002ac00000001016d2261610002a00054530002e00002e20015430611611211610051730000001091610491610051730000000002ae01015d000126000166010c0d01044d199c011994411a6c01226c0122644100ec1300ec430002ac0000000002ae01015d00012600016601029d01019d00010c0001340012910011912261512262911662912261910002a800e35300e39300017e0048931dc81100085300089308815110815114c29100435300000001016d22616122216121216120616100013c0001580002da0611610a116112116122116100517300000001016d22216101015d0001260001140001220002cc012453212161012543000166010c0d0002d01e6c0100e8331a6c0100e853226c010002d800ec13000000010c0d1e6c010001580002ae01016d22616122216121216120616100013c00016601044d01015d0002c2,
  0x81d000c0d00021600014e0002fc00030019cc01198c010004630441611041610c41a10041730041e30000060000300003020003040003060048530008531c081100000000000600030200815d00013400881d00816d0000c800d8531c18111dd81100010e00985300500510916100d1730000000081ad00816d0451611051a10c51a100d1e300000000816d00815d0911610891610851610811510091730000000002fc00015d00016d00014e000216000c0d00019d00815d00013400819d00816d0044630441610040050004630001081d8c010c0191004853004893004c130000c80000d40000ee0002fe00d89300d8530c119100023e00010e000000008c0d00881d1c18111dd8111d9c01009c1300000000015d00016d00014e00044d1884410481610044630000000002f60002f800000000000200000e00009e0000ac00015d00016d00019d0001ad00044d0001740000000002ea0002f40000000002460002ec0002ee00029d000c0d0002f00002f200015d00016d00011800014e000256004453100151188441198c0100417300046304416100000001044d0002ea18a44101015d00012600016600009800e45300000001044d0002ea18a44101016d04a1610001660000a400e4630000000002ea00009600024800000001016d0002ea04a16101015d10a15100012600016600000a00e17300000001015d00012600016601081d01029d01019d00024a00024c00025200024e00025400000800001400001a00001e00002600003200003800004000004600005a0000a20000b00000ba0000c20000ca0000d60000de0000e80000f0000102,
  0x10c1a10001e300000000816d00815d000326111161109161101151001173121161121151000256100151000000008c0d00881d00844d00815d0002160002ae00032800000000025e00028400000000815d00013400819d00032200032400d1d30c11910cd1910d11910091d300000000032000031e00000000815d00013400844d00816d0491611894410002e200d56320916120944110816111016110416119844100056300000000815d0001340081ad00816d0002a02111612111a121115100021400000000815d000134008c0d00881d00844d00031a00517300031c00019200015600154300117300dc1300d853219c012018112011510002c20000000081ad00816d00815d2211612211a122115100021400000000815d00013400881d0081ad00816d00500504d1a100010e0011e31c18110611610611a100585300021422115100000000815d0001340081ad00816d00031000031400030c00d17300031604916105116104d1a11001711081711101710011e30001d30611a110c1a100000000031000031400030e0041530003120041d300000000816d00815d11116110916110115100917300000000031000030e00815d00013400881d0081ad00816d00d17304916105116104d1a10091730011e31c18110611a100585300d95300d9130d01a12218110002a800015000000000815d0001340081ad00816d0451611051a100d17300000000010600017100000000815d00013400819d00030a0c119110119100d1d300000000815d00013400819d00816d00010e00500500d17311116110916110d1910091d300000000015d00016d0001ad,
  0x100000040000ae00815d0001340081ad00816d00031800032e0003400451611051a10003040051732051612051a104416104816105016104c1a10001e30000000003080000dc0000b80000ec00032a0000ae00009400000400001000002e00003e0000c600002400031800033200415300819d00816d00815d00033e11116110916110115110d1910011730091d31211611211910002560001fa0000000003080000dc0000b80000ec00032a0000ae00009400000400001000002e00003e0000c600002400031800033200415300032e0000c000815d000134008c0d00844d0082ad00033400033600010e00014200033a198c0100033c2212a12214410442a1188441000463000000008c0d00033a00815d00013400881d00844d00019200015600183300dc1300d85321d8110002c200000021dc01221c0100183300000022116121116100117300000000415300815d00013400881d00819d1c18110c119100585300d95300d91300d1d32018112011910002a80041d30001500d019100000000415300815d000134008c0d00844d00819d00816d00445300454300d453199c011894410094530095430c11910002a021116121119100d1d30002560001fa00000000815d000134008c0d00844d00819d00033000032c00445300d453199c011894410094530c119110119100d1d300032400000000815d0001340081ad00816d0451611051a10003040051732051612051a110816111016110416110c1a10001e300000000815d0001340081ad00816d00446300417300032c0451611051a10003040051732051612051a1108161110161104161,
  0x815d00013400001200d1d300000000035800844d00035000034e0000a000816d00815d00013400010e00035404516100d463189441008c0d19dc01199c0100881d0000940000c60000ec001453009853009c13221811221c010002c200000000844d00035000034e0000a000816d00815d00013400010e00035404516100d463189441008c0d199c010003520082ad00015d00009400014200145322115100000000035400035200035000815d0001340082ad00816d00016d20516100014200000000035000034e0000a0008c0d00844d00500500d463199c0118944100946300000000035000034e0000a0008c0d00816d109161105161009463005005199c0100d46300000000815d00013400816d00023e08115100010e0000000003080000ec0000b80000e60000dc0000d20000c600004a0000440000040000940000ae00816d00815d00034200034c11116110916110516110115100034800117312116100000000815d000134008c0d00881d00844d00816d00034400034800034a22116100034621116120916100019200015600029000196300dc1300d85321dc010002c200000000815d000134008c0d00881d00829d00816d00028600517306116100000000815d000134008c0d00881d00844d00829d00014e0881610841610004630984410003460054530002861a144100000021115120115120915122115100117300000000815d00013400844d0082ad00816d00013a20516100014e0881610841612111512091512211510004630015430984412194410000000003080000dc0000b80000ec00032a0000c600003e00002e000024,
  0x9c00d453199c0119dc0100037400037600454311015110417101000510c1a100400500400700012e0080070000000002fa00036a01044d18a44101015d10a15100016600e5430095430000b600000000029d00019d00017e000c0d00819d0c119100881d1c181100021600036a00016601081d00815d000134198c0119cc01000c43000913009c4311015100010001ec430043931de81114c29100089300d8930000da01a893000000004453000453198c010000000002fa00036a01044d18a44101016d04a16101015d00012600016600035000815d000134008c0d0002fc18846100e4630044530000a800e45300946300009c199c0100d4530000000002fa00036a01015d00012600016600024c00025200e1d300000000002c01015d00012600016601016d10a15104a16101e17300000000035000815d00013400881d00829d00819d0003621c18110c119110119114129100035e00036600036800016d00019d0001ad00029d00018000001200d1d300000000815d00036200881d1c181100819d1011910003660002160001340c119100829d14129100035e0003500000100000240000c60000d20000dc0051d300d95300d85300d8932018112011912012910002a800017e0048931dc81100085308815110815100033600000000013400015d2011510000dc0059130000000002160001fa00025600000000035000815d0001340082ad00010e00035200035400035600035800021600035c0003600002560001fa00019d00014200035a00000000035000000600031000000000005800d3930000000081ad0003540c51a1000352000350,
  0x37c0002fa00815d00013400829d14129100819d0c119100d39300008000016d00014e000c0d00081d0001ad00019d00881d1c181100021600036a01015d00012601081d01029d0003500000e400038000024c00025200e39300037e00e91314229114e2910001fa0002141de8110041d30cc19100038400038600d8530002c20048531dcc1100089300d8930000da01a89300000020185100038200000000016d00014e000c0d00081d00819d0c119100881d1c181100021600035000815d0001340058530058930003820002c20048531dcc110008930000da01a89300000001a8530000d00000000000e400016d00014e00019d0002160002fa00036a01015d00012601081d01019d00035000815d00013400816d10a15100e9131c28111de81101a9130d219100037e00025000036400036c00031000d1730003700491610000000002fa00036a01015d00012600016600035000815d00013400d1d300e1d300005600000000029d0001ad00019d00016d0002fa00819d0c119100881d1c181100036a01015d00012600016601081d01019d00035000815d00013400018000d1d300005600036e10a15100e1d30c21910d219100037a00d9130000e400e91301a9131de81100000000081d0002160003781001511c08110049130000000002fa00036a01019d00016601015d00012600019d0001ad00016d00029d00018000815d00013400035000819d0c119100d1d300005600036e10a15100e1d30ce1910c219101044d18a44100014e000c0d000216008c0d00816d00010800025600036c00031000d17304916105116100037000037200e453,
  0x41632051612211612111612091610061e30040050441a100003620d1a10011e30000000002fa00036a01015d00012601029d00039000815d00013400829d14129100819d0c119100d39300007e00039200e3931422910001140102ad1462a100600514e29115629101a39300021600016601016d0003500081ad00816d10c3910cc3910041d300014e09015108815100016321216100800508446100012a0061b30061e30001320040090000500000360051d30041b300d1b300034422116121116120916104d1a10011e300000000815d00013400881d1c181100819d0c11910003960002160003500003940051d32018112011910003860001fa00d85300039810c1910cc1910041d30048930881511dc8110008530000000002160008931dc9110048530901510881510001d300000000d8930000da01a89300000000819d0c119100881d1c181100021600036a00039201015d00012600016601081d0101ad01019d01016d00035000815d0001342011d10001320058530058932121612121a12121910000ce0003820000d800014e0002140001fa01285300485301a8930041d32228111dc8110cc19100089300000001015d10a1510002520000000002fa00829d14129100819d0c119100881d1c181100036a00815d00013400037c00d39300038c00038e00038a00d9130003880000000002fa00036a01015d00035000815d00013400d1d300005600037e00036e10a15100000000008001029d01019d0c21910ce1910d21910d629101a39300000000016d00014e00081d0001ad00019d0002160001fa0002140041d30001500d0191000000,
  0xe39314e29114229115629101a39300881d1c18110001660101ad01016d0003500000e20003a82019110051d30058930001320000d82121612121a100016e00014e0003aa0000000003a6000216010c0d01081d0041d30cc3910d0391000193000150000200222c0121e8110128930000000003a60002fa00036a01029d00039000815d00013400829d14129100819d0c119100d39300007e01015d00012600039200e39314e29114229115629101a39300881d1c181101081d00e9131de81100039600039a0003a40000000002160801511001510c03910041d30000000002fa00036a01044d18a44101015d00012601029d00039000815d00013400829d14129100819d0c119100d39300007e00039200e3931422910001140102ad1462a100600514e29115629101a39300021600016601016d00035000844d00816d00010800039c0008930003981dc91111c91109c8510048930d03910001d30001930003a20051d300013220a44120a16118844100036400445300454300036c00e4530002a00002e200009a0003760002d40000000002fa00036a01044d18a44100021601015d00012600016600035000815d000134008c0d0081ad00816d00039e00036400036c00031000d17304916105116104d1a10003a020a44118844100445300454300e45300037600009a199c0100d4530000000002fa00036a00039201015d00012600016600035000815d000134008c0d00844d00012a0061e300645300003600009a0011e322144118844100445300454300d453009543199c010000000002fa00036a00039200016601016d0081ad00816d212161,
  0x2160003b60003b80041d30003bc20119120129100017e0000000049130002fa00036a00039201015d00012600016601081d01029d0101ad01019d00035000815d0001340059130051d30058930053930000e20001320000d800007e0003ba0d01a10d01912121a12221a120e1a12021910129130123931de81121e81121629100e8931dc8110cc29100089300000000491300036a010c0d01081d008c0d00881d0009130001501dcc0122281100025c0001b20000000003b600819d0c119100881d1c181100021600036a00039201015d00012600016601081d0101ad01019d00035000815d0001341081511101510003b00001d300091320119110c1a10059130058530051d30000e20000ce0001322021912121a12221910129131de81121e81101e8531dc81100485300000000819d0c119100021600036a00039201015d00012600016601019d01016d00035000815d00013400014e0901510881510001d30003b410c1912011910051d300005400013221216122216120219120a16120e1910121d300000000091300819d0c119100036a00039201015d000126000166010c0d01081d01016d00035000815d000134008c0d00881d0049130001501dcc0120181100025c0051d30001322221610001b20000000002fa00881d1c181100021600815d00013400819d0003a60003ac00591300d9132018112011910003b00001500003ae09015100000010815111015110c1910001d30000000041d30001500d03910000000003a60002fa00036a01029d00039000815d00013400829d14129100819d0c119100d39300007e01015d000126000392,
  0x1de8110000000003900002fa00829d14129100819d0c119100021600036a00815d0001340003c80003ca0001fa0003b00003cc00539300d3932012910003c00041d300439309015108815114c2910001d30000000002160001fa0003b001029d0d629101019d0d21910ce1910c219100007e00038c0123930e229100017e0041d300439309015108815114c2910001d300000000036a01029d0d629101019d0d21910ce1910c219100829d14129100819d0c119100815d0001342011910e219100539300007e0123930000000003900002fa00829d14129100819d0c119100021600036a00039201015d00012600016601029d01019d00035000815d0001340003c60801511001510001fa0041d32011910c02910051d300539300013200007e21219120219122219120e1912162910123930000000003b20003900002fa00819d0c119100881d1c181100036a00039201015d00012600016601081d01019d00035000815d0001340003be00d9130000e400e9131c28111de81101a9130003c20003c40003b02011912121910051d300013200000000819d0c119100021600036a00039201015d00012600016601016d00035000815d00013400829d0041d300439300014e0901510881512121610001d300013214c2910051d320129100000000819d0c119100881d1c181100036a00039201015d00012600016601029d01019d00035000815d0001340003c00051d30058930001320000d821219100017e22229120e29101289300000000829d00819d20119120129100017e0000000003b20003900002fa00829d14129100819d0c119100881d1c1811,
  0xdc130002c20000000002fa0003c000829d20129100881d2018111c181100036a01019d00819d0c11910003ce00038e0c21910d21910003d001044d00815d00013400035000d1d300005600036e18a44101016d04a1610ce19100039000021600039201015d00012600016601081d008c0d00844d00816d00439314c2911542910003930901510049131dc81100089300d8930000da01a8931de8110003d20003d400617300012a000196006c43006963006c2300000c0000be0000480000fa0003d8221161211161209161001543000192219c0100dc130002c20000000002fa00881d2018111dc8110008531c8c410003ce00815d00013400035000819d0c119100d1d300005600036e1c1811000216008c0d00816d00025600031000d1730491610511610003d621dc01221c010019630000001dc8110002fa00815d000134008c0d00844d0002c21d8c0100dc13199c0119dc01000192000376009c2322144100027c000c230000000002160002fa00881d1c181100036a01019d00819d0c11910003ce00038e0c21910d21910003d00049131dc81101081d1de8110003d200085301044d00815d00013400035000d1d300005600036e18a44100039000039201015d000126000166010c0d01016d008c0d00816d20a44120a16121ec011884410002560002c200454300036c00ec1300e54300d1730000f40000b404916105116100dc13009543199c010000000002fa00036a01015d00012600016600035000815d00013400d8530000d000e8530000000002fa00036a00039201015d00012601081d00815d00013400d9130000e400e91301a913,
  0x1320001fa22219100000001029d01019d0e21910e22910c01911402910043930000000002160002fa00036a01029d01019d00815d00013400829d00819d0c11911412910003900003ce00038e0c21910ce1910d21910d62910003ca0003de0003e21001510c01910043931402912012910e229100539301239300007e0000000002fa00819d0c119100829d1412910003ce00038e0003de00881d1c181100036a01019d0c21910d21910003d00003900003ca01029d0d62910ce19100815d00013400035000d1d300005600036e00021601081d0003dc00591300539300007e0123930e229100017e0003e01de8111e28110003960048931dc81100091300089311015114c2910043930000000000e20002fa00036a01044d18a44100021600039201015d000126010c0d01081d01016d00035000815d000134008c0d00816d0169130003d220a44120a161222811222c0100014e0002560002c200485300036c1dcc1100ec130002a00002e20009130008530000f4110151188441005c13004543199c0100037600000000036a00815d00013400d39300038c0000000002fa00829d20129100881d2018111c181100036a01019d00819d0c11910003ce00038e0c21910d21910003d001044d00815d00013400035000d1d300005600036e18a44101029d0d62910ce19100039014129100021600039201015d00012600016601081d01016d008c0d00816d0003c00003da11015110c1d10003930009131542911dc811004a9300da9300008601aa931de8110003d200485300014e20a16122116121116120916100012a000196001543199c01219c01,
  0x441610003fa0003fc00445300e45300009c000000198c0119cc01000c2300000001ac230000fc0000001001510002160003f00003f600029d0000000002161001510003f00002fa00036a00039201015d00012601029d01019d00007e0003f20003f40003ee0c21911422912022910063930000000002fa00036a00039201015d00012601029d01019d0ce19114e29120e2910063930000000002fa00036a00039201015d00012601029d1562910d62912162910063930000000c02911402910043930000000002fa00036a01016d01015d0001260001140001220003ea00007e0003e400039200016601019d00035000815d0001340082ad00816d0123930d21910003ec2121910061730061b300013200000c0000500051d30002a00002e200013a0e13910011730000000002fa00036a01019d01016d01015d0001260001140001220003ea00007e0123930d219110015100815d0001340003e400010e0002160003920001660102ad0101ad0003500082ad0081ad00819d0001fa0c019100038e0cd1910d11910d52a10c51a10e13910050050011b30012b30013a300517300006800008800008c00002a01617300e1b30122b32121a12121610041b31462a12062a104416105016104c1a10542a100e3a30003a30000001001510002fa00815d0001340003e400010e00021600036a00039201015d00012600016601029d01019d0003500081ad0003e60003e80c51a100500500517300002a0161732221912222910c01911402910043930000000002160002fa00036a00039201015d00012600016601019d00035000815d0001340051d300038e,
  0x3a600038c0c039100008000038e00e1d300e3930cd1910d11910c51a100001814229114e2911562911462a10050050091d300011401a39300517318944100012200040200002a00617321216100040e21ec0121ac01222c0100023200017c0058330001561e1c010000000002fa00036a01015d00012601016d00011400012200016600039200035000815d00013400010e00500500517300040200002a00e17300417304816105016104416100617301081d0004081de81100040a00040c1c081100489300485300040000000000881d1dd81100036a01081d1e18112228110018330002320000000002fa00036a01081d1de81101016d01015d00012600011400012200039200016600002a00617300815d0001340058330003fe0002320048532228111c08110000000002fa00036a01016d01015d00012600011400012200039200016600035000815d00013400010e00500500517300002a0061730004060059630003d200004801e9630048530009631dcc010000000002fa00036a01081d00881d1dd8110004040049131c08111e181122281121e8110018330002320000000002fa00036a00039201015d00012600e9130099130000e20000000002fa00036a00039201015d00012600881d00016d00081d000c0d1c081100491300489300485300040000e9130003d20000e41dd8110099130000000002fa00036a01081d00881d1de8110003fe1dd8110098930000da01a8930000000002fa00036a010c0d1dac0101081d1de81100035000815d00013400545301015d00012600016601044d005853005c2300038218a44100036c004173,
  0x20a44100009a0064530000000002fa00036a01044d18a44101015d00012600016601016d00016d20a16100009a0064530000000002fa00036a01044d18a4410003e400042200815d00013400010e00021601016d04a16101015d00012600039200016600844d1a144119844118844100045308015110015100042800500500042000041800046300417304416120a1610004240061730000000002fa0004260004100004120000000002fa0082ad1452a10081ad0c51a110015100021600829d00819d2212912211910003f00001fa0003de00038e00000000815d00013400035000816d00016d22116100000c0051730000000002fa00036a01015d000126000166008c0d00844d00e45300041600009c199c011894410094530000000002fa00036a01044d18a44101016d04a161000166008c0d00844d00e46300041a0000a8199c011894410094630000000003382091610000000002fa00036a01044d18a44101015d00012600016600844d00044d21944120944122144120a44100145300645300009a0000000002fa00036a01044d18a44101016d04a16100016600035000e46300d4630000a800000000815d00013400036a00035000036c00d1730000000002fa00036a00016600815d00013400035000e45300d45300009c00000000815d00013400829d00819d0cd19114d29100539300000000815d0001340082ad0081ad0c51a11452a10053930000001001510801510002fa00815d0001340003e400010e00021600036a00039201015d000126000166010c0d0102ad01029d01016d000350008c0d00881d00844d0081ad00819d0003f8,
  0x4a16101015d00012600039200016600815d00013400035000043a00015d20a15100012a00617300645300646300000c00009a0000a600043e00044000517322115120115100145300000000015d0002fa00036a01015d00012600039200016601081d01029d01019d00815d00013400035000881d00844d00829d00819d00816d04516100043600146300034600010e1a14411c18110c11911412910059530051d300539300002801695300013200007e1c28110ce1910d21910d62910003ca0123930003d00e22911e281100014c00011800000000815d00013400035000816d00043c0051730002a006116100154300000000816d00815d0003462051610000000002fa00036a01016d04a16101015d00012600039200016600815d00013400816d0003e400010e00043600043820a16100042c0061730014530004240000000002fa00816d00815d0001340003e400010e00043600036a01044d18a44100042200021600014e00043400445319844100042a00042e00145300000004516100500500000000014e0002160002fa0082ad0081ad00819d0004180002561001510041730441610501610481610004630005430004200003760c51a11452a100043000043200038e0001fa2111910004100004120000000082ad1452a10081ad0c51a100036a01029d0101ad01019d00815d0001340c21910ce1910d21910d62910c61a10003de0003e600013800013a2051a12052a104c1a10542a10003a300d3a300008c01a3a30000000002fa00029d0002500003f000038e0003de0000000002fa00036a01044d18a44101015d00012600016600044d,
  0x39200015d00012a00d54301081d01029d0101ad01019d18844119cc01000463000543000c430841611041610441610c41a11442a100026e00dc430041e30043a30002ae0000fe00d1e300006c00d3a3016c430161e300008c1e28110ce1910d21910d62910c61a10123a30000000002fa00036a01015d00012601044d18a441008c0d000454199c0100041601016d04a16100044600039200016600815d00013400035000816d0003e400010e00044a00043600041800041a00045600016d20a16100042c00617300545300000c00042421116120516100117300000000021600014e0002560044531001511984411884410041730004630441610000000002fa00044600815d00013400816d0004420004500003e400010e0004520004360000000002fa0004460004420004500003e400044a00044e00044c00000000036a01044d18a44100044600039200016601015d00035000815d00015d20a15100044800012a2111510055430000000002fa00036a01016d04a16100044601015d00012600039200016620a16100042c0061730014530004240000000002160002fa00036a01015d00012601044d18a44100044600044200041600043400014e1984410044530000000002fa00815d00013400035000041c00042e00545300000000036a01044d18a44100044600039200016601015d00035000815d00015d20a15100012a00554300154322115100000000815d00013400035000819d00816d11116110516101100510115110d19100010e00043600500700900700044400000000d00700d0050000000002fa00036a01044d18a44101016d,
  0xd89300d3930003d200047200017e0008530048931dc8110000000001181001910003f000000000815d00013400035000517300043c0000000002fa00046000046c00015d00036a00024c00044601015d00012600039200016601044d01016d00815d0001340003500082ad0081ad00014a00046a0881610901610841610984410001530005430c019100019100d5430000b600e54319a44101a5432121510521610061730061b30061e300000c0000500000360051730003460003040c51a12052a10001e300d1b304c2a10041b300000000015d00036a00024c01015d00012600039200016601019d00046800005400013222215120215121215120e1910121d300000000014a00415300010600019100000000044600815d00013400035000819d0004660051d30c11910cd1910d11910e11910011d300000000819d00815d22115121115120115120d1910011d30000001081611041610004630000000881610841610984410004630000000002fa00044600036a01015d00012600039200016601044d01016d000350008c0d0081ad00816d00815d04a16118a4410004541d9c01199c0100041600045800015d20a15100617300012a00000c00554300d54322115100034620115100041c00043c219c0100026604516100041a00045e09844119844100445300045c0000000082ad00035000036a00016600039200015d00012a0055432052a11452a10081ad0c51a100816d04516100d54300045a00045c00026e0044530005430881610000000001060001b100010a2051b10003440045430044631041a100400500000000035000036a000166,
  0x44601081d01044d01029d01016d00815d0001340003500461610521610001220001141422911c28110001c00068930069130000d80000e200047400545300047a00009a00024200000000047c00015d0004600002fa00044600036a01015d00012600039200016601044d01016d00844d00816d00815d00047000002a00617306216104616105216100047a22115121115120115121944120516100145300156300009a0000420125630002440000000002fa00046000046c00015d00036a00024c00044601015d00012600039200016601081d01029d01016d00815d000134008c0d00881d00829d0081ad00819d00046e00047000002a00047800617300013200047606216104616105216108844100013c1422911c28110001c00069130000e200047a2211512111512011510011d300191320d29120d1a10cd19114d2911ddc0121d81100011800d3930003d200d9130041530004720048531101a10009131dc81100000000036a00039200016601044d00035000554300556300012a00004201256319a44100000000015d01016d01015d22215120215121215120616100013c00000000015d0002fa00044600047000002a00036a00046000024c01015d00012600039200016601081d01044d01029d01016d00035000013200617306216104616105216100013c1422911c28110001c00068930069130000d80000e200047400554300556300012a00004201256319a4410000000002fa00046000046c00044600815d000134008c0d00881d00829d00819d2211512111512011510011d300191320d2910cd19114d2911ddc0121d811000118,
  0x16601029d0082ad00819d00536300535300003c01e36300001c0123530003632162911542910542a10003f00043a300e39300e3a300005e00007200d3930004120004140d11910d52a10093a30000000004880002fa00036a01015d21215120215122215100046000046c00015d00044601081d01029d00815d00013400035000881d00829d1c18111412912011510003d000517300535300591300047800001c01235300017a21629121e81100011800014c0000000002fa00036a01015d212151202151222151008c0d000486199c0100046000046c00015d00024c00044600012600039201081d01044d0102ad01029d00815d00013400035000881d00844d00829d00819d1a144121a4410001920004840000fe001453012c431c18110c119114129120115121e8110003d00051730053930053530002ae00047800013c00007e00001c01235300026e00014a1462a121629100015000e3930003f000000000015d0004600002fa00036a01044d01015d00815d00013400035000844d00047c00048222215120215121a44100048400545322115120115121944100145300000000009a0124530000000002fa00046000046c00015d00036a00024c00044601015d00012600039200016600815d0001340003500082ad0081ad00047e00014a00046a0881610901610841610001530c01910001910004800061730061b30061e300000c0000500000360051730003460003040c51a12052a10001e300d1b304c2a10041b300000000047e0002fa00046000046c00046a08816100015d00036a01015d00012600024c00039200016600013200047c,
  0x1015d000126000166010c0d01081d01044d01016d00844d00816d00815d22215120215100011400012200048800048a00048e00048419a4411dac0121ac010004221a1451000192001c130018530000fe0000f60000ce00ec4300ec1301285300e85321e8110002ae0002cc0002ac0000c400983300049021115120516100040400014c0000000002fa0082ad008c0d00048619dc0100048a00036a010c0d00046000015d01015d22215120215100048e0004841dac0100012600016601044d19a4410004221a14510018530000ce00e85321ac01199c01001c130000f600ec1300048800844d0001920000fe00ec4301081d01285321e8110002ae0002ac01016d0001140001220002cc0000c40098331452a121215100046c00024c0004460003920102ad01029d00815d00013400035000517300041200535300047800013c00007e00001c01235300014a00046a1462a100e3932162910881610984410003f00004530000000002fa00815d00013400048a00010e00048800036a01016d01015d000126202151000114000122212151222151008c0d000486199c0100046000046c00015d00024c0004460003920001660101ad0003500082ad00829d00145300945322115100517300047800013c00014a00046a2061a10881610901610841610984410004530c019100019100048c14d2911452a100500700900700d0050051b30051e300006801e1b300006a01e1e30041b30001e304c1a10000000002fa00036a0102ad00046000035000044600815d00013400517300013c2062a11462a101016d01015d00012600011400012200024c000392,
  0x35000044600815d00013400816d0003e400010e00043600517300002a00016600039201016d00011400012200e17300046000049c00025600024c01019d00038e0051d30000540003640003e821219120e1910121d300000020616121216122216100013c0000000002fa00036a00046000024c00044601015d00012600039200016601081d0102ad01029d0101ad00815d00013400035000881d00829d00819d00816d00015d00046c00049800043600010e1c18110c11911412912011510058930051d30053930059130000d800005400013200007e0000e22221512021512121510129130121d30003d01de81121e81114e29120e29120e2a120e1a100e8930002ae00e39300047200017e0048931dc8110009130008931101a114c2a10043930000000002fa00046000046c00015d00036a00024c00044601015d00012600039200016601016d00815d0001340003500082ad00829d0081ad0004920001320004960001140001220061730061b30061e300000c00005000003600517300034600043c0003040003302211512111512011510c51a12052a100046a0011d300d1b308816109016108416120d2910001530001e30001180c019104c2a10041b300000000015d0002fa00036a01015d00012600046000024c000392000166000492000132008c0d00048619dc0100044601081d01029d00815d00013400035000819d1422911c28110001c00068530000ce0004940004120051d30004140c119100d00500010e0090070050070000002211512011510018530000000002fa008c0d00048619dc01199c0100046000046c00015d00036a,
  0x2fa00044600816d00815d00013400049a0003e400010e0004360004a40051b30000680003500051e300006a00517300002a00036a00046000024c00038e00021601015d0001260003920001660102ad0101ad01019d01016d0004a02021910001fa0001080003b00004a62061612121612221610121e304e1a120e2a120e1a100e17301e1b30004aa0041730041b30901510004a80000000442a10040050000000cc1910c41a10001b300000000049a0002fa00044600036a00046000024c00815d0001340003e400010e0004a400038e01019d0004a02021910002160001fa0003b000010801081d2028111c281101029d20229114229100035000816d0004360051e300006a00517300002a01015d00012600039200016601044d0101ad01016d008c0d00014e0004a200e17304616105216104e1a10121e30041d30621a122244100017e0cc1910d01910c41a10003ae00e3930001d300400500e91300005e1884410000e200041200446300445300d9130004221d9c0119a4410094630000a601a46300000000816d0004360003500081ad00819d0cd1910c51a100d0050050070090070000000002fa00044600049a0003e400021600036a00046000024c00819d00025600036400041000038e00036e0004140d11910000180091d30000000002fa00035000044600815d00013400816d00049a0003e400010e00043600517300002a00021600046000036a01015d00012600039200016601016d00011400012200e17300049c00025600041000041200041400049e00500700d00500900700000000049a0002160002fa00036a01015d000126,
  0x2fa00044600049a0003e40004ae00036a00046000024c00815d00013400010e0004a400038e0002160004ba0004bc0001fa0004b000002a01015d00012600039200016601016d00011400049c00012200025600e17300000000036a01019d00819d22219121219120e1912021910004b60121d30000540000000004ae0002fa00044600036a00046000024c00815d00013400049a0003e400010e0004a400038e00021601015d00012600039200016600819d0001320004b60004b80001fa0000000002fa00819d00044600049a0003e40004ae00036a01015d00012600046000024c0003920001660001320004b600815d00013400010e0004a400038e00021601081d01029d01016d00829d0004b000002a0061730001220001141422911c28110001c00062d300689300691300685300007c0000d80000e20000ce0004b200014e0003b00041d30cc1910004b400017e21529120d2912212910012d300000022119121119120d1910011d300000000815d00013400010e0004a400021600044600881d00829d00d39314d2911552910012d32218110003ae00d9131dd81100985300989300039800000000021600010800044600815d000134008c0d00881d0082ad00819d00816d2211612111610018530011d31ddc0121d81120d2a120d19100d9130004aa0003b000015000416309015100000000816d00815d00013400010e00043600021600035000d17300025620516100041e0000000002fa00815d00013400044600049a0003e400010e0004a400036a00046000024c01015d0001260003920001660003500051d30004ac000132000000,
  0x29d00044d00025000014e0003640001fa0003b00004c20001801884410002fc0041d300d17300002c0044530004a800e17300042200d1b304616105216104e1a119a44100005201a1b31422911c281100e39300e9130000600000e400d39300d9131452a11d9c010094630000a801a4630000000002fa00044600036a00046000024c00815d00013400049a0003e400010e0004a400038e00021601015d00012600039200016601044d0102ad01029d0101ad01016d00844d0082ad00829d0081ad00816d0004ae0004ba0004bc0001fa0003b00004b000002a0004be1422912022910004c20003ba0004c02111612111a121117100014e00018000e1730041d300e3930cc39104616104e1a10562a100005e0001d300d39314d2911552911452a10004c61884412224412214410004c40012e30000000002fa0082ad00044600815d0001340004ba00036a01029d0004be20229100046000024c00049a0003e400010e0004a400038e0004ae0004bc00816d0002160001fa0003b00004c20003ba0004c02111610081ad2111a100018000039201015d00012614229100e39300005e00d3931452a100010800014e0041d30c41a100400501016d0004b000002a00016621117100e173046161008c0d01081d1c281100e9130000e200d9131d9c0101044d0044630044530094630004220000a619a44101a46300000000008a0122e30000000002160001fa0003b00901510d01910041d30000000002fa00036a01081d0004be1c281100044600049a0003e401015d00012600039200815d000134008c0d00e9130004040000e21ddc0100d913000000,
  0x24c00015d00816d0004ca10916100039000044d00029d00019d00844d18944104916101015d00012600039200016601044d01029d01016d0003500082ad00819d0004cc00025000038e0cd1910d11910d52a10004d01984410004d200d4630004ce0000a819a44100042200e46300045300012200047200011400939314229100008000e39300000000015d00016d00014e0002160002ad0002fa00816d0004ca04916110916100036a01015d0001260003920001660102ad0101ad01016d00815d0001340003500004630004640441610c42a11442a10041730043a300d17300002c0093a300e17300008e05216104e1a10562a101a3a30000000002fa0082ad00816d0004ca10916100036a00024c0004cc00025000038e0d52a100819d0d11910cd19100015d00016d00014e0002160003900002ad00029d00019d00844d18944101015d00012600039201044d01029d00815d00013400035000445300042200d45319a44100009c01a4531422910004ce0044630004aa00010800047200939300e3930000800000000002fa00844d0004ca18944100816d04916100035000d4630000a801a46300000000015d00016d00014e0002160002fa00816d0004ca10916100039000044d00844d18944104916100036a01044d0003500002fc18844100d4630044530000a800042201a46319a4410000000002fa00036a01015d00012600039200016601081d01044d01029d0101ad01016d00815d000134000350008c0d0082ad00816d00044600046000024c00049a0002160003e400010e0004360004a400038e0004c800038a00016d00019d0001ad,
  0x49130003ba1d8c010901510004530044531884410000000004dc0002fa00816d0004ca10916100036a01015d00012600039200815d000134008c0d00e9130004040000e21ddc0100d9130000000002160002fa00036a0004e200024c0004dc00816d0004ca04916110916101015d0001260003920102ad0101ad00815d00013400035000038e0051b30051e30001fa0004c200006800006a0001080003b00121e304e1a120e2a120e1a101e1b30004aa0004a80041b30000000002fa00844d0004ca18944100815d00013400035000816d0004e00004de20916100042c0054530000000002fa00036a01044d18a4410004dc00844d0004ca18944100816d10916100039200016601015d00035000815d20915120a15100554300012a0000000002fa00036a01015d00012600844d0004ca18944101044d18a44100041600816d04916100041a1091610004180003e400045600044a0000000002fa00844d0004ca18944100816d04916110916100036a01044d00015d00016d00044d0003900004da18a44100041800041a0004220004560000000002fa00816d0004ca10916100036a0081ad00024c0004d80004cc0004d40002500c51a100038e00000000015d0002160002fa00816d0004ca10916100039000029d00019d00016d00036a01015d0001260003920102ad01016d0082ad00819d0461611462a10004d600025600036400047200038e00e3930cd1910d11910d52a10000600093930000000002fa00816d0004ca04916110916100036a01015d00012600039200016600815d00013400035000d17300002c00e1730000000002fa00036a,
  0x42219a4410004ce01a54300017400446300038e1884411984410cd1910d52a10004630004640c42a11442a100439300e39300939300005e0000000002fa00816d0004ca1091610003e400036a0004e200024c0004dc0082ad00819d0004100004720003e80004140d11910d52a10093930000000004dc0002fa00816d0004ca04916100844d1894410003500054630000a610916100815d00013400517300002a0004f00004e200036a01015d000126010c0d01081d01044d01019d00819d01246301217319a4411dac0121a44121ac012021512028112021910004160002160003e400014e0004e40044530d11911884410004e60003721001511c08110049130000000004e20004dc0002fa00844d0004ca18944100816d04916110916100036a01044d01016d00815d0001340003502091610051730055630000420004ee20616121216122216101256300047819a4410004ec0000000004dc0002fa00035000816d0004ca10916100815d00013404916120916100517300002a0004e200844d18944100036a01015d00012600039200016601016d00617304616105216106216100047a0000000002fa00816d0004ca1091610003e40002160004dc00035000844d18944104916120916100556300004200554300815d0001340051730004e200036a01015d000126000392000166010c0d01081d01044d01019d01016d00819d00041600012a20616121216122216100049c0125631c281120281120219121a44121ac010004e40d11910004e60004ea1001511c08110049130000000002160004e8108151000453000372098441000000000216,
  0x13400035000881d00819d0055530054630000220000a60004fa0004f80461611462a12061a12062a10004fc20215122215101255319a44121a44100041601e46300046200046a20e1910004fe0002ae21e81100017a0059130002841c18111dd8110019130d11910051d30000540121d30000000004620041530044530004641984410000000004d60004f00002fa00036a0004e200024c0004dc00816d0004ca0491611091610003920001660003500082ad00819d00021600014e00025610015100041000417300041200041404416105016104816104c1a10542a10001e30003a300e1e300e3a30000360000720051e30d11910d52a10093a30000000004f00002fa00036a0004e200024c00816d0004ca10916101019d01016d01015d0082ad00829d00819d2121510521612121910002160003e40004d600025600036400041000038e0004140d11910d52a10093930013930004720e12910000000004dc0002fa00035000816d0004ca10916100815d00013404916100517300002a00844d1894410055430004f000036a0004e200024c010c0d01081d01044d0102ad01029d0101ad01019d01015d00819d0004f2222151222291222441222c012221a12222a12221910002160003e400014e0004f40001080002560004aa01a1731422911c28110004f60d119100038e0004c20003b00041d30cc1910001d31884410044530044630004220004ce19a4410000000002160001080004aa0004f000014e0002fa00816d0004ca1091610003e40004dc0000b400036a0004e200024c01015d00012600039201044d0082ad00819d0004e60004ea,
  0x2fa00036a01019d01015d00012601016d00050a00012200011420219101081d2028111c281100816d0004ca10916100815d0005002091510003e40002160004e200024c00819d1001511c08110001fa00491300038e0004e60d11910000000004f00002fa00815d0004ca00050020915100014e00816d1091610003e400021600844d20944100036a0004e200024c0004dc0491610003920001660102ad0101ad0003500082ad00819d0004d60002561001510041730441610501610481610005040005060005080004560005022061a12062a104c1a10542a10001e30003a300e1e300e3a300003600007200d1e30003040cd1910d11910d52a10093a30000000004e20004dc0002fa00844d0004ca18944100036a01044d00815d00013400035000042200d45319a44100009a01a4530000000002fa00815d0004ca0005002091510002160004f000025610015100816d1091610003e400036a0004e200024c01081d01019d00819d1c28112028112021911c081100036400491300038e0004e60d11910000000004d60002fa00816d0004ca10916100815d2091510003e400844d2094410004f00004e20004dc18944100036a01044d0102ad01029d0001340003501422911462a100050200045600042200d45319a44100009a01a4530000000004e20004dc0002fa00844d0004ca18944100816d04916100036a00016601044d00035000d4630004ce0000a619a44100e4630000000004f00004e20004dc0002fa00844d0004ca18944100816d04916110916100036a01015d00012600016601081d01044d0102ad0101ad01019d01016d00815d,
  0x1016d00815d0001340003500082ad00819d00045300046300046400041600d45300415300417319a44100009a0003e400d17300002c00e17301a4530461610521611422910001c000051c0051d300047a0004140d11910d52a10622a10093930c42a11442a10043930000000002fa00816d0004ca1091610041530003e400036a0004e200024c0082ad0081ad00051000051a00038e0041d30c41a10c42a12211a120d1a12152a10013930000000082ad00829d00819d0cd1910d52a10093930013932211912212910e12a100017e1442a10043930000000004f00004e20002fa00816d0004ca10916100036a01044d01016d00844d00815d0005002091512094410002160003e400014e00050a04616100050c00010800050e00042219a4410004ce0005160044631884411984410005140000000441610040050000000004e20002fa00036a01016d00050a04616101044d00816d0004ca10916100815d0005002091510003e400844d2094410002160004f000014e00050c00050e00042219a4410004ce01019d01015d00012600012200011420219101081d2028111c28110102ad0562a10101ad04e1a105216100024c0004dc0082ad0081ad00819d0004630004640441610005100004e60001500d01910004c200038e0cd1910c51a100051200008c0123a301a3a32222a10043a31442a10000000d52a10013a30093a30e12a10043a31442a10000000004f00002fa00815d0004ca20915100014e00021600036a0004e200024c00816d1091610081ad00819d0d11912111a100038e0c41a10041d3000000004453188441198441000453000000,
  0x819d0051d30004140c11910d11910d52a10005240013931001910e11910000000004dc0002fa00036a01015d0001260004e200024c00039200016600051800013200844d0004ca18944100816d04916110916101044d01029d01016d00815d0001340003500082ad00829d00819d0001180002162091510051730055430051d300002a0000b400012a0c11910cd1910d11910d52a10e129100617319a4410013930521610125430001c01622910000000004f00005200004620044631984410004641884410004630005180002fa00036a0004e200024c0004dc00816d0004ca04916110916101015d00012600039200016601081d01029d01016d00815d00013400035000881d0005221804510004fe0003e400045600d17300002c00e17304616105216101a1731422911c28110001c00069130000e20005240005100004e60049131c081121d8112218110019130000000004dc0002fa00036a01015d0001260004e200024c00039200016600051800013200816d0004ca10916100815d0001340003500082ad00829d00819d0051d30004140d11910d52a10093930013930003f00e129100000000052000446318844119844100051e0000000005180004e20004dc0002fa00844d0004ca18944100816d04916110916100036a01015d00012600039200016601044d01016d00815d00013400035020944100517300545300002a00009a00617300024204616105216100047a0000000004dc0002fa00036a01015d0001260004e200024c0003920001660005180001320004f000844d0004ca18944100816d04916110916101044d0102ad01029d,
  0x10015100816d1091610003e40005280004f000829d00819d0003640003a622119120d1910003f00013932152910000000002fa00815d0004ca2091510004f000036a0004e200024c00816d10916100819d0d119121119100038e0003640000000004f00002fa00815d0004ca20915100014e00816d1091610003e400052e00052800051800036a0004e200024c0004dc00844d18944101015d000126000392000166010c0d01044d00035000819d19a4411dac0100041600012a0004e600445300d5430d119121119118846100054300038e0004c200000000052e0005280004e20002fa00844d0004ca18944100816d04916110916100036a01015d00012600039200016601044d01016d00815d00013400035019846105846100445300417300041600d17300002c00e17319a4410461610004ce0000000005280005200004f00002fa00036a0004e200024c0004dc00844d0004ca18944100816d10916101015d00012601081d01044d00815d00013400035000881d00819d00046200052604416104816100051600046300010819844104017100445300041600d45319a44100009a01a4531c281100052a2091510003e410015100052c0049130004e60d119121119100038e0003640000001c08111d8c012218110001f20000000004dc0002fa00036a01015d0001260005180003920004e200024c01029d00815d00013400035000844d0004ca1894410005280005200004f000046200052604816104416100046319844100445300d45300009a01044d00041619a44101a4531422910001c000051600010800016600013200816d1091610082ad,
  0x39200024c26615126616126619126629126681100013400043600545300010e00009a01a4531c18110c11911412910001be1422911c28110058930051d300539301689300005400007e20229120219101e1d301e39300017e0003b00041d30000000000a601a4630000000002fa00815d00816d00844d00035000036a00013401015d01016d01044d0001660003920001260004ca1091610491611894410004dc0004e200051800052e00053c00517300554300002a00012a00617319a4410461610004ce00000000052e0005280005200004f00004e20004dc0002fa00844d0004ca18944100816d10916100036a01015d00012600039200016601044d01016d00815d2091510003e400014e00053a00050e0004b000025600041600002a00e17319a4410461610004ce0000000004f00002fa00815d0004ca20915100014e00052e0005280005200005180004e20004dc00844d18944100036a01015d000126000166010c0d01044d000350008c0d00881d1001510005300005380004ce19a4411dac010001b8000532000416006c430049130000be1c081122181100025c00015600022600dc430000000002fa00815d0004ca20915110015100816d1091610003e400052800051800036a0004e200024c0004dc01015d0001260003920102ad01016d0082ad00829d00819d0461611462a10004d60001c000053400053600038e0c01d10cd1910d52a10041930093930013930004722212910000000002fa00036a01016d0461610004d60005340004dc01015d0001260005180003920004e200024c0102ad1462a10001c000815d0004ca209151,
  0x4120051730051d30053630053a300007e00002a00005400013201e1d300003c00008c00055621216122216100049c0023632021912162a10003b00004aa00416300000000053e00024c0003920001660102ad01029d0101ad01019d01016d00054c0001082664412661612661a12662a11994411894410094630451611051a10c51a11452a10051730051d30053630053a300539300002a00005400013201e1d300003c00008c00007e00055621216122216100049c0123632021912162a10003b00004aa00416300000000025601e17300600505216104e1a10562a10001140123a31422912022912021912221a101e39300018000000000053e0003500002f80000a201015d00a46326615100023c00013408115100010e00000000054c00054000d46300054a00a4630000a200815d00816d00819d00829d00036a00013400043604916101016d01019d0101ad01029d00016600039200024c00545300010e00044600009a0c11911412910055430051d30053930000b400005400013200007e01e1d300054e0005500125430004842121912121a114229120229100018001e3930000002222912224412221a122219100050e00018001a45301e39314229100000021216122216101254300000000014e09015108815108446100016300000000054800445300050e18846119846100044300000000054600054400119100545300009410119100054200013600000000053e00010c00010e00545300043600009426616101016d00000000053e00819d2661910002f801019d00000000053e0055430000ae01015d01016d01019d01029d01081d,
  0x57200057626615124215124a15100815d00009800a45325a44125ac011dac0119a441000c0d08916108516100023e09116109944100917300011000058a0002fc00446319845119cc01000c43000c130000bc01ec43009c430000f201ec1319dc011ddc0100dc1300000000053e00056000057600056224215100011400012200815d0000a400057c00000000000800000a00016d00025600000000056000053e00056224616124215125215100a17300217300025626216100000008944118944100545300000000056a00056400053e24e19124e2a100057a00946300013a00000000400700400500000000445300045319846100000000056c00053e00057219a44125a44101e46309944100946300000011119110119100915300000000056000056e00056400053e00056800010c00013400015800119100129100815d26615125215124215125e81124e19125629100001400002600005a00295300a39300a1d326219126229100017e0003b00041d300000000056000012600000000055e00039200000000055e00016600000000055e010c0d00000000055e01081d00000000055e01044d00000000055e0102ad00000000055e01029d00000000055e0101ad00000000055e01019d00000000055e01016d00000000055e01015d0000000002f800036a00000000053e01015d00055a00013400815d2661510000a200a46300000000024c0003920001660102ad01029d0101ad01019d01016d00055400055200054c00054000010800055800a4630000a200816d0081ad0082ad00844d1994411894410094630004460451610c51a11452a1,
  0x3f001e39300d39300000000057600057400055e0163930001b800d393001c1300047222129100000000055e00056e00056c00053e00056000056200056400057400057600057224215100011400012200815d00015d0000a225215126215126615124a15100001e00255319a44101e46300002600295325e81100015825a4410000140021d324e1910000080021732461610000ca00009600024c20e19100013201645300059c0004b60002d400515300946310516100000000057600053e00056e00057225e81100015820119100014800000000059600059800000000057e00445318846100000008846109846100045300000000056200056c00057000057600057200056000056400053e00056e00815d0000a424215100011400012224a15125215126615100009800a45319a44125ac0101e45301e46300059200015d2621510000140000260021d300295324e19125e81100015800d453199c010094530094631011910051532018112011912051610002ae00046a00026e08816108045100015300000000056000056e00053e00056824a15124215125215126615100815d00021600054c00058e00010c00015800129125e81124e29125629100015200024000059000038a0005780000141001510003f00021d326229100000000053e00056024a15124215125215126615100815d00001600a1d300000000057000056c00057200053e00056000057600056224215100011400012200815d0000a426615124a15100009800a45319a44101e46301e45325ac0100d15300d453105161199c0100946300000000057000056000053e00056c,
  0x55e00056a00056200056800056c00056000056e00053e0005640005740005760005720005aa26615124a15125215126215124215100815d00015d00002600295325e81100015800001e00255325a44119a4410000140021d324e19124e2910000080021732461611462a100009600005a00024c18944110916100515320916120944100046200046a20e19120119122119121119120d19101639301645300139300d4532152910004fe00011800000000057600056200056000053e00056c00057224215125215126215126615124a15100815d00015d00001e00255325a44119a4410000080021732461610000a200011400012201e4630005a818944104916100d46300000000059e0005a40005a600000000019100010600000000055e00056a00056800056400056e00056000056200053e00057400057600059e25215100815d00015d00000826615124a15124215126215100217324616100059400002600295325e8110001580000140021d324e19124e2911462a100005a00024c00059a1001910005a20c12911412911011910051532012910003f001e39300d39300000000055e00057000056600056a00056e00057200056c00056000056200053e00056800057400057625215100815d00015d00000826615124a15124215126215100217324616100059400059a00059e1001910001140001220000a200001e00255319a44101e46300002600295325e8110001580000140021d324e2912462a12461a11462a10000f00001ee00005a00024c00010e00043600d463199c0119dc010094631051610c51a11452a10051530005a020e291,
  0x2461611462a10000f00001ee0000d60000ca0000ba00009600005a00024c0005ae0005a60005b60163930001b8016c430168930164530005b800014800d4530c12911412911011911c18112018112012910005b200d89300d39300dc1300047200017e00489300029821dc01219c01001c4300000000056e00055e00056c00053e00056000057600056200057224215100011400012200815d00015d0000a225215126215126615124a15100001e00255319a4410000080021730005aa00024c0000960000ca0000140021d30000260029530005ac0005ae0005b601646325e81100015824616100010e0004360005b400546300000000056200056c20616121a44100046a00046200000000056200056e00056c00053e00056000055e00057600057224a15100024c00015d00815d0000960000ca2661512421512521512621510000140021d300002600295300001e00255319a4410005ac0005ae0005a60005aa25e81100015825a44100000800217324616101645300d4530005b20011530005b01111610000002211612214410004fe00000000056200056e00055e00057400057000057200053e00056000056c00057600815d00015d00009624215125215126215126615124a15100001e00255319a4410164530000ca1dac010168530000de0169130001b80005a600002600295325e81100015825a4410000080021732461610000f00001ee00185300145300015600115321d81121944100d91321116100014c00000000056e00053e00056400057400057600057225e81100015824e19120e19100013201645300059c0054530004b6000000,
  0x21730021d30025530029531462a124616124e29124e19119a4411dac0125a44125e8110001580005c208916108516100023e09116109944100058a00010e0005c00c12911412911011911c181101639300012a01691300539300d9130015432011912018110a11610a14410005a600014c00000000057000056200056400056c00056000056e00053e00055e26615124a15125215126215124215100815d00015d00002600295325e81100015800001e00255325a4410000140021d324e1910000080021732461610000f00001ee00009600024c0005aa0005ac0005ba199c0119dc010005bc0005c00001b80005be001c130051531a144112116112119100046200046a00000000056420e1910005b600000000053e00056c00057400055e00057600057225a44119a44100015d0001320001b80164530004b6001c130094530005a60005b200000000056200056400057000056c00056000056e00053e0005720005760005740005ba0005aa26615124a15125215126215124215100815d00015d00002600295325e81100015800001e00255325a4411dac0119a4410000140021d324e1910000080021732461610000f00001ee0000de0000ba1011911c18110051532011912018110005a60005b6016c4301691300019200d91322116122144100014c00000000056a00056200056800056400057000056c00056000057400055e00057600053e00056e0005720005ac0005aa26615124a15125215126215124215100815d00015d00002600295325e81100015800001e00255325a4411dac0119a4410000140021d324e19124e291000008002173,
  0x3b00001080041d30004aa0cc1910044630001d318844100000000056800053e0005640005c424e29124e1910c129100057a0005d200000000055e00056000057600056200057200057400053e00056a24215100011400012224a15100024c25215126615100815d0002ad0000080000320000380161e30005d80021732622a12212a120d2a10011e300000000056a00053e0005720005741462a12462a10163632212a12152a100136300000000056000056a00056c00053e0005c400014e09116108916100021624a15124215125215126615100815d0005ce0004720002ad00058800025600050e00009600a17300a4532462a119a44125a4410005ca09944100000000056000053e00056824a15124215125215126615100815d00029d20129100001424e2912622910021d300000000056000053e00056824215125215126615100815d00005c0005c814129124e29125629100a39300000000057200057400016d22116100012a00154300000000021600014e0005c600000000053e00056c00057200057425a44109944119a44109116108916100044d0a144100012a0015430000000005720005740002ad2212a100012a00154300000000053e00056000055e00057400057624a15100024c00815d00005c01e39300d39300000000047200017e00010800050e0005160044631884411984510004630004641442a100439300000000055e00056000056a00056200056800056400057000056c00053e00056e00057200057600057424a15100024c24215125215126615100815d00015d26215100000800001400001e00002600005a0000de,
  0x24a15124215125215126615100217300255320616100058a21a4410005ce00000000056000056800053e0005640005f20005d40005c400021624a15124215125215126615100815d0004720001fa00001600a1d314e29124e29124e1910012910c12911011910005d200000000053e0005600005c400021624a15126615100815d00058800058600000000056000053e00056424a15124215125215126615100815d00019d20119100001424e1912621910021d300000000053e00056000023e0001100851610891610005d40005c400021624a15124215125215126615100815d0005ec00058a0005ee00059a0004720001fa0005e600001600a1d300000000053e00056024a15124215126615100815d00009800a45300000000056000056c00053e0005e20891610851610911610005da00023e0001100005d424a15124215126615100815d0005e000016d0000960005ea00a45319a44125a4410005d00994410000000005c40002160005e800047200050e0881510984410004530000000005c40005e60005900003a60005de08815109844100045300000000056814e2910005dc00000000053e00056e26281120181100000000056000057600056200053e00056c00057208516108916124215100011400012224a15125215126615100815d00044d0005cc0000a20000b00025432624411a24410994410a144101646300146300000000053e0005600005680005c400014e0891610851610911610005da00023e0001100005d424a15124215125215126615100815d0005d60005de00001600a1d314e2910005dc0000000002160003a60004c2,
  0xa1732062a10006040005e620e2910005fa00044d00058c00050e00000000055e00056200056600056000056a00057400057600053e0005682421512661512521510005c400021600815d00058824a15100060000025600a1732062a12462a12461a11462a100011400012200024c0005900004c20003b00041d30cc1910c42a10d42a10003a30003930002b300007001e3a300005c00a39300007601e2b32562910c12911412910005d20052b310d1a10552a10093a300000000055e00056000056200056800056a00053e0005660005740005760005c400021624215100011400012224a15100024c25215126615100815d0005d40005f20005f60005880005f408516100023e0911610005f00001100005fc0005900004c20003b00005fe00005c00a3931562912562912562a12162a10c12911412910005d200060000014e0003640041d300a1730cc1910c42a10d42912461a10003a30002b310d1a100007001e3a30093a300007601e2b300d2b30552a100000000053e00056000056224a1512421512521512661512061612221610021730000000003b00004c200021600017e0043930041d314c2910881510001d300000000056a0005f60005f400023e0001100005f20005f00891610005c40002160001080005d40811710005e620e2a10004aa0005fa00016d00044d00014e00025600050e00058c00000000053e00056000056200056c0005f40851610891610005c400021600815d00058824a15124215126615100001e0000960005f822216122244100014e0005c600050e00058a00a45300000000053e00056000056200056c0005c4,
  0x22219121629100235300000000056000055e00056400053e00056800057600057400815d00019d00001424a15100024c2421512521512661510006100021d32621911622912622910011911011910c11910001c014129100539300000000056800053e00056400057600057414e29124e29124e1910001c00012910c129114129110119100539300000000056000055e00053e0005640005680005760005740006020005c400021624a15100024c24215125215126615100815d00060c0001fa00001600a1d314e29124e29124e1910012910c12911412911011910005c800539300047200029d20e2910001c000000000056000056c00053e0005720005740005c400021624a15124215126615100815d0005880005f408916109116100060a00014e08815100016d0a11610006000000960005e209844100045300a45319a44125a44100012a09944100154300000000056000056c00053e0005720005740005f400023e0001100911610851610891610006020005c400021624a15124215126615100815d0006060005e200050e00009800a45319a44125a44100058a0994410006080005900004c20003b00041d30cc1910001d30002fc18844100012a00454300954300000000056000055e00056800053e0005640005760005740005c424a15100024c14e29124e29124e1910005e60c12911412911011910053930001c000016d00029d0002ad0005ce00000000053e00056000056a0005680005f400023e0001100911610851610891610005c400021600815d00058800010800060208117124a151242151252151266151000600000256000516,
  0x915300057a00062000058a0d11a11452a10005c800047200029d22229100004c0000960161b301645300058200145322129100000000053e00056024a15124215125215126615100815d00a17300000a00000000053e00056024a15126615100815d0000a400a46300000000056000056200056400056600056c00053e00061e00010c00010e00023e2621610005c40005f410015108015124616100021624a15124215125215126615100815d0005900001fa00019d2621910000080000320000a200a17300a1e30041730481610441610501610001e304c1a12621a100062008944126244125a44100a4630005ee00045600000000057200057400055e00053e00056000057600056224215100011400012224a15100024c00815d00019d00004c0006160161b300013200010c0005c40091530004b600057a0d11a10511a10051b300000000055e00056000056200057200057400057600053e0005640005c400021624215100011400012224a15100024c25215126615100815d00060200060e00019d00001400003200004c0006140006160161e30161b30006100005900021d32621910011911011910c11910051b30006180005f408916108516109116100061a00061c0041930cc2910d01a100019300000010815111015110c1a10001d300000000053e0005662621a10611a104d1a10011e30000000002161001510c029100419300000000053e00056000056400815d00019d00001424a15124215125215126615122219120e1910021d300000000053e00056000056400056800815d00019d00001a24a151242151252151266151000612,
  0x5c40002160005f60006320005900001fa00061800061400000000056800053e00056400062e0005c424e29124e19100129110119100d15300000000056000056200056600053e00056400062e0005c400021624a15124215125215126615100815d00010c00915300d1531111611111a100057a24616124e1a10005900001fa00025026219100000800217300000000056000055e00056200056800056a00056400056c00053e0005740005760005720005c400021624a15100024c24215125215126615100815d00061e00010c00010e00023e2461610005f408015110015100062600417300062a00445300062c00217300000800016d00019d0001ad00029d00044d0481610001fa04c1a10003f000045619844100001600a1d30004c300005c00062414e29124e2a124e1910000aa19a44125a44101e39301e4c30894410994410094c300057a0cd2a114d2a100d39300000000056200053e00056c00057600057200062a00061e00010c00010e00023e2461610006260005c400815d26216100062800045600044d2224412624411a24410000960164530894410994410a144100145300000000056000056c00053e00057600057200061e24a15124215126615100815d00009800a45319a44125a44101e45308944109944100945300000000055e00056000056200056a00056600056400056c00053e00056800057400057600057200062224e19124e29124e1a124e2a114e29100061e00010c00010e00023e0005f42461610005c424215100011400012224a15100024c00815d0000a400062419a44125a44101e463089441099441,
  0x25a44119a44101e45300d45318944125ac01199c010094530006340005f40005940005c400021600058800010800063200059000d15300057a2521510000140000ba0021d32621910004c20003b000064200014e0005160041d30044630cc1911884510001d300000000057000053e00056c00057225a44125ac011dac0119a441000600121161016c4300019200000000062e0005c400021600815d00063800016d00001400063a00063c00063e00d15311116100915300063400050e08815109844100045300000000056000056400053e0005680005c424a15124215125215126615100815d00010c0012910011910006320006342562910005900021d30002402621912622910005fe00000000056000055e00056400053e00056800063a00815d00016d0000080006000000140005c424a15100024c2421512521512661510002c820916100010c0012910011910006100006342562910005900021d30002402621912622910005fe00000000056000053e00056200815d00016d00000824a15124215125215126615124616126216100217300000000053e0005620005c400021600014e00445300050e19844118844110015100063400010c00010e0006300002c824616100062600417300045604416105016100063600000000056000057600056200056c00057200056a00053e00056600815d0000a400062e0005c400021624215100011400012224a1512521512661510005430000b200a54319a44125a44101e46318944100d4630050050452a10451a124e2a10005900041d300025000000800003200217300a1e32621a10001e30cc1a1,
  0x11400012224a15125215126615100064c19ec010006500001fa0005f40002c811116110516100057a00915324e1910021d322244126244101646300014822144121944100146300000000056000057600057200053e00056400815d00064800064600064000044d00009600001400062e0005c400d15324a15124215125215126615100061601645300064e00057a24e1912621910021d300000000056000056200053e00056c00815d00064800064600064000044d0000080005c424a1512421512521512661510002c824616100217326244120944100058400000000056000056c00057600057200053e00056400815d00064800064600064000044d00009600002600062e0005c400d15300021624a1512421512521512661510029532224412624411a244101645300064a0001fa26219100057a20944100058400000000056000056400053e00057000057600056e26615124a15125215100815d00064800064600064000044d00002624215100295300015200062e0005c400d1530002160005f40002c800057a2621910004c20003b00001540001500001f200020000000000056000053e00056e0005c424215125215126615100815d00015800063e25e81100001400001600015200038a00000000057000053e00056000056c00057200057600815d00009826615124215124a15100a45319a44101e45325a44125ac0100062e00d453199c011894410094530006320006340005900005f40005940006440002500002fc00000000057000057200057600056000056c00053e00056400062e26615124215124a15100815d00009800a453,
  0x65400065600053e00056210915108915100d17300a17304916124616100000000066600021610015100066400000000053e00056400819d24e19100001600a1d300000000065400055e00065600053e00056800024c10915108915100066000001800001600d1d324e1d100829d0c11910cd1910d11910d52910006620003f000939300065e00008015629100a3930000000005680005760005740d529100029d1622910e12910001c000139300000000065400055e00057200065600053e00056800057600057400024c1091510891510161d300a1d300d1d314e29124e2910c11910cd1910d11910d529100065e0003f000029d0e12910001c000139300000000939300065c00000000057600057401e39300008000000000065400065600057600057200057410915108915100545300546300517300554301645301646301617300012a00009c0000a800002c00016d00045600000000065400053e00056c00057200057410915108915100044d26244100012a20944118944100554300000000065400013400000000056000057600056600056400053e00056200056c00057200815d26615125215124215124a1510001140001220005c400062e00064800d15300064600064000044d0000080000140000a200065200a1d324e1a124e1910006321051a100057a00010e0002c800064e0050052461611894512094510021730054632224411a244101646300000000056000056200057000056400056c00057600053e00056e00057200815d00064800064600064000044d0000ca0000a200001400062e0005c400d153000216242151,
  0xd11a100939300000000057400057200057600005601e1d300000000057200057600057400002c01e17300000000056200057400057200057600011400012200068000068200002c01617300000000065400065610915108915100d17300066a04916100000a00816d00000000067e00019d00016d00021600025600036400066800000000065400057600056200065600053e00056800011400012208915100021600067400066c00014e00067c2461612461710002e200066a0002561001510006680006780041d32622910c029100000000057600056200053e00056800011400012200067400066c00014e00021600067600067a0002561001510006680006780041d32622910c029100000000065400065610915108915100d17300a17304916100000800816d00000000055e00057400057600056200053e00056400011400012200067400066c00014e00067200024c0001c00002161001510006680041d30001fa0c029126219100066e00000000065400065600066c0891510002160006700002e200025600816d00000a00a17300000000057400057200057601617300002a00000000056200056800056a00057400057200012214e2911562911462a101600500600701200700a0070001f400000000065400055e00056400053e00056800057600057400057200065600024c1091510891510002160801511001510006680041d30001fa0c029100019d2621912622910001320051d30c11910cd1910d119100066200000022119120119120d19121119121529100139300000000065400053e0005620006560891512621610002e2209161,
  0x10015100000000053e00056c00056218a44124a16104916124a44118944100065a20a16100014e00069e0002160041730045430006a000000000056c18a44120a44100065800000000056c00053e00056200069e24a44118944124a16104916118a44100065a19844118844120a16100054305016100000000065400056c00053e24a44118944118a44110915108915100d54300069c00000000057200057401e5430000b60000000045430005431984410000000005681402910003f000005c0006900cd2a10d52a100069600069414e29115629100a39300000000056400053e0005680c11910c129124e19125629100a39300000000053e00056e0005760006921c081100081d2628112228111e281121d8112218110000d601689300189300000000056e00053e000570000572000576000656004853004913004a130000cc0001520000ea1de81125ec0101ea1301e853009a1300d8531ddc0100000000056a00053e2562a124e2a100024000000000065400057600055e00056400056200056800065600056a00053e00011410915108915100021600024c00067200068422219122216122229100068c0006820002560003641001510003f000066600068800d1d30c11910cd1910d119100065e0d52a10082ad2562a124e2a100024000000000065400056200055e00057600065600056a00053e00011400067200024c0001221091510891510002160006860002562091710003641001510003f000066600065c0006880051d300068a0c11910cd1910d119100001600065e00a1d30d52a124e2a10000000081ad00829d0004140c12910d5291,
  0x9a9300008601aa9300000000056822229100066200000000065400055e00056400053e0005760005620005700006560005680001140001220006aa00068e2521610491610006ac25219100024c1091510891510002162091710006b000067400016d00019d00029d00081d00014e0002560003640c02910004721c081110015100068800485300499300489300d1d30c11910cd1910d11910006ae00065a19ec0100a8530003820000cc00d85300881d00068a1dd81100065c00989314e2910000da01a89300000000065400055e00053e00057600056400056200056e0005700006560005680001140001220006aa00068e2521610491610006ac25219100024c10915108915100021622219122216122229122281100036400014e0002560c02910004721c081100068810015100485300499300489300d1d30041730c11910cd1910d119104816105016100069a0006ae00554300069c19ec0100a8530003820000cc00d85300881d00068a1dd81100065c00989314e2910000da01a89300000000055e00056e00053e00057000057600057400024c18944100844d0000cc00006600a8531de81125ec0101e99319dc0100999300000000065400065600057200057600057410915108915100d17300002c01e17300000000065400053e00056200055e00065610915108915124a1610491610006a20006a800036c00d17300000000056200053e00069e24a1610002160006a620916100014e00025610015100417304816105016100069a00000000056c00053e00056224a44118944124a16104916118a44100021600065a20a1610002560006a4,
  0x199c0119dc010006ca0c01d10006c60c11910cd1910d11910c51a10006cc00081d1c08110048530049930006ae0000000005760005620001140001220000960000f800a4530044530003fc01ec23009c2300000000053e0005640005762521910002160001fa000250212191221191201191000196001c1300000000055e00056400065400053e00057600056200056c0005700006560005680006b200066c00014e0002160001140001220006aa00068e2521610491610006ac00025610015100417304816105016100069a0441610891510002e225219100024c10915100d54300069c19a44119ec011a2c010006be00829d00881d0006c200485300038200d8531c18110006c00006c60001fa0006181622910006c400025000000000065400065610915108915100068800d1d30000000006540005680005720005760005740006561091510891510002162222910001320001c000d1d300066e0001fa00000000065400056200055e00056e00056a00057200057600057400065600881d00829d0001140001220006aa00024c1091510891510002161c08110006b800081d2228112018111462a10001320001c00006c000d1d30001fa00061800066e0000000cd1910d11910006ba0000000006bc0048531c08111d8c011dcc0100081d000c430000ba00ac4300000000a8530000cc00000000055e00056800056a00065600024c00021600829d008c0d0d52910006b40006181402910c029100047200065e14e2911562911462a10006b8004853004a930003820006b600d8531ddc010000001c08111d8c0100081d00046300054000d463000000,
  0x2661610006e20006ea00068800024c04a16118a44100036c0006d600d45319944100945310115100d1730451610094630006ec00000000057201e4630000a800000000056200053e0006560006e22661610005440006e40006e600010e0004360050070090070006e800d1d30cd19100d00500000000065411115110d1910091d30000000006540006560006e20005441011510c119100d1d300000000056200056600053e0006560006e22661a12661611051610c51a100d1d300000000065400055e00053e00065608115100023c00010e00000000065400056c00053e0005620891510006d80006da0006dc0006de01a46300a46326644126616118944104916100d46300000000056204a1610006aa0000000000a40006d400816d04916100000000053e0005620461612461610006ac04916100000000065400056c00053e00065608915119a44125a44118944100d4530006d600000000057200057601e45300009c0000000006540891510000a80000a400d46300844d18944100000000056c2224411a244100065800000000065400055e00056400056200053e0005700005740005720005760006560001140001220006aa00068e2521610491610006ac25219100024c1091510891510002160006b200066c0002e200014e0002561001510041730481610441610006c80006ce000c0d262c01222c011a2c011e2c0121dc01219c011a1c010001320001960006ca00d1d3001c130c119100000000055e00056400056600056c00056e00053e00057018944125a44100844d1001512521a125219100024c0002160006be1de81119ec0125ec01,
  0x53e0005620891510006d80006da0006dc01a46300a46326644126616118944104916100d46300000000044d00015d00021600016d00014e00050e0002560002ad00029d00019d0005fe0005ce00070a00000000056200053e00056c0006540007060891510006d80006da0006dc00070801a46300a46326644126616118944104916100d46300000000053e00056224a16104a1610491610006ac00000000065600065400055e00056c00053e0005620006ee0006fe00070224a16124a44118a44100036c0006d600070408115110115100d45300d17319944104516100946300000000065600010e00945300023e19944100d45300000000055e00065600056200056c00053e00024c0006f00006880006fc00010e0006e800070000d1d300035000023e0000a424616100a46319a44125a4410006d60994410094530000000006fc0cd1910d11910091d300000000056200055e00056c00053e0006560006ee0000a80006f804616104a16101a46300024c0006f019a44125a4410006880006d60006fc00945309946119944100d4530000000006540811510006f200000000053e00056c00065619a4410006d625a44100010e00945300023e19944100d45300000000056c00055e00053e0005620000a80006860006ec18a44119a44100024c01a4630006882461610006f00006f60000000006540006f40911510811510851610091730000000006560006f200010e0006e800043600d1730000000006540006561011510c119100d1d300000000053e00056424219125219100066600000000053e00056200056c00055e000654000656266441,
  0x4d1a10552a10093a300072800000000057401e3a300008e00000000065400065610115100029d00015d00021600016d00014e0001ad00061c0041d30d429100019d0cc1910c41a10002b30007200007240c129100d19300000000055e00065400056800053e00057400057600056e00065600029d00015d00021600016d00014e0001ad00061c0041d30d429100019d0cc1910c41a10002b300072010115100024c00038a00070c0c119100071a00065c14229114e2911562910007220000e000007600a2b32668111c181100d91301e9131de81100039600039800d85300038200000000065400057400057600056e00065610115100019d00015d00021600016d00014e0001ad00061c0041d30cc19100038a00881d1c181100d9130000e401e9131de81100038400039600038600039800d85300000000053e00056800829d24229124e29125629126629100007600a2b300000000065400065608115100023e00010e00000000055e00056200056400056800053e00056c00070e00024c00071000068600002c04616105216101a17324219114229124229100065c00071a0006fa00071800844d2664410000a400a4630000000006540006561011510c119114129100d39300000000065600010e0006fa00071200071400d46319944100946300071600a4630000a40082ad0004a41452a100d39300000000056600053e00056a0006562661a12662a10c51a11452a100d3930000000000a801a46300000000065400011c10d19110516100044400500700900700000000065600065400d17311115110115110516100917300000000065400056c,
  0x55e00065400065600056200053e00056400056800024c00071e0007341091510006da0006c60491610007200cd2910d52910006ac00d1730c129105216100002c01a1732421911422910d119100065e00000000055e00065600024c0006880006ea0006f00006fc0007000006e800d1d300000000056200053e00056c00065400056600055e00065624a16124a44118a44100036c00070800071e0006d60007100007040451611011510007300006880c11d10c61a100038c00d19300072000071a00000000065400065600053e0005641011510006e60006fc00d1d300030c24219125219100005c00069600000000056200053e00056c00055e00065600044d00015d00021600016d00014e00050e0002560001ad00070a00025000061c18844100454300072c24a16124a44118a44100069e00036c00071e0006d600069c00071000d45305116119944100954300000000055e00056200056c00053e00056400056800065600029d00015d00021600016d00014e00044d00050e00025600070a0001ad00061c0041d30d429100019d0cc1910c41a10002b300070c00024c00070e00072a00816d2461612661612521610005880000a400072000a46300a17319a44125a4412421911422910006d600065c00071a00945309944119944100d45300000000055e00065600056200056600056a00053e00024c00019d00015d00021600016d00014e00044d00050e00025600070a0001ad00061c0041d30cc1910c41a10004c200029d0d42910003a300070c00071e00071c00043605116104516100010e0007260461611462a12461a12462a1,
  0x19d00015d00021600073a0001fa0006c600068800029d0004720006f00006fc0cd1910d119100074000009800a45314229124229100065e0d529100000000055e0006540006560005680006d808915100024c00829d00844d0d529118944100065e00d45314229100009c01a45300000000055e00065400056200056c00053e0005740005760005720002fc00019d00015d00021600073a0001fa00024c00068800029d0c029114029110015100016d00014e00044d0006ea00073400035009115108115100071e25216100073c0042b304017105016100045600069a1804510000b200455300a54300002019a44125a44101e55309944100955300000000065400055e00056200053e00065600056800019d00015d00021600073a0001fa00073400071e25216124616100024c0006880006ea0006f00811510006e80911510091d300070000035000029d00047210015100016d00014e0402b100072000417314d29100000a00d39300a17300065c14229100000000055e00056200056800056a00056600053e00057400057600065400065600015d00016d00014e00021600044d0002ad0001ad00019d00010800025600050e00051600070c00072e0002fc0044630005de1984410004630004641442a10c41a10042b30043a30043630041e30041b300073200024c00068800073600816d24616126616125216100058800004e00007000003a0000340007200006f000a17300a36300a1e30006fc1422910562a12562a124e1a101e3a301e1b30007380006c60007340006e809115100d1b30091630451a10000000cd2910d11910c52a1000512,
  0x5640d219100000000056400053e24e19100000000056420e1910000000005640ce19100000000056400053e2421910000000005642021910000000005640c219100000000065600d19300000000065600519300000000056200053e26616100000000056200053e26216100000000056222216100000000056206216100000000056200053e25216100000000056221216100000000056205216100000000056200053e24a16100000000056220a16100000000056204a16100000000056200053e24616100000000056220616100000000056204616100000000056022215100000000056021215100000000056020a1510000000005602021510000000006542211510000000006541211510000000006540a115100000000065421115100000000065411115100000000065409115100000000065420915100000000065410915100000000065408915100000000065420115100000000065410115100000000065408115100000000055e00053e00056200056800024c00019d00015d00021600073a0001fa00029d0004720c029114029110015100016d00014e00044d00073e0006c60007440004560401710006da0042b30041e300073600072000816d2661612521610cd2910d52910c12910000340006f000a1e30d119114e29100065e00000000065400055e00056c00053e00065600056800024c00019d00015d00021600073a0001fa0006c608915100068800029d0004720006d80007422664410005442662910006e61894410cd1910d11910d529100d45300065e00009c01a45314229100000000055e00053e0005680006d800024c,
  0x56c00053e26644100000000056c00053e26244100000000056c22244100000000053e00056c25a44100000000056c21a44100000000056c19a44100000000056c00053e24a44100000000056c20a44100000000056c18a44100000000056a00053e2662a100000000056a00053e2622a100000000056a2222a100000000056a1622a100000000056a0e22a100000000056a0622a100000000053e00056a2562a100000000056a2162a100000000056a1562a100000000056a0562a100000000053e00056a24e2a100000000056a20e2a100000000056a04e2a100000000053e00056a2462a100000000056a2062a100000000056a1462a100000000056800053e26629100000000056800053e2622910000000005682222910000000005681622910000000005680e229100000000056800053e2562910000000005682162910000000005681562910000000005680d629100000000056800053e24e29100000000056820e29100000000056814e29100000000056800053e24229100000000056820229100000000056814229100000000056600053e2661a100000000056600053e2621a10000000005662221a10000000005660e21a10000000005660621a100000000056600053e2521a10000000005662121a100000000053e00056624e1a100000000056620e1a100000000056604e1a100000000056600053e2461a10000000005662061a10000000005660c61a100000000056400053e26619100000000056400053e2621910000000005642221910000000005640e219100000000056400053e252191000000000564212191000000,
  0x57200057601645300000000065600d453000000000656005453000000000576016a9300000000065600da9300000000057600057201e2d30000000005720005760162d300000000053e24e2d100000000065600d2d30000000006560052d300000000057601e2b30000000005760162b300000000065600d2b30000000006560052b30000000005760005740161b300000000057400057601639300000000065600d39300000000065600539300000000057600057401e1b30000000005760005740161b300000000065600d1b30000000006560051b300000000057400057201656300000000053e24a56100000000057400057201636300000000057400057201e1e30000000005740005720161e300000000057200057400057601695300000000065600d9530000000006560059530000000005720005740005760163530000000006560053530000000005740005720005760161d300000000065600d1d30000000006560051d300000000057600057200057401617300000000053e25217100000000065600d17300000000065600517300000000057000053e266c010000000005701e2c0100000000057000053e25ec0100000000057021ec010000000005701dec0100000000057019ec0100000000057000053e25ac010000000005701dac0100000000057019ac0100000000056e00053e26681100000000056e00053e26281100000000056e22281100000000056e1e281100000000056e00053e25e81100000000056e21e81100000000056e1de81100000000056e00053e24281100000000056e20281100000000056e1c2811,
  0x3e600000000065600039600000000055e00038c00000000055e00036c0000000006540003460000000006560002e20000000006560002d40000000006540006560002d20000000006540002b60000000006560002a000000000065400028400000000065400026600000000065400032800000000055e00024c00000000057200057600023a00000000053e0005700001ee00000000055e0001d800000000057400055e0001c40000000005740005760001c000000000053e0001be00000000055e0001b800000000055e0001b400000000057000056e0001a000000000056e00057600057000053e00015400000000057200056e00065600053e00057600014800000000057200065600056400056000057600014600000000057200065600014000000000056e00065600057200013e00000000065600013a00000000057200057400057600013200000000057400057200012a00000000056200012200000000065400011c00000000065400011a00000000057600011400000000065600010e00000000057601ec1300000000065600dc13000000000656005c13000000000656005a1300000000057600057401e91300000000057400057601691300000000065600d91300000000065600591300000000057601e89300000000057601689300000000065600d89300000000065600589300000000057600057201e85300000000057200057601685300000000065600d85300000000065600585300000000057601683300000000065600d83300000000057201ec43000000000572016c43000000000572000574016543000000000572016463,
  0x85c00090a00829d0007d600024000000000071a14d29115529100939300000000015d00016d00014e00021600029d00073a0c02911402910042d300019d0001fa0004720001ad0008d60006880009020009040006fc0009060009000006ea00073400073c0007000006e80091d300035000071e0042b314d29100076c00077804816104416105016104c1a100085c0001e300065c0000340007c000a1e30000000009040008d60006880007540007560d119100083a00000000079e00078a00079600066600000000829d0007be0007c40007cc0007d600007a00a2d30000000008d600019d00015d00021600073a0001fa0006c60007460006dc00074e00029d0004720cd2910d529100065e0093930007ba0007c00007c80007d80000800008ac01a3930008b20007780491610008fe00080818944100d46301a4630006ec00081e0000000008d600019d00015d00021600073a0001fa0006c60cd29100029d0004720d529100065e0007d80007ba00016d00014e00044d1001510007440044531884410008fc00417305016100069a0007460006dc00075000074e0c029100081d1c081100499300485300a4630006ae0007fe00d54300069c0000000008d600019d00015d00021600073a0001fa0006c600029d0004720c029114029110015100016d00014e0401710006da0042b30041e300073600072000816d0007800007780cd2910d52910c12910000340006f000a1e30d11910007c000065e00000000065600058400000000055e00056c00057600055c00000000056200049c00000000065400049400000000055e00047800000000055e,
  0x91c1dd81100089c0008ee0008a000082600000000091a00019d00029d00073a00047200091800075600015d0002160001fa00090800077200071e00083a0006880008ec00085c0007c600078600078c0007920002400007d615529114d29100016d00014e00081d1c08110048530000cc0009160c0291140291004a930098530006b600089000082600000000091800091600090800077200071e00081d00073a1c081100019d00015d0002160001fa00029d00047214029110015100016d00014e0d11d10d11910006ea00819d00079000078a00079600005c0002400006900006960007c80d52a100069200000000091600090800077200071e00019d00015d00021600073a0001fa00029d0004720009100009120c11910cd1910008aa00d0050004360009140007000004a400900700071200068800500700078c0007920007c60008ec00071600024000000000090800076e00044d00015d0007080006a80000000007ba0007be0007860d529100065e00000000091000019d00029d00073a00047200819d00079e00078a00079600005c0006900006960cd2a100919300000000090800077200071e00015d00016d00014e00021600029d00073a0c02911402910042d300019d00047200090e00819d00079e00079000078a00079600078400007a00024000074a0007c80007cc0007c600919300087214d29100086c00000000090800077200071e00090c00074a0007501051610008aa00500500071200000000090800077200071e00019d00015d00021600073a0001fa00029d00047200083a00068800078600078c0007920007c60008ec,
  0x2012912018110002160009280009260008ea00071005116104516100093000093200093600014e00092a0007fa00093400000000047200017e00092e00489310c1911dc81100089300000000054400071a00092c01a3930007ac0001740006ea00068800000000069c0095430000000006ec00946300000000047200017e00439300489314c2911dc81100089300000000071a0008ec00000000092220129100054420119100074c0007f60000a200004000085000087e0005ca0015630094632214410005ce0005de00071a0006ea0008ec0008b60000000007f80007720007702111610005d00000000002160003640002560c01d11c081100489300000001aa9300aa930005440007d60c119114129100087400000000015d00019d00029d00021600073a0004720001fa00090800077200071e00091800075600091a00083a00078400068800078600078c0007920007c60008ec00092000071a00829d0007d600024000000000091a00019d00029d00073a00047200091800075600015d0002160001fa00090800077200071e00083a0006880008ec00085c0007c600078c0007860511610009160007f80c029114029100081d1c0811004a9300016d00014e00485310015100044d00091e00829d008c0d00041814d29115529100417304816105016100069a00069c00d54319dc010098530006b60000d000089000082600000000019d00015d00021600073a0001fa00091800075600090800077200071e00091a00083a0006880007c600079200078c00078600029d0c029100081d1c08110048931001510049130004720000e000024000081c,
  0x7d600a89300ac1300289300081600082c0007d40002ae0009480009360002400007920007960c119100094a00074c00092800014e00094c00083a0001fa0003b00002980041d30001160cc1910008930000002011d10006880000000009220007960c11910007920009480007f800077200074a0007480008380008be0006880007620007fa0007700007f200036400014e0008ea0007100005de04516100093000000000074a00074800079c20119100093e0c11910008380000000009220008100000d600074a0007480c12910008ee00094000289300081600094400079c20119100093e0008380000000009220002ae0c12910008ac0008b200001400007400074a00074800078400094200074c20129100092800093600093c00014e00071a00092c00083a00065c0001fa0003b00007d80007f00041d300a2b30cc1910d42910c42a10002b300000000092200074a0c12910007840002ae1412910008ac0008b200000800001400001a00074800083e00083800093a00093600093c0002400007620008be0000000009220008100c12910008ee1412910008ac0008b20000140000e800001a00074a00074800054400093800083e0008380008a2012a130008160002ae00093a00093e00093600093c00092c00076200083c00000000092200079a0007980008b60000000002ae0007f800077200074800093600092c00083c0006880007fa0007700007f200036400014e0005de0008ea0007100009300451610000000007d20007d000084000000000092200081c0005440007f80007fc0007720008ac0008b200005a00074800074c201191,
  0x8100008140008a01c181100089c00000000074800081a0008180008161c181100088e00088a00000000074a0007480007d400093a14129100083e0000000005a60c01911c08110048930004720009640000000009220009480c01910000ca0005a600074c0005e400095c0801511c081100047200485300489300095e00096200096400000000096000078a0007ba0007be00078600065c00071a00000000078c0007c00007c400079000065c00071a0000000009220000d600095400a8930007c80007cc0007c600054400065c00071a0000000007480008100008140008901c181100088c0000000007d420129100000000074c00021600095800050e0881510984410004530000000009220007f80007fc0007720000080000b000074c0002160007480007fa2214412194410008360008800009280015430002560511610007100000000006d600087a0000000009220000d60000841402910c02911c0811004893004a9300a89300092400081c1c18110000000007720007fc0007f80008e20451611994410008500009300015631a144106116100046a0004620000000009220008200008100008ac0008b20000080000f00000d60000ca00074a00074800094e00088c1c181100081c0008c400a85300a89300ac1300081600082c0009480007fc0002ae1994410009440007d400093600024000079200079600094a0c119100074c00092800094c00014e00083a0001fa0003b00002980041d30001160cc1910008930000000009220008200008100008ac0008b20000080000f00000d600074a0007481c18510003820007fc199441000946,
  0xde00074a00098200089c01a91300079200079600094c0c11910006fc0008ee0001fa00097c0048130008131dc9110000000009220008ac0008b200074c0005a60000f00000d60000ca0000ba00074a0007481c181100081c00a8930028930001520009700005e400079200079600010800094c0c11910006fc0004c20003b000097e0009800cc1910008930003980001d31dc91109c85100a8530007fc0007f80006de00095800095a188441000956004c43004c1319944100088400ac13009c430008221ddc010000000009220007ae00077800079200004c0000320041d300014e0881510080050007762091612211612111612051610001630008480008560011e300400904d1a10041b300085400000000082000082c00ac13000298004c13000116000c13198c0100000000092200097400074c0002ae0000de1c19110008a001a91300079200079600094c0006fc0001fa0003b000097600097a0003980cc1910048930041d31dc8110881510008530000000008ac0008b200074c00074800088c0003820007fc0009780007082094410006a80000000007f80008ac0008b200074800095a0009500009560000000007960007920007c80007cc00065c00071a0000000009220002ae0000f00000de0000d600074a0009721c181100089c0008a000080a00082001a9130007960c11910008ee00093620129100095c0007d6002c130000000002ae00080e00081c00a89300289300093600095c0000000009220000de0000ca00001a0009480005a610019100096600096a00047200096c1c081100491300096e00096200096800000000074a,
  0x8b60009a000000000092200816d00076c0007800007780007720000080021730000000009220006740007620008f200000000092200074800088a0000ce00099800074a0007660007620007640128530008d600081200099e0008380008920000540121d30000d80009620007c200099a00099600078e0000000009220c11910c129100819d00079e0007cc00001a00235300000000092200881d00081400081c0000de00291300000000092200099800074a00074800084200089400002801295300089800082600000000092200074a00074800078a0007ba0007be00080a00080e0007860008ca0c11911412911c181100083800089200085a0008b600089800065c0007bc00080c0007880009960000000009360001180000000005a600074a00074c00099200078a0007ba0007be0007860c119114129120129100094c0006fc0001fa0005fe00085c00065c00000000074c0005a600098e00098c0009900001fa00000000092200098e00098c00074c0000f00009860009840007c40009622012910005fe0000000009220005a60000d600005a00074a00079e00079000079600078400a89300289300069600095c0005e40009360000000009220005a60000d600005a0006fc00068800078c0007920007c600098800098a00a89300289300024000095c00093600000000078c0c11910005a60007d600081c20129100092c1c18110009360008ee0000000007c600079200078c2018110005e400081c00239300000000074c0005a60004c20003b00009130049130001501dcc010005e40001f20008d2221c0100000000092200074c0005a6,
  0x7fe0008200008220008020008140008120008c600088200089e0008d80000000cd2a10d11a10c52a10005120000000009220000540121d300000000074a0009a600000000092200078a0007ba0007be00080a00080e0007860008ca0009980007bc0008cc0008b60008960009b00008920008381dd81110d1910018930000000009220008ac0008b20006740007620007640007da00013c0000000005a60002160009b200094800079c00077e00077a0008aa0004360009a200083000066c0007120000000009220005a60002160009b200074c0007520009b40009a200076800076e0007740008d600013c0008f20008b600078a0004b600000000092200043c0008da0008e00000320007a40007ae0007b80007aa0007720021e30000000009220002160009ae0009a200076800076e0007740008d600013c0008f20008b600078a0007ba0007be0009980008cc0009b000083800075600075010d1910011d30000000d11910cd2910d52910013930000000009220009ac00075600074a0007500004460011730000321051611051a100076c0007800007780007720007aa0021e30000000009220002160008300009aa0007720007fc0007f80007620491610511610008b40055430015431994410000000009220008300001180008d60009a80007ba0009980007bc0008aa0008cc0004360050050004120007800007780452a10000320007e200076c0021e30000000009220008300005a60002160008ac0009a40008b204516104916105116100117300046c0000080009a60007940008be0000000009220008d600099e00099c0008381c1811,
  0x1fa0007340000000009220008ac0008b20006860006740041730481610007700008f60000000004360009e800000000071000083200075000000000074a0c119120119100094c00083a0001fa00000020516100041e00000000026e0009a20000000009d60009da00000000074a0801510009dc0007920007960007940c11910001fa00083800068800000000092200074a00099c1c181100088a00089a0000ce00017a00095e0008120048531c081100000010015108015100078a0007ba0007be0007860009980009bc0c02910003f00041d300065c0006880009b000083a0006c60006e80000000009d60009ba0009d400000000092200078a0007ba0007be00080a00080e0007860008ca0009980007600008cc0008960008b60009b00008920008381dd81110d1910018930000000009a40008de0008e60009d200074a1051610011730000000009220009a40008e60008de0008ac0008b20008300451610011730009ce0009d00008be0008340000000009220008bc00099c0000ca0000de1c18110008ba0000000007620007640009be00000000092200021600075c00075e0005a600011800078a0007860007bc0e11910008b60008380000000009220002ae0002160008ac0008b200067400076400081200099c00017a0008dc0000000009220005a600011800078a0007ba0007be00078600066e0008cc00000000092200021600075800074c0002ae0001180007bc00076400081200099c00017a21d8110019130000000009220002ae0002160082ad0007f60007ea0007e20007dc0000900000920000ba0000de0000f00026a3002aa3,
  0xcd2910d11910003f00009140000000009220801511001510009ec0007bc0007880c02911402910003f00001fa000a0e0481610041730042b30006860008ea0007360007680007740007a600816d0007800021e30000320000000007880001fa1001510007bc0003f00007860007be0007700009ee0009060006c60cd2910009140000000004360009ea00083000417312116104816100000000092200074a0009980009de0008ac0009d00008b20008be00083400000000092200026e00075c000a0600083000002a0009e200076800076e0007740008d60008f20121730008b600078a0007be0009980008380e11910e12910cd2910d11911001910003f000091400000000092206116100816d00076c0007800007780007720009a40000320009980021e30008aa0007e20050050452a100000000077e0009e400000010015100097000095c00819d00829d0003f00009e600092c00000000026e00074c00077e00077a2051610009a200041e00000000077e00066c0009f600000010015108015100079a00077c0008040001fa04816118844100417300445300446300070a0000001001510009480009700009f40001fa00819d00829d00068800092c0008f000000000092200026e00076600077e00066c0009f60009480009700009f410019100819d00829d0008b600092c0008f00000000008de0008aa00117300043610516100083000000000074a00097000083800819d0c11910000000007340004b60001fa0000000007860007be0007ba00078a1001510007bc0007880003f00001fa00065c0007340009b00006c6000000000788000770,
  0x9b00008920019531dd811000000000922100151080151000a1e00078a000786000998000a120008aa000a2a000436000a0c000a100008b600083800075000071200000000092200816d00076c0007800007780007720000320021e3000a280001fa00078e1211910008b60008380000000007340006c60000000009221001510801510009a40009ec000a1400074a000a20000a22000a240c11910009e620119100078c0007920c019100099c2018111c18111c08110002a80008440048930000280008460008ee00082600000000092200819d00079e0007900007960000ca0000d600289300099c00095e2018110048531c08110000000007f80007fc0007fa00077018844104816100445300454300417300095600069c00069e0009e81994410095430511610000000009220008d60009e600819d00079e0007900007960000140021d30000001001510801510009a40009ec000a0a000a0c0008aa00000000075e000a0800000000075400074e0007fe0008020994410a144100093218844100454300000000092200074e00075400071e0011630007720008d600077800076c0003500000b00000400000320006e20009a40021e30025630007ba0007e20007aa0007fe0008021452a10c52a11051a10994410015430008800007bc00078800047200065c00085c00000000092200075e000a020009fc100151080151000a04000a1404816100816d00076c0007800007780007720041730000080008d600a1730008b600078a000a120009f22211910006c60001fa0000000008aa0009e40009ea0481610041730000000007be00078a0e1291,
  0x83000000000074c000a3a00077a0009a2000a040000000009220009e00008ac0008b2000a3a0007660009a20009fe0009480009700009f410019100819d00829d0008b600092c0008f000000000092200074c000758000752000a3a000a3c00078a0007ba0007be0007860007600008ce0008cc0008b60013530009b00011d30004b621529115529110d19100047200085c0000000008ac0009a40008b20008e00009a20000000841611041610041530000000009d80009a20c42a108416110416100046a0041930000000009220005a6000118000a340007ce0007d20007d00007d400094800093e00079c0008cc0009b000066e00083800075600075010d1910011d30000000009220002160009c4000a300009c600074c0009c80008aa0008ac0009a40008b20004360006740008e80009e41051610c52a11452a12052a10841611041610c42a11442a10041e30043a300d1e300d3a300006a00008c00084a00078c0007920007c60007a00123a30000000009220009cc0008ac0008b200021600075c00075e0009a40009ca0008300004360008aa0009ce0009d00008be0008340000000009220009c40005a60002160009b80009ae0009d60009d81041610008ac0c42a11442a10008b20043a30006740007620007640009ce00078e0008d600013c0006720009c00007a40007280009c200083800075600075010d1a10011d300000000092200071e0007720008d60003500000d600002600074800075400074e0001180002160002ae0005a600075a000a180007d20007d00007d400081a00081600093e00079c0008cc0008960008460004b6,
  0x100151080151000a62000a480009e00009fa000a5e0009fe000a4c04416100816d00076c00078000077800077200417300000800a173000000000a62000a48000a42000a40000000000922000a48000a4a080151100151000a52000a5c000a5e00078a0007ba0007be0007860009e6000a600006740008cc00076e0009b0000a5a000a280001fa000000000a48000a52000a4a080151100151000a5c000a5e00078a0007860009e60009f0000a0e0008ea0441610041730000000009220008ac0008b2000674000686000a50004173044161000000000922000a52000a4a000a48000a5600078a0007ba0007be0007860009e6000a580008b60008cc0009b0000a5a0001fa00083a0006c60006e800000000061800066e0000000008aa100151080151000a480009f0000a0e0007720441610009ea004173000000100151080151000a480009a4000a540008aa0009e40009ea044161004173000000000922080151000a240c11910009e620119100078c0007920c019100099c1c18112018111c081100485300489300088c0008ee0000ce00095e000000000922000a4a100151080151000a480009e00008ac0008b2000a4e000674000686004173044161000a500000000009220008f60007700000000009e00009a4000a0a000a4c0000000009f60008e6000000000a48000a3e0009e00008ac0009d40008b2000a380000000001180002160005a6000a46000a3200075e00075c0007d400093e0008380e1291000000000216000a360441610441a10009b80009b60007b60007b00008da0009a2000000000a3a00075c00077e00077a0611610009a2,
  0x8aa000a7e00078a000786000a12000a740001fa12119100093e000838000000000922000a48000a5e000a7000816d00076c00078000077800077200077e00000800a173044161004173000000000a48000a42000a44000000000a6c000a48000a6e100151000a76000a7800078a0007862211910009e60001fa000a120006880006c600083a0006e8000000000a76000a6e100151080151000a48000a56000a5e000000000922000a6e100151080151000a6c000a48000a72000a5e00078a000786000998000a12000a740001fa0007881211910008b60008380000000006880006c600083a0006e8000000000a6e100151080151000a6c000a48000a0a0008aa000a700007720009a40008d600078a000a12000a2a000000000a480004360009ea000830004173121161044161000000000922000a6c000a48000a3a00075e00075c000a060008300009a200076800076e0007740008d60008f200013c0008b600078a0009980008380e1191000a12100191000000000922000a48000a62000a64080151100151000a66000a02000a68000a5e00078a0007ba0007be000786000a6a0008b60006740008cc00076e0009b0000a5a0009f20006c60001fa000000000a48000a64080151100151000a68000a5e000a62000a66000a0200077c0009f00441610008ea004173000000000922000a48000a62000a64000a66000a020008aa100151080151000a040441610041730009ea00816d00076c00078000077800077200000800a1730008d60009f000078a0007ba0007be0008b60008cc0009f20009b0000a5a0006c60001fa000000000922000a64,
  0x71e00077200035000000800077800076c000a2e000a8c00077e10416108416104416100417300a1730007be0008d60007480007540cd2910009140006b40003f0000000000922000a840006e200071e00077200035000000800077800076c000a2e000a8c00077e10416108416104416100417300a17300080e00080a0007be0007ba00078a000a3a0008d60000d600002600074800075400074e000a8e0007bc0007880004720001fa00065c00090a0006880006e800085a0000000008960008460008920019531dd81100000000092200071e0007720008d600077800076c000350000008000a2e0006e200074800075400074e000a1800217300075a00078a0007be100151000a12000a88000a8a2211912212910001fa0004720006880006e800090a00085c000000000922000a88000a2e000a1800074800071e0007780006e200076c00035000000800077200217300075a100151000a120007be00078a0008d600075400074e000a860001fa0006880006e80091d300085a14d291000000000922000a1800075a10015100071e0007780006e200076c0003500000080007720021730007ba0008d600005a000a2e00065c00085e0003f00007bc0000000009220007be0007ba00078a0006180007881211911612910008cc00085a000000000a48000a6c000a7a000a7c080151100151000a80000a02000a8200078a000786000a12221191000a740001fa0000000009220008aa000a48000a5e000a040441610041730009ea00816d00076c00078000077800077200000800a173000000000a6c000a7a000a7c100151080151000a480009fa,
  0x7dc0007a2000aa60cd2a10d52a10d11a10c52a10013a300065e0012b300139300072800008800007e000868000aa80007c20007ca012393000000000a980c02911402910003f00042b310c1a10542a10003a3000000000922000a9c0009e00009a4000aa0000a4c0008ac0008b200067400076400076200013c0007a40008d60009e20009d8000a500008aa000436000a98000aa20009c00007900007c200078e0c029110019100046a088161000aa40007500007120000000009220008520051e300006800006a00084a0008580001e30041b304c2a1000000000838000a9a000000000922000a9c0009e00008ac0008b2000a9e000a4e0009de0006740000000009220008ac0008b20009d40009ce0006740000000009220001180002160002ae0005a60009ae0009bc0008ac0008b20006740007620007640009ce00078e00081200013c00099c0009c000017a0007a4000a9a00083800089a0d11a11dd81100191300000000075600075010d1a10011d3000000000922000a8400035000074e0007480006e200071e000a2e00000800076c0007780007720008d6000a8c00077e084161104161044161000a3a00417300a17300078a000a92000a96000a94000a90000a86000000000922000a92000a840006e200071e00077200035000000800077800076c000a2e000a8c00077e10416108416104416100417300a17300078a0007480008aa0008ae00074e000754009163005009000a3a0008d600004c0000320c01910001fa0041b30041e30006880006e800085400a1e30008580007de00000000093e0004b6000000000922000a840006e2,
  0xa980008d6000ab60007960007ae0007940007ac0d11910cd1910c51a104c1a1000ab8000abe000abc0007d80007dc0007da0d52a10542a10013a30003a30007280000000007c80007cc0007ca0d529100047200065e000000000922000aba0012b30d529100829d0007d60000780022d30000000009220122b30000880000000007c00007e20007c20d52a100047200065e0000000009220008d60008ac0008b2000674000a5005016100002a0121730006720007a40007dc0007a20007da0cd1a10d11a10c51a10d52a104c1a10542a10013a30003a3000728000000000922000aaa000a9c0009e00008ac0008b20009a4000aa0000a4c0006740006860008aa000436000aac0007fa0006a8000ab200078c0007920007c60007a0000aae000138000852000000000922000aaa000a9c0009e00008ac0008b20009a4000aa0000a4c000674000aac0007fa0006860006a8000a50080151100151004173050161000a100008aa000ab00001fa0006880006ea000a74000aa200819d0007900007960007a400004c0021b30000000009220009a40004360008ac0008b2000a9800061800078e0007940007ca000aae0008520051e300013800006a00084a0007a20001e304c1a10000000009220009a400043600044600071200005a00079e002393000000000922000aaa000a9c0009e00008ac0008b20009a4000aa0000a4c00067400002a0008d6000a280001fa00078e0007940009c0012173000aa20007a4000000000922000a9c0009e00008ac0008b20009a4000aa0000a4c0006740009d80009e20007620007640008d600013c0006720007a4,
  0x79c0007d4000472000000000ac6000ac8000aca0009e00008ac0008b20008aa0007d200076600079a00077c0008040c02911402910004720801511001510009fc0001fa0042d3000acc00078c0007920007c60008d60007720006de000a4c00043600068600417305016100069a000ace0004460007120002400005440000000009220008d60007f800069c1001510801510041730501610008aa0007720004360007fc0008ec0007c600079200078c0008ac0008b2000a9800d5431994410014530006d60004560009300004320007160002400000000009220006880006c6000a740008380006ea00819d0007900007960007560002400011930007c80007cc14d2910008d400086a0000000009220001180005a60007ce0007d20007d00007d400093e00079c0008cc0009b000083800075600075010d1910011d300000000092200074a0009480009700009f40005a610019100829d0c11d10009fa14129100076600085a0008b60008ec0008f0000000000922000a9c0009e00008ac0009a40008b2000aa00008aa000a4c000436000686000674000a50000aaa080151100151000a10004173050161000ab4000ac00007fc0007f80007fa0006a800069a0004a400069c00005a000ac20001fa000ac40cd1d10d11d100119300093200071219944100d5430000000009220008aa0004a400006400005a0006ea0007000007900007960029930023930008120007c80007cc0007ca1c08110d529114029100069200000000061800078e0007940007ca0123930023930005440007d60009b00000000009220008ac0008b2000674000a50050161,
  0x8b2000ad2000ada0006740009fe000a4c00816d00076c00078000077800077200003200004c000adc00079000079c00090400a1e300a1b31001910c01910001fa0041b30009f80481610001e304c2a104c1a10007f40007b60cd2a10d11a1001193000000000922000ac6000ac8000aca0009e00008ac0008b2000ada000674000a4c0007720008d60007780006720008cc0008b600816d00004c00085600006e00078000076c000ad20d11910cd1910009b00011d30013930011b30007c40007cc0007d400072000068e0d52a10c51a100a3a30002400009f80007f40007b6000aa8000000000ad2000ac6000ac8000aca0009e00008aa0007d200076600081800079a00077c0008040c02911402910004720801511001510009fc1c08110001fa0042d3000ad800078c0007920007c60008d60008ec0006de0004a40002400005440007d60009b00000000009220008ac0008b2000aca0008aa000688000ad60007780007960007ae000a4c0004360007000d11910cd191000a9a0006860006de0006d00041730009020008080501610d52911894410008fa00069a00065e00554300546300009a0007d800069c0000a60007fe01a46301a4530004560000000006880008ac0008aa000ad40006de0004a40007000006ea0007900002400006900007c80d52a10006920000000009040009020006720009b000065c000000000922000ac6000ac8000aca0009e00008ac0008b2000ad0000674000a4c00816d0007800007780007720000780006720008d60008700008b600086a0008380007560007500011730011d31452a110d19114d291000690,
  0x21d3000544000000000922000aee000af40002160002ae0001d10009c60007520009c8000af620d1d10008b600078c00079200099c21d8110008f40018930000ce00088e0000d80128930008260000000009220009c60009c80002160007520007580005a60001180004b60011d300046800079e00079000079620d29100005a0023930007cc00000000074800074c000216000af2000000000a02000af0000000000a5400078a0007860009e6000000000922000a98000ade00035000074e0007540007480006e200071e000a8c00003800006e00116300076c00077800077200077e0008d6000ae60c52a10007ea0007e20007f400a36300a3a3000ae81001910c0191000aec1402910043a30481610501610542a10003630000000007d4000aea0000000006b40cd29100000000093e00079c0011d30cd191000000000922000ade00071e0007720008d60003500000d6000026000a2e00074800075400074e000ae400078a0007ba0007be00080a00080e000a8e0007bc0007880007600004720001fa00065c00090a0006880006e800085a000000000922000ade00071e0007720008d60007780007480008aa00075400074e0011630008ae00500900035000007400004c000a8c000a2e0006e20008ac0008b2000672000ae0000ae20008660008b60008620011d31452a114d2910006900007d40004720000000008ac0006720008d60007d20007660004720001fa00069000065c0006f00006880006e81452a100085a00000000093e00079a00079c0011d300085610d191000852000000000922000a98000ac6000ac8000aca0009e00008ac,
  0x21b30008200007c80007cc0001560007a400084600087620d291215291000a9a000844001a930002a821d8110000000009220009a40008ac0008b20006740009e40501610008aa0009ea0008b600043620d1910004b6211191000750000b060007ae000b0800829d0082ad00844d00066e21529120944100007e00085e0006a80007c00007c80007d80004c4000aba0012b32051a12052a11452a10cc1a10d42a100d2e30002e300000000092200003200004c00084800085600d1e30011b30001e32051a10cc1a10000000009220008b60004b600075021119120d1910009a40008aa0008ac0008b20006740009ea000b0400829d00844d00066e20944100007e00085e0006a80006720000000009220009a40008ac0008b20006740009e40501610008aa00043600003200005a00004c00084800085600d1e30011b30001e304c2a12052a10007f60007ea0007e200239300000000092200061800078e0007940007ca000b0000819d00079e00005a002393000000000922000afe00005a00005e00829d000a5a0000000006180007ca00079400078e012393002393000a5a0007d60000000009220008aa0009a40004360008ac0008b2000758000752000afa0008b60004b600046800079e0007900007960000260000620000640000ba0000ca0000de0000f00000c200299300259300099c0008d20008d000081000082400080200015600088800084600088e00089e0008820008b400088600195300088c0008d800019200dc4300154321dc010008a60002ac21944100000000092200075200078e00079400076200046c0009c00000140004b6,
  0x4360008ac0008b2000af8000a98000758000752000a3c00415300026e088161000b140006740008b60008e80011d3105161000b180007ae0008da000b1a00829d20d29114d29114029100047200085c00065c0007c00007c80007d8000aba0008640042b304c1a10001e300d1e300006a00084a00000000092200003200004c00084800085600d1e30008540001e30041b304c1a10000000009220009a41051610c0191100191000af40008aa000436000a98000b1600829d20d29114d29100047200085c00007e00065c0007c00007c801a3930000000009220009a41051610008ac0008b200003200005a00004c00084800085600d1e30008540001e30041b304c2a12052a10007f60007ea0007e2002393000000000922000762000764000b1200819d00079e0007900000140021d3000000000922000764000762000b0c100191000af80041530802d1000aee000752000758000af40008aa0009a4000436000712000b1000007800007c2162d12262d100086e00829d0023930009c000005e0011d320d29114d29100047200085c0000000007640008ac000762000672000aee000758000af4000b0e00047200065c00085c00090a0007c40007cc0007d60022d30000000007640007620007520007580007c20007ca0009c00022d30011d30007d620d2910000000009220008ac0008b20009a4000af8000aee000af40008aa000a98000afc080151100151000a26000618004193000b020006740008b60009ea004173000b0a00819d00079e00079000079600002600005a0000620000840000f000004c00259300239300099c0008d20008d0,
  0x7580007520008b60008cc0004b60011d310d19120d29114d29100047200085c000000000922000af8000aee000af40008aa0008ac0009a40008b2000436000b1e00078c0007920007c60008d60007fc0007f8000b20080151100151000a26000b260006740008b40009ea0009e4004173050161000b2a000b2800009a00087c0000000007fc0006a82094410000000008aa000aae00145321944119944100069a00d543000000000922000af8000aee000af40008aa0009a4000436000b1e0008d6000b20000a261001510801510007c600078c0007a0000aba0007920001380008ac0008b2000a98000b020007fa0007700c0191000b24000aae000b2200085400829d0004180041b305016100043200069a000ace00047220d2912152910012b30000000007080006a8000000000922000b1e0007920007c600078c00005a0023930007f60007d60007b80007a000006e0123a3012393000aee000af8000af40008aa0009a40004360008d6000b20000b020c01910007700007fa000a26100151080151000aba000138000a98000aae0008540041b304017105016100069a000ace00047200439320d2912152910013930012b32111a12052a11452a104c1a11542a100d3a30003a30000000009220007f80007fc0008ac0008b2000758000752000a3c0007620008b40015432194411994410009560004fe00d4630006ec000000000922000af8000aee000af4000b0c000b1c0001fa00068800083a000a740006c60006ea000446000a9a00079000079600004c0007a40021b3000000000922000b0c0c0191100191000aee000af40008aa0009a4,
  0x7cc0007a40008ce0d52910d11a10013530000000009220008b60008ac0008b2000aee000af4000b3e000b44000b2a0000000009220007c0000b400008cc0000000009220008560000680000000009220008ac000aee000af40006720008cc000b40000b4200819d00079e0000140021d3000000000aee000af4000b40000a5a000b3a0007cc0000000007c40007900009b00000000009220008ac0008b20008aa0004a40004b600003800005a00004c00079e0007900007960023930021b30007c80007cc0007ea0007a400084c0d52910c52a10d11a1001363000000000b36100151080151000aee000af40008aa0009a40004360008ac0008b2000b30000af8000a98000b020001fa000688000ac42091610006ac004173000b2a0501610009040009060cd191000b32000abe000b3a0007ae0007ac0c51a104c1a1000abc0007d80007dc0007da0d52a10542a10013a30003a3000728000000000922000b3800829d0009b000007e01239300000000092200007800005a0022d30123930007d60009b0000000000922000aee000af40008aa0009a4000436000b30000af8000758000752000b200004a40008d6000014000afc000b340008b60011d30cd19100079e0007900007960021d3000000000922000aee000af40008aa0007520004a40000140008d6000758000764000b320009c00021d30011d30005440cd1910000000007e2000ab80cd2a1000000000922000af8000aee000af4000b2c00078a0007ba0007be000786000a74000b2e0001fa000788000a5a0008cc0000000009220007860007be0007ba00078a000aee000af4000760,
  0x8181c0811004a930007660801510048530042d30009fc00079a0004720001fa10015100080400077c0008ac0008b2000aee000af40008aa000688000b58000ad60007780007960007ae0004360d11910cd191000700000a9a000b32000abe0006de0006ac0006d000090200417300080800081c0d529105016118944100069a00d54300069c0008240006b60003821dd81100088c000000000922000688000a7400083a00819d00079e0007900007960007560002400011930007c80007cc14d2910008d400086c000000000922000aee000af4000b30000b5400078a0007ba0007be0007860d11910cd1910009b000091400007e00085e0007bc000788000472000000000922000b30000af8000aee000af40008aa0008ac0009a40008b2000b36080151100151000a26000b5000078c0007920007c60008d60007fc0007f8000b520006740008b40009ea0009e4004173000b2a0501610004a4000b2800009600087c000000000922000b500008d60007c600079200078c000b361001510801510008ac0008b2000b30000af8000aee000af40008aa000b020007fa0001fa000b240004a4000ac400005a0cd1d10d11d10023930123930011930007d60009b0000000000922000b360008ac0008b20009a4000b30000aee000af40008aa000b3c0006740009ea000b46000b4e0007960007ae0d11910cd1910c51a10011b3000000000922000aee000af4000b480008b60008ac0008b2000af8000b4a0001fa000b4c000b2a000904000672000b3a0008cc0007cc0009b00000000009220008aa0004a40006ea00005a00004c0023930021b30007c8,
  0x8b2000674000b56000aee000af40007580007520008e80011d3000b66000b70000b48000aec0c52a10c51a10cd2910004720007ea0007ae000b5c000000000922000b56000aee000af40008ac0008b2000b62000674000a04000752000b6600046a0881610005a6000a000c01911001910008e8000a98000b64000b6e0004461051611051a100003200004c00076c0007800007780007720007b600a1b300a1e30041b30001e304c1a1000000000922000b56000b62000b64000aee000af40008ac0008b2000674000a04000752000b6600046a0881610005a6000a000c01911001910008b60007580011d3000b460008aa000a98000b6c0007780007ae0004360008da0008540041b304c1a10001e300d1e300006a00084a000000000922000b6a20d291000b6800047200007e00085e01a3930007e60000000007d40004720007cc000b5c00000020d29114d29100047200085c00000000079c000a94000000000922000aee0007520008b6000af40007580011d30007c00007e20007aa0007c40007900008cc14d2a1000a9a20d291000a9400085c0004720000000008ac0008b2000b56000aee000af40008aa0007d200076600079a000118080151100151000472000b5a00078c0007920007c60008d60007720006de000436000b60004173000b5e0004460007120002400005440000000006860009ea000000000b56000766000b5a0008d60006de0007d20001180009fc00079a00047210015108015100080400077c000aee000af4040171050161000ace00069a00000000829d0007d6000240000000000b560007d20001181402910c0291,
  0x10019100077800076c00035000004c0000320006e2000a98000b64000b6c00a1e300a1b3000a9a0001e30041b30007b604c1a1000000000922000aee000af4000b56000b8200078a0007ba0007be000786000b84000216000b860008cc000b760009b00001fa000a74000000000b84000216000b8200078600078a000b56000aee000af40007880009f00001fa0006de000688000a74000700000000000922000b820007860007be0007ba00078a000b56000aee000af4000766000b2e0008cc0009b0000000000922000b56000aee000af40008aa0008ac0008b2000b62000674000a04000b7c0008d60007720007fc0007f8000436000b60000b7e0006de000b8000145300070421944119944100045600d4630006ec00000000092200009a00087c000000000922000b62000b7c0008d60007f80008b4000aee000af40008aa000772000436000b560007980005a60007fc0008ac0008b2000674000a0400075800075200046a0015430804512194411994410004fe00d4630006ec0000000009220008ac0008b2000b62000674000b56000aee000af40008b6000b46000b72000216080151100151000b760001fa000b78000b48000b7a00819d00079e0007960006f0000078000698000b6a0006de0007d020d2912152910008700012d30000000d11910cd1910007000011b30006d20006d00006e4000000000a2800083a0006c600077200075610516100117300000000092200079c0006180007d00007d400066e0008cc000000000922000216000af40007c00007c40007900008cc000a74000a5a0001fa000000000922000b620008b60008ac,
  0x922000b940008aa000b9200075c00075e00075a0008ac0008b20009a400043600083000067400076200076400067200013c0007a40007dc000b960d52a10cd2a10d11a100065e000b98000b320004720e129100829d0007d60000140021d30000000009220e119100078e00819d00079e0000140021d30000000009220008ac0008b2000b9200075e00075a00075c000b940008aa0009a40004360008300006740007640007620009ba0009a2000a32000a1c000a980008380009c000078e1001910c019100046a000aa4088161000000000922000b9200075c00075e00075a0008ac0008b2000ac80009ce0009d00006740008be000834000000000aee000af4000b8800074e00075400071e000a2e000a8c000b660007720008d6000b8e00078a0007ba0007be000b900001fa0006880091d30007000006e820d291000b6800047200065c000000000922000b8e0007be0007ba00078a000b8800071e0007720008d6000a8c000aee000af4000766000b2e0008cc0009b0000000000922000b8800071e0007720008d6000778000aee000af4000a8c00074e000b66000350000014000a2e0006e20007540008ac000672000b8c0001fa0006880091d300a1d30009040007c40cd19110d19120d291000b6800047200065c000000000922000b8800071e0007720008d6000778000aee000af4000a8c00074e000b660007540007660008b60011d3000b8a000b480cd291000b6a000000000922000b8800074e000754000aee000af400071e0007720008d6000a8c0007660008b60011d300077e000b6600046a088161000a2e000a000c0191,
  0x4a9300485300069c0008240006b60003821dd81100088c000000000b920e12910d529100047200065e0000000009220006880006c6000a7400083a0006ea00819d00079000079600075600004c0091d30021b310d1a10007a40000000009a4000ba01001510801510002160008ac0008b2000b920009de000a2c0008aa000b60004173000ba6000ba80001fa000688000ac40008e6000a50050161000bac000bb0000000000922000bae00844d0008080008020000960024530000000009220007500008fa1894410004840055430007fe00080000069c00069a0000000007fa0006a80000000007aa000b320d11a1000000000922000ba0000b920e119100061800078e00079400819d00079e0007ca00239300005a000000000922000ba00002160009de000ba40001fa0006880006c60006ea000a7400083800819d00079000079600075600004c0091d30021b310d1a10007a4000000000ba00002160009de0008aa00061800078e0007940007ca000ba2000750000aae00000000079400078e000ba00002160801511001510009a40008ac0008b20009de0008aa000b60004173000436000b92000a2c000830000838000a500009c00501610007fa000ab0000b240000000009220008ac0008b2000b9200075a00075e00075c000b940008aa000b9e0008d6000772000762000436000674000830000000000922000b940008aa000b9200075c00075e00075a0008ac0008b2000b9a0007660008b6000674000b4600083800083000043600500500816d0007800007780008b80007e2000690000b9c000472000b6a0e12910000000e119100079c,
  0xbaa000bbe0006de0006d00009040009060007800cd191000b60000abe004173000bb8050161000000000922000ba00002160001fa0006880006c6000a7400083a0006ea00819d00079000079600075600005a00a393000b6a0091d30007c814d2910008d400086c000000000922000ba0000216000bba00079a0001fa0006880007d20c02910801511402910042d30008181c08110004720009fc00080400077c1001510008ac0008b20009fa0008aa000bbc000baa000bbe0007500006de0006d00009040009060009020008080007800cd191000bb60008fa189441000436000b600007d800009a00554300546300417305016100069a00069c0007fe00071401a4530004560000000009220008aa000ba00002160001fa1001510801510004a40006ea00070000005a00079600a393000b6a0007c80d5291000692000000000922000ba00002160009fa0001fa0006880006c6000a740008380006ea00819d000790000796000756000240000b6a0091d30007c814d2910008d400086a000000000922000ba01001510801510002160008ac0008b2000b920009a4000bb2000af4000a26000b022211610008aa0c01910001fa000436000b60000688004173050161000bb4000baa000ac4000750000b2a0009040009060cd191000abe000bb80022d300007800829d00844d0e1291000bb62214411894410004720007d800069a00074000d54300045600069c00d4630006dc0007fe012463000000000750000af4000ba0100151080151000216000b920008080007d600081c2214411894410e12910d529122181100069a1402911c081100d543,
  0x844d00074022144118944100045600d4630006dc00a46300087e00081e0000000007c00007c4000bb6000000000922000bca000ba0000216000bd00001fa0008ac0008b2000bc60006740009a4000bce000af40008aa000b600008b6000bd2000b2a0009040cd1910009060c0191000b92221161080151100151004173050161000a260007d6000bb60007c00007c8000bb80000000009220008aa0004a40007000006ea00005a00004c0007900007960023930021b30007cc0007a40cd2910d11a1009193000000000922000ba0000b920e119100061800819d00079e0007900007960e129100005a0023930007cc000000000216000a0a0008e60008aa0004360008300008b0105161005007009007000bcc00000000d00900d005000000000922000bc6000ba0100151000216000b92000bc8000af4000b74000bb40003a60001fa0003f022119122129100819d00079e0007960007cc00005a0023930000000009220009a40008ac0008b2000bc60006740008b6000ba0000216000838000a0a0008e60008b00004461051610008aa00004c00500500071200500700079e0007900007960090070021b30004440007a410d1a1000000000ba00002160008ac000bc400035000074e0007540007480006e200071e000a8c00077800077200077e0091630007d200079a0006720004720001fa00065c0006900006880009040c52a11452a10006e800085c000000000ba01001510801510002160008ac0008b2000bba0007d200081800079a00077c0008040009fc0c02911402910004721c08110001fa0042d3000688000bc0000af40008aa000bc2,
  0x6de0006d20009060009040006d00cd1910007d60006e40091b3000bd6000bb60041b30007c8050161000bb8000000000922000be4000af40008aa000ba0000216000b92000bda000be0000b9c0001fa000bc60008b61001510801510004a40007000006ea000790000796000698000b6a0e1291000000000922000bda0008ac0008b2000bc6000674000ba0000be20006d20008e60006d0000780000000000922000ba0000216000bda0009fa000b92000be0000b9c0001fa0008ac0008b2000bc60006740008b60007340007000007720007900007960008de000b6a0091d30cd291000000000922000bda000bc60008b6000ba0080151000216000bde000af4000b74000b760c01910001fa00083a000a74000756000796009193000b6a20d2911402910004720042d3000bc2000000000922000bda000bc60008b6000ba00002160008ac0008b2000b920009fa0008380008aa0007500004460000a2000bdc0001fa000a280007720007fc0007f8121161105161000b60000b8000087e0008780008e40007041a144100946300045600000000079c1211910000000009220008ac0008b2000bc60006740008b6000ba00002160009a4000bca000bce000af40008aa000b60000bd00001fa000bd2000b2a0009060009040cd191000bd4000bd6000bd800829d0007cc0000780022d3000000000922000bca000ba00008ac0008b2000bc60006740009a4000bce000af4000bd00002160001fa0008aa000b600008b6000bd2000b2a0009060009040cd191000bd6000bd4000436000b922211610e1291000bb60004720007c80007d80022d3000078,
  0x801510002160008ac0008b2000b92000a98000bf2000af4000a262211612214412218110008aa000b241c0811000436000b60000aae00417305016100069a00069c00d543199441000932211191000bf600239300005a0004320009300004560006d60007040000000009220c0191000ba00002160801510048530008ac0008b2000bee0008d60007fc000b92221441000b24000af40007c600078c0007d600082e22129119dc01140291000472009853004a930008ec00085c0000ce000890000b681552910008100006b600000000092200819d00079e00005a002393000000000922000bee00078c0007a00007920001380008d600077200071e0007c6000bf00008aa000436000852000750000aae000000000bee0008d600077200071e000792000ba008015100021600074a0009dc0009d0000000000b92000be800035000074e0007540007480006e200071e000a8c00077800077e009163000bec000b9c000aec0c52a1000472000690000000000922000be8000bea000bc600071e0007720008ac0007780006720008cc0007480008aa0008ae000a8c00077e00074e0007540091630050090003500000140006e20008b2000b460008b6000ba0000216000852000b760001fa0091d300a1d3000b680007c4000000000922000a8c00071e00077e00074e0007540091630007720007780003500000140006e2000ba0000216000b92000bdc1051a10001fa0007aa00a1d30000000009220008ac0008b2000bc6000b460006740008b6000ba0100151000216000b92000bda000be0000b9c0c01910001fa000be4000af4000a16000a04000be6,
  0x922000bee000ba0000216100151000bfc0008f00008ec0007ce1402910007980c01910008d60006de00078c000792000b6a0007b200077200071e0007f80007c60801510008ac0008b20009fa0008aa000436000b600041730501a1000bfe000240008c0d0004460004140003de0008301552910006740009ec0007fa00081800069a1c081100069c004853004a9300554319dc010098530006b60000ce000890000826000000000922000bee000bfc0007b2000ba00002160801511001510008d600077200071e0008ac0008b20009fa0008aa000b600041730501a10004360008f00008ec0007ce1402910007980c01910006de00078c000792000b6a0007f80007c60005440007f600082e00071200083000085c0006740009ec14d2a11552910007fa00081800069a1c081100069c004853004a9300554319dc010098530006b60000ce000890000826000000000bee0008d600077200071e0007f80007fc0007c600079200078c000ba01001510801510002160008ac0008b2000b92000bf4000bf80c11910d11910008aa000b60004173000bfa000a26221161221441000b2a050161000aae00069a00069c00093200d543199441000000000922000ba0000216080151100151000bee0008d600077200071e0008ac0008b2000bf800078c0007920007c6000bf40c11910008aa000b600041730d11910007f80007fc000b92000a2c000bce000674000a501211710007fa000bac05016100069a00069c000932005543199441000000000922000bee00078c0007920007c6000bf400099c0008d600077200071e0007f80007fc000ba0100151,
  0xa860001fa0006880091d30006e814d29100085a000000000922000b92000c0e000c0c00075a10015100035000005a000a2e000c060007860007ba00085e00065c0007bc0003f0000000000c060007860007be0007ba00078a000b920c12910cd2910e11910d1191000bb6000000000b92000c060009cc00078600078a000c0a00075e000af4221191000a740001fa000000000922000b92000c060009cc00078600078a000998000a74000c080001fa00075c0007600008380008b6000000000922000c0600078600078a000b920007881211910008b6000838000000000ba0000216100151000bee00078c0007920007c60008d600077200071e000bfc0007980008f0000b6a0006de0008ec000c040c12910cd2910d52910008aa00d0050093930004360004a4009007000756000240005007000716000000000922000bee000ba0000216100151000bfc0008f00008ec0007ce1402910007980c01910008d60006de00078c000792000b6a0007b200077200071e0007f80007fc0007c60801510008ac0008b2000b92000c00000af42211612214410008aa000b600041730501a104816100069a00069c000c0200024000881d008c0d0004460003de221811000b6800d5431552911c081119dc01004853004a930098530006b60000ce000890000826000000000bee0008d60007f8000ba00801511001510007fc000b92000c0022144100077222116100021600071e0008ac0008b2000af40008aa000b60004173048161000bfc0007b20501a100069a00069c0004360006de00079800054400081c00071222181100d5431c0811000bf6000000,
  0x8040007d20007f20007b40003b00004c2000c1c00025600014e00050e0001800006860008320041d30d43910005de0cc1910c41a10003a30001d3188441004543000c280007780007ae0008de045161000a2204d1a1000c2c0008e60008f8000c2a0000000007d80007dc0007280552a10093a30000000007fe0008020006d60009320008e4000000000922000c2600071a00007e01a39300065c0007e60000000007cc000b5c000000000c14000c1600092200074a000838000c1a0008ac0008b20009a40009ce0003b00004c2000c1c000c1e00077600025600014e0006860041d30cc1910001d3000a22000c20000c2200086a14129100829d0007d60000780022d300000000092200007c0122d3000000000c140009760007ca00017e000000000922000c16000c1400074a00099c1c181100089a0000e200017a00096e000812000150000000000c140009620007c20005fe000000000922000c14000c1600074a0008ac0008b200094800078e0007940009a400099c0009ce0009c01c18110007fc0007f80007fa00077000088a00089a000b2400025600014e0000ce00017a0006860009e800050e00095e0008120008280451610006d60048530008e41dc8111d8c01000930000853000464000a22000000000c14000c16000108000000000c14000106000000000b92000c0600078a0007be000786000c0e000c0c00074e000754000748000a2e00075a000c10000c122211912212910001fa00047200068800090a0006e800085c000000000c10000b92000c0e000c0c00075a000a2e00074800075400074e000c060007860007be00078a,
  0x70a1dc811004463000853188441000000000c16000c140009220008ac0008b2000c2e0008aa000c3c000c3e000750000446000008000c40000c4200025600077e00077c121161000a4c0006740000000008ac0008b2000b6000076c00078000077800077200a173000000000922000c18000c14000c16000c3e00075000044600004c000c3c000c38000c2e0008ac0008b200076600075c0008b6000674000aa20009fe0007a40007ae0007b80007aa0007b600026e00051600014a00a1b30004a80041b3000000000922000c16000c14000c3c000838000c3a0008b600816d00076c00078000077800077200077e00076600000800a173000256000000000922000c38000c2e0008aa0009a4000436000c3a00075600075000044600071200004c00079e0007900007960091930021b310d1a10007a4000000000922000c18000c14000c16000c2e0008aa0004360008ac0008b2000b60000c38000852000c34000068000858000256000a3a00026e00051600014a0001b30041b30cc191000000000c2e000c3600093e00079c000838000756000750000bdc10d1910011d3000000000c16000c14000922000c2e0008aa0008ac0008b20009a4000b60000436000c32000256000c34121161000a4c000674000a500000000009220008380008300008b6000a50000000000922000c2e000c3000083800075000044600075c000a9a00004c0007a40007ae0007b80007aa0021b30000000009220008b600078e0007940007620009c0000000000c16000c140009220008ac0008b200074a0008380007820006880008b6000c1a000c2400076600077c,
  0x16e0041930001500d01a1000000000922000c14000c16000c180008ac0008b2000c5600035000074e0007540007480008ae0006e200071e00004c0000080008aa00076c0007780007720009a400077e0091630008d600a173000256000a3a00500900075a000580000ae000028200046a000000000c14000c16000922000c18000c4400078c0007920007c60008d60007a0000772000c480007980007ce0007ee0004aa000c5400074a0007500004461051610008aa00005a00004c00007400500500071200079e00a1b300a39300a2b300017e0042b30041b314c2911442a11101910001b3000000000922000c16000c14000c44000c480007ee0007ce0007980008d60007f80007fc00077200079200078c0008ac0008b2000782000c4c0006de000c520008ec000c2600085c000c4e00090a0008aa0008e2000b60000674000a50000256000000000922000c500006740008b4000b800008300008de0055430008e40451610009300015430611611a14410005ce000000000c16000c140005fe00077c00080400025600014e0005ce00050e00070a00000000079200078c00092c000c26000000000922000c4a0007f80007720007660006740008b40008e600083000554300095200000000092200084e000042000000000c440007c600079200078c000c4600074a000750000aae0008aa000000000922000c18000c16000c14000c4400079200099c0007a000078c0001380008d60007720008520004360008aa1c18110009d000088a00089a000c240009ce0007fa0007700000ce00017a00025600051600014e00095e00081200050e004853,
  0x82ad04d1a12012910552a10013a30005ce2212a100000000092200008c0123a3000000000922000c140000ca00099400095e00082800085319cc01000000000c58000c7000074a000c6a000000000c14000c16000c180009a40008ac0008b20008aa000b60000c6e000256000a3a000c6c00058000046a0002820000000009220008ac0008b20009e4000674000a50000000000c1600075e000afc000000000922000c16000c140009a4000c580008ac0008b200074c00094c00083a000c600003b00004c2000c641c181120181100015000089c0000e200096e00017a0009940007ae00829d00844d2012910005fe000962000c620007f8000c4a000c5e000c660006740008500008b4000c680009280002560008320003100511610015630009300009322214412211a1000174000000000c16000c1421944119944100095600d54300050e088151098441000543000000000c16000c140004c20003b000077000025600014e0006860041d3000a220cc1910001d300000000881d000814000994000000000c16000c1400092200074c0004c20003b01c181120181100015000089c0000e200096e00099400039a00000000092200074c0008ac0008b220119100819d00079e0007900007960000620000640000ba0000de0000f000004c0000140025930029930021d300099c0008d20021b30007fe00082000080200096e2018110007a4000c5a000882000c5c000c5e000000000b2a000708000000000c16000c1420119100819d00095a0009561994410001920009282211a100016e0041930001500d01a1000000000c16000c140007700007a2,
  0x511610009300015430005ce221441000000000c16000c140009220008ac0008b20008aa000c86000c8a000256000b60000c4200816d00000800000000077e000c6e000000000c140009220008aa0008ac0008b2000686000c420004b0000008000000000c16000c18000922000a42000752000766000580000b66000674000a0400046a000282000000000922000c16000c14000c82000c580008ac0008b200074a00074c00094c00094800095c0005e400083a000784000c640003b00004c20005fe1c1811000150000962000c2800089c000778000c620000e2000c660007fc0007f8000c4a0006de00096e0006740008500008b4000994000c7a00829d00092800071a00025600014e00065c0008320003100007f00511610009300005de001563221441000000000c14000c16000c580008ac0008b20009a4000c7200078c0007920007c60008d60007a0000bf4000c76000c7c000c7e000c800008aa000c6e000b6000043600025600075e000b20000000000922000c16000c140008d6000c4a0007f80007fc0008ac0008b200074a00074c201191000c4e201291000c5e000c780006740008500008b4000c7a0009280002560008320451610511610009300015630005ca2214410005ce00000000092200829d0007d600005a0023930000000009220082ad0007f600005a002393000000000c16000c140007f80007fc219441199441000c6800095609015100050e000000000c18000c16000c1400074c00074a0007fa000770000c6600025600051600014e00068600083200050e04516105116100070a004463188441000c740081ad00829d,
  0x80a0001500008a00099131dd81100088a0008920008900008980003980cc1910041d30048930881511dc811000853000000000922000750000446000026000756000c900009980008ca00078600080e00080a00078a000788121191000a8e000000000c16000c14000922000c92000c9000078600099800078a000a740008aa0007be0007ba0008380008b60007bc0007880005fe00065c00085a00090a000c98000256000c9a00076800076e0007740007a6000c960051e300006a0121e3000000000686000b6000083000076c000778000772000c96000000000c14000922000c900007be00078a000c920007860008380008b6000788000998000a740007bc0005fe0007ba00065c00085a00090a0008aa00077000077600076a000c960051e3000c9400006a0121e30007de0000000009220004360511a100816d0007800007aa0000320021e3000000000922000c14000c18000c16000c900007860008380008b600076a00077600077000099800078a000a74000c920007880004c20003b00051e300085200006a0121e30000680008580007a80007e00004a80004aa0041b3000000000922000c900007860009d600076000075c0008b6000838000000000922000c16000c140008ac0008b2000c58000c8e0003500007480006e200071e00000800076c0007780007720009a400077e00a173000c86000256000000000922000c16000c14000c580008ac0008b2000c82000c8c00074a00074c00094800095c000c840007840008d60007ee000c4e0007720007fc0007f80006de000c500008b4000674000c7a0009280002560009e8045161,
  0x71e00077200077800076c0003500000380000320006e20023630021e3000cae0007aa1051a10000000050070050050000000009220007ea0007e4000ca600035000004c000c900009980008aa000786000cac000caa0008600008520008b8005005000000000ca6000754000c900007860007be0007ba00078a00065c00090a00085a000000000922000c18000c16000c140007e80004aa000c900007880007bc0007ea0007e4000ca8000ca600035000007400004c00075400074e0009980007860007be0007ba0005fe00017e0006880091d304d2a114d2910008520008620008580008680041b30042b311019110c1911542a1000393000000000922000ca600035000002600075400074e000c900009980008ca00078600080e00080a00075a000760000a8e000000000c16000c14000922000c900009980008aa0007860007be0007ba00078a000a74000c92000ca2000838000c9c0008b600093e0007bc00077c0008040007f20003b00004c20005fe00025600014e00050e0005de00065c0041d30006e000085a0cc1910d42910c42a100090a0003a3000ca400076800076e0008f80007fe0008020006d60008e4009453000000000922000686000b6000083000816d00076c0007800007780050050511a100006e0452a10007aa0007ea00a3a3000000000922000c900009980008ca00078600080e00080a000756000750000446000026000ca000080c000896000a8e0008921e1811000000000922000c16000c14000c9000078600099800078a000a74000c92000c9e0004c20003b00007500004460000de0000ca0007560008ca00080e,
  0x4aa0041630881510984410004530006d80006d6009453000000000c14000c900007600007880007bc000cbe0007860007be0007ba00078a00094c00083a0005fe00065c00071a000000000922000c18000c16000c14000c900008ca00078600080e00080a0009980008aa000ca600035000074e0007540008ae0006e200071e0000320000260000de00076c000778000772000ca8000cb0000cb200077e00051600025600014e000cb6000c9e1051a10007aa00a1e3000cba0041e30d0191000cbc000896000a8e00089e0008920008c21dd811009913000000000c14000c16000922000c18000cb6000c9e000ca600071e000cb200077e000516000ca800014e0006e200077800077200076c000350000032000c900009980008aa0008ae000cb01051a10007aa00a1e3000256000cba0041e30cc1910d019100500900007400006e0007540007860007be0007ba00078a0007bc0007f2000cb400065c00090a0008620d42910c42a1000cb80003a300086800a3a30007e400000011019110c1911081711041610001e3000000000c140cc1910d42910c42a10002b3000000000922000c16000c14000ca8000ca600071e000cb200077e00014e000c900009980008aa0008ae000cb000500900035000004c0000de00002600075400074e0008ca00078600080e00080a0007be0007ba000cac000852000cb40008b60008cc000896000a8e00089e00086000085a0008920007b014d2911dd8111e18110091d300991300061c0041d30001500d01a10000000007bc0007880007f2000c50000000000922000c900009980008aa000ca60008ae000cb0,
  0x2560000000009220008220008c819dc0121dc010008a60002c2000000000922000c9000080a000cd20007860008ca0008960007ba0008ce0008cc0008b6000cbe0007be00078a00075e00074c0007580007520008f40013530004b6215291155291000cd000085c0000000009220000ce00088e000000000cbe000c9000080e21d8111dd811000996000894000000000c16000c14000c90000760000cc00008aa000ccc000774000778000776000b60000256000000000c14000c16000922000c900007be0007600007880007bc00078600078a000cc0000a740005fe0007ba00065c00085c15529100090a14d2910003b000080c0004c20001500008aa000cbe000cc600076800076e0007a60007e4000c96000cc20004c400d16300025600014e0041d30cc1910d4291000cca0023630000380081ad0082ad00844d2111a11452a10c41a10002a3000cc82094412214410012e3000000000c14000c160003b00041d30cc1910008080007b80007162111a10c41a10002a3000cc82094412214410012e3000000000c16000c1400050e0005de00071c000000000c9000078600078a000cc0000a74000760000788000cc4000772000c66000000000c16000c14000c900007be00078a0007860007ba0007600007880007bc000cc0000a740005fe00065c00085c00090a0003b000080c0004c20001500008aa000cc2000256000686000b6000083200076c000c96000000000922000c18000c14000c90000760000cbe00080a21116100076a00816d0007800000380000b00000de0025430023630008a00007fe0008220008000007e800089c1d9c01,
  0x83a0007ba0008cc000cd2000cdc0003b00004c2000ce0000cde0007be000ce20005fe00085c14d29100189315529100078a00090a0008aa000cbe000ce800076800076e0007a60007e4000c960004c4000cec000000000922000cea00816d0007800000320021e3000000000c14000c160009220005fe0003b022116100025600014e0041d30d4291000cca0021e30000320082ad00844d2212a1221441000cc8000000000c16000c14000922000cce000cd4000c900007860008b600083a0007ba0008cc00080a0008ca000896000cd2000cdc0003b00004c200080e000cbe000ce0000cde0007be000ce20005fe00085c14d2910018932218110001500008aa0006740004b00000320000400000de0000c200089e00088800089c000ce400076c000780000ce6000772000000000922000c18000c14000c160021e30025630007e20008220008c81452a12212a1221c011d9c01009c130098330004aa000298004833000000000c16000c14000b60221161000256000000000cbe000c900007be22129120d291001893000000000c16000c14000922000cbe000c9000080e00080a21d8111dd81100015000089c0000e20008a0000000000c14000cbe000c900007be00078a20129100071a0005fe000000000c16000c14000cbe000c9000080e0007be00078a20119122119120d19100066e00189321d8111dd81100089400088c000cda1dc8110048530048930901510cc291000193000000000c14000c160008530008931081510cc291004193000000000922000c16000c140008aa000674000c5e0004b00000b0002543000780209161000b60,
  0x65c00071a00085c0008aa00090a000754000a740004c20041d30cc1910d42910c42a10003a3000d08000774000778000b600000000007540008aa000d040007680007a60007e4000d0600076e000436000cc800000000092200816d00078000006e00a3a3000000000c140009220007540008aa000686000b600004b000083200076c00078000006e0050050511a10452a10007aa0007ea00a3a3000000000c9000078a000cfc00074a0008b000075010d1910008aa000444000d00000cb00008ae0090070000000009220007500004460000321051611051a100076c0007800007780007720007aa0021e3000000000922000c9000078a10d19100075000074a000756000cbe00078600075e0007600011d30008b6000000000c18000922000cbe000c9000078600078a000cf000035000074e0007480008ae0006e200071e00003200004c0008aa000cb000500900076c0007780007720021e30007a60007e20007aa2052a12051a10004aa000cf2000cf8000cfa0007880004b60008b6000000000c16000c14000cf60041b30d01910004a8000000000c90000786000858000854000000000c1811019110c1910100051041a110815100012e000580000cf4000000008007008005000000000c90000760000cd4000000000922000c14000cbe000c900008ca00078600080a0007be0007ba000cce0008b60008cc00089600083a000cd2000cd4000cdc0003b00004c2000cde0008aa000ce0000ce20005fe00085c14d291001893000cee000774000778000ce4000000000c14000922000c9000078600080a0008ca000cce000896000cd40008b6,
  0x10d1910008b0000444000750009007000cb0000d14000cfe000d02000cbe000a94000786000a740003b0105171000a0400014e0041d30c41a10cc1911051a10007aa10516100077800078000076c0050090004c200044600007400006e0007560007be0007ba0007bc0007f2000cb40d4291000cb800065c00090a0003a300086400a3a30008680007e4000000000922000c18000c14000d02000cbe000c900007860007be0007ba00078a000cf2000d0a0008cc000d1000035000074e0007540007480008ae0006e200071e00003200004c000a940008aa000cb000500900076c00077800077200077e00051600014e000d12000d14000cf6000cfa000cf80007a600a1e30041e300017e00085c00090a000000000d02000cbe0007b62051a1000000000922000d1000074800075400074e000c90000786000d0a0008b6000cbe0007be22129120d2910011d3000000000922000c14000c16000c9000080a000d0a000cd20007860008ca0008960007ba0008cc0008b6000cf2000d020007be00078a00083a000cdc0003b00004c2000cde000ce00008aa000ce20005fe00085c14d29100090a001893000d0e00076c00077e00014e00d1630041d30050050511a10452a10cc1910d42910007aa0007b60007ea0c41a10003a3000778000d06000000000c16000c14000d0c000d02000cbe000436221161000ce400025600014e00076e0007ec000cc8000000000d02000cbe000806221441000000000c14000c16000cf2000d02000cbe000c900007860007be0007ba00078a0007bc00078800077c0008040007f20007b4000cb400025600014e000cf6,
  0xc11910009980009d0000796000000000d1e000c14000c160007880007940007620008ac0009a400099e000b980008b20008aa000afa0009d4000b600009a20009e2000a380001730881610009ec108161000000000c18000922000c9000078a000786000cbe000d02000d1600075600074a00075000044610d191000cfe0008aa000a94000032000d1a0008ae0006e200071e000cb000076c00077800077200077e1051a1000d1400051600014e0007aa000cf600a1e30041e30d01910cc1910c41a10001e3000d1c0008b60011d3000d0c000a1a188441000554004463000000000922000c18000d1600074a0008aa000d1a0008ae000cb0000d14000d0200071e00077e000516000cfe00014e000c9000078a000cbe000750000a94000cf60006e200077800077200076c0004460000321051a10007aa00a1e30041e30c41a10cc1910d019100500900007400006e0007560007860007be0007ba0007bc0007f2000cb40d4291000cb800065c00090a0003a300086400a3a30008680007e4000000000c18000922000c16000c14000d160007500004460000de0000a2000032000c9000078a00074a000d02000cbe000a9410d1910008b00004440008aa000cfe00075600078600080e00080a000a740090070003b00004c2000cb01051711051611051a1000d14000a0400076c0007800007780007720007aa00051600014e00a1e30041d30cc1910c41a10001e3000d180008b6000cd200089e0011d3221811000d0c0008c21884410099130044631dd81100a46300088c000cd6000000000922000c14000c16000d1600074a0008aa000c9000078a,
  0xb9c00079c000d26000b480d11910cd1910008ac000ae80008b20006d2000674000b46000830000a4c0009fe0011b30451a100816d000780000778000772000a3a0007b600001400a1d300058000016e00011e004153000000000d1e0009220c11910c129100094800099800819d00079e0007900007960007cc0007d4000b5c0000ca0000d60008c000096c00a893000996000000000922000d1e000d2e000d3400074c0007520008aa0004a400006e000d2a000cb000900700d0050cd1910cd29100079000078a000796000bf40007cc000000000922000d1e000d2e000d2c000d30000d220008aa000d3200083000002a00067400076800076e0007740121730008d600078a0007be00080a00080e0008ca0009d60d11910cd1910e1291000896000cd200091400088a1dd8111e1811009893000996000000000436000d24000778000000000c16000c14000d2e000d2c0007600009ce0008ac0009a40008aa0008b20004360008300009a20009e200046a0001530881610000000009220003500007480008ae00006e0008aa000cb0000d2a000000000922000d1e000d20000d220008aa000d280007520004a400006e000008000d2a0008e8000cb000067400900700076800076e00077400d0050121730cd2910007be000000000d1e0c51a10c52a10007a40007ae0007b80007aa0007ea0023a3000000000922000d20000d220008aa000d260008ac0009a40008b2000436000674000830000000000d1e00078a0009d60e11910000000009220004360050050452a100816d00076c0007800007720007e20000320021e3000000000d1e00074c,
  0x98931dd81100088a0059630000ce000890000d56000d5c000000000c14000d46000c16000d5a000774000776000686000256000000000922000c16000d46000c14000048000d580002560008ea0006da01296300000000092200004800077000076a012963000000000d4600092200082400082a00082819dc010002c20008a40000f60008a8000000000922000c16000d46000c1400002a000c42000a50000256000000000922000d1e000d4e000d4c000d5000078a0007ba0007be0007860007880e11910008cc0009b0000000000c16000d46000c14000d4e000c880009a4000c6e000256000000000d1e0c11910c129100079000078a000796000bf40007cc000000000922000d1e000d480008aa000d3200083000002a000d4a00067400076800076e0007740008d601217300078a0007ba0007be0e11910008cc0009b0000000000922000c16000d46000c1400002a000788000c42000a50000256000000000d1e0c11910c1291000998000790000796000bf40007cc000000000d1e000d4200074a0008b00007500008aa000bcc000d44000cb00008ae009007000000000d1e000d4200075c00075000074a000756105161000d0000077e000ae8000d3c000000000d1e000d36000d40000d3e00074e00075400074800071e00075a000ae800077e000d3c00000000074c000752000c86000b6600077a000d3c000000000922000d36000766000d380008aa000d3a000d3c00077e00077a000436000674000830000000000c18000c1600046a000a3a000282000580000000000d1e000922000c18000c14000c16000d36000766000d38000798,
  0xd520007be0007ba0008cc0009b02212910d119100091400080e2218110009960098931dd811000cd200088c000cd60005fe00d0050008aa000d68000cb0009007000cd800076e0007a6000d6e209161000256000d6a0082ad00844d0e12a12094410005ce000d6200070a00000000092200076e00076800816d0007800000a2002463000000000c16000c14000d1e000d46000d68000d60000d5000078a0d1191000d4e0cd1910009140007be0d5291000786000d520008aa000d320007bc0005fe000688000700000d64000d6600025600d163000b600009e80008ea0006da0007a60007e4000774000c760013a3000d6a0082ad00844d0e12a12094410005ce000d6200070a000000000c14000c16000922000d1e000d460002560006da000d4e0008aa000d320000320000a20021e30124630008080007f62094411894410e12a10005ce00d463000000000d1e0009220c51a1000d2a0081ad00006e000000000922000d6400077000076a20916100816d0007800000a20024630000000006d8000800000d62000000000c14000d46000c1600050e088151098441000453000000000922000d1e000d52000d4e0008aa000d3200083000002a000d5e00067400076800076e0007740008d601217300078a0007ba0007be00080a00080e0008ca0d11910cd1910008cc000896000cd20009140009b000088a0e12911dd8111e1811009893000996000000000c14000d46000d1e000922000d4e0008aa000d32000830000d52000d5400078a00080a00080e0007860008ca0007bc00080c0d11910cd1910009140005fe000996000688000700000898,
  0x209161000000000922000c14000d46000c16000d1e000d80000d7c000d720008ac000c8c0008b20c11910c129100094800095c00819d00079e0007900007960000ba000014000994000c2600081000082400082a0005fe0008b400088200a1d3000c7a0007fc0006de00095a00095800092800095600025600014e00019200070a0005c60007f40e12a1000000000d46000d1e000d7200079a0007d20007f2000c50000d7e00078a0c11910d11910cd191000914000000000c14000c16000d46000d1e000d7200077c00025600079a0007d20007f2000c50000d7c000c880c11910c12910009620007960007cc000b5c000000000922000d1e000d72000d78000d38000d7a00078a0007ba0007be00080a00080e0007860008ca0d11910cd1910008cc000aea000896000cd20009140009b000088a0e11911dd8111e1811009893000996000000000922000c16000d46000c14000d72000d78000d380008aa0008ac0008b200067400083000043600816d00076c00078000077800077200077e00000800a173000256000000000c16000d46000c14000d1e00079a00077c0007d20007f2000c50000256000d740008aa000d7600078a0d11910cd191000914000000000922000c42000d540000080009ea00816d000000000d1e0c11910c12910009980009620007960007cc000b5c000000000922000d1e000d46000d4e0008aa000d60000d5000078a0007ba0007be000786000d6c0008cc0009b0000d70000774000778000ce4000000000922000c16000c14000d1e000d46000d60000d6c000d5000078600080a0008ca000896000d4e00078a0cd191,
  0xdc0000922000dac0008b6000000000dc0000d9a000dac000db800085e000000000dbe000d98000d46000db4000cb4000000000dbc000d90000d8e000db4000d1e000914000000000db6000d1e0cd191000000000db40007be000000000db40007ba000000000db400078a000000000dae000da4000da2000da6000d94000d9c00a173000000000dac000d98000d1e000d8e000d90000aec000000000daa000d980007b6000000000da8000c14000d46000c16000256000000000da60008d6000000000da0000d1e0c51a1000000000d96000d9800077e000000000d96000772000000000d96000778000000000d9600076c000000000d92000d9e000cb0000000000d900008aa000000000d8a000922000008000000000d8a00092200005a000000000d88000d2e000000000d8800071e000000000d880006e2000000000d880008ae000000000d88000748000000000d88000754000000000d8800074e000000000d88000350000000000922000d1e000c18000d46000c14000c16000d8600074a0008b00007500004460008aa000bcc00900700003800006e000cb01051610c51a10c52a1000d0000076c00078000077800077200077e0007aa0007b60007ea0007f400a36300a3a300073400051600014e00061c0043630041d31442a11542a114c2a10d01a10003a3000000000d1e000c16000d46000c14000922000d72000d7c000d80000d8200078a0007ba0007be0007860c11910d11910cd1910008cc000aea0008b60009140009b02211910005fe0007000006d2000d62000d8400025600014e00070a0005c60007f40e12a100000000077e,
  0xdca000dc8000db2000dbe000d46000db0000da8000180000000000dc6000db6000d1e0e1191000000000dc4000db6000d8c000d1e000700000000000dc2000d90000d1e000dba000db60009b0000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ms_ok : ∀ I : Fin 256, ms.testBit I.val = true →
    ((∀ a ∈ toSet I.val, ∀ b ∈ toSet I.val, ¬ adj a b) ∧
      (∀ u : Fin 8, u ∉ toSet I.val → ∃ a ∈ toSet I.val, adj u a)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prog_ok : check ms 200 prog = true := by decide +kernel

end PEqualNP.Outside.L_meta_138447

open PEqualNP.Outside.L_meta_138447 in
theorem PEqualNP.Outside.L_meta_138447 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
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
