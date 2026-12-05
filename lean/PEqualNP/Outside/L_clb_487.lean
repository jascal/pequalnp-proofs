import Mathlib
import PEqualNP.Defs

/-
L-clb-487. Idea: write T j for the threshold (at least j true inputs) and K = e + W - 1 for the top level. The circuit is
  OR over the levels a of [ T a AND, over the levels b from a to K, of (g a b OR T (b+1)) ],
where the term for b = K is g a K alone. On an input of level c with f true, the term a = c is true (every g c b is true there).
With f false, a term with a at most c fails at b = c: g a c is false there and T (c+1) is false.
Gates: the separators (at most W^2 of them, S gates each, placed behind the other gates with shifted wire numbers), the
thresholds by the usual table (two constants and 2 n K gates), 2 d - 1 gates for the level K + 1 - d, and W OR gates.
For n = 0 the single separator g e e is the circuit.

The wire-list model W of Circuit.wires and its append lemmas follow the pattern of koolkao's merged L-meta-427 / L-meta-425
files (Apache-2.0); the builder (Avail, Built) is the one of jascal's L-clb-450 and L-meta-25456 files.
-/

namespace PEqualNP.Outside.L_clb_487_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_old (gs : List Gate) (g : Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (W (gs ++ [g]) x).getD i false = (W gs x).getD i false := by
  rw [W_concat, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [W_length]; exact hi)]

theorem W_new (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

section build

variable {ι : Type} (N : ℕ) (inp : ι → List Bool)

/-- `φ` is the value of some existing wire of the gate list `gs`, on every promised input. -/
def Avail (gs : List Gate) (φ : ι → Bool) : Prop :=
  ∃ i, i < N + gs.length ∧ ∀ t, (W gs (inp t)).getD i false = φ t

def Mono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

/-- Some list of at most `k` AND/OR gates of fan-in two has every function of `P` on a wire. -/
def Built (k : ℕ) (P : (ι → Bool) → Prop) : Prop :=
  ∃ gs, Mono gs ∧ gs.length ≤ k ∧ ∀ φ, P φ → Avail N inp gs φ

variable (hN : ∀ t, (inp t).length = N)
include hN

theorem avail_mono {gs : List Gate} {φ : ι → Bool} (g : Gate) (h : Avail N inp gs φ) :
    Avail N inp (gs ++ [g]) φ := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, by simp only [List.length_append, List.length_singleton]; omega, fun t => ?_⟩
  rw [W_old _ _ _ _ (by rw [hN]; exact hi)]; exact h t

theorem built_gate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {k : ℕ}
    {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : Built N inp k P) (ha : P a) (hb : P b) :
    Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => op.eval [a t, b t]) := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  obtain ⟨i, hi, hia⟩ := hP a ha
  obtain ⟨j, hj, hjb⟩ := hP b hb
  refine ⟨gs ++ [⟨op, [i, j]⟩], ?_, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg
    · rw [List.mem_singleton] at hg; subst hg
      refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
  · rintro φ (hφ | rfl)
    · exact avail_mono N inp hN _ (hP φ hφ)
    · refine ⟨N + gs.length, by simp, fun t => ?_⟩
      have := W_new gs ⟨op, [i, j]⟩ (inp t)
      rw [hN] at this
      rw [this]
      simp only [List.map_cons, List.map_nil]
      rw [hia t, hjb t]

omit hN in
theorem built_weaken {k k' : ℕ} {P Q : (ι → Bool) → Prop} (h : Built N inp k P)
    (hQ : ∀ φ, Q φ → P φ) (hk : k ≤ k') : Built N inp k' Q := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  exact ⟨gs, hm, le_trans hl hk, fun φ hφ => hP φ (hQ φ hφ)⟩

theorem built_or {k : ℕ} {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : Built N inp k P)
    (ha : P a) (hb : P b) : Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => a t || b t) := by
  refine built_weaken N inp (built_gate N inp hN GateOp.or (Or.inr rfl) h ha hb) ?_ le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

theorem built_and {k : ℕ} {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : Built N inp k P)
    (ha : P a) (hb : P b) : Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => a t && b t) := by
  refine built_weaken N inp (built_gate N inp hN GateOp.and (Or.inl rfl) h ha hb) ?_ le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

theorem built_const (c : Bool) {k : ℕ} {P : (ι → Bool) → Prop} (h : Built N inp k P) :
    Built N inp (k + 1) (fun φ => P φ ∨ φ = fun _ => c) := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  refine ⟨gs ++ [⟨if c = true then GateOp.and else GateOp.or, []⟩], ?_,
    by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg
    · rw [List.mem_singleton] at hg; subst hg
      refine ⟨?_, by simp⟩
      cases c
      · exact Set.mem_insert_of_mem _ rfl
      · exact Set.mem_insert _ _
  · rintro φ (hφ | rfl)
    · exact avail_mono N inp hN _ (hP φ hφ)
    · refine ⟨N + gs.length, by simp, fun t => ?_⟩
      have := W_new gs ⟨if c = true then GateOp.and else GateOp.or, []⟩ (inp t)
      rw [hN] at this
      rw [this]
      cases c <;> simp [GateOp.eval]

/-- One OR gate per listed function, ORed into the function `a0`. -/
theorem orchain : ∀ (l : List (ι → Bool)) (a0 : ι → Bool) (k : ℕ) (P : (ι → Bool) → Prop),
    Built N inp k (fun φ => P φ ∨ φ = a0) → (∀ a ∈ l, P a) →
    Built N inp (k + l.length) (fun φ => P φ ∨ φ = fun t => a0 t || l.any (fun a => a t)) := by
  intro l
  induction l with
  | nil =>
    intro a0 k P h _
    refine built_weaken N inp h ?_ (by simp)
    rintro φ (h | rfl)
    · exact Or.inl h
    · exact Or.inr (funext fun t => by simp)
  | cons a l ih =>
    intro a0 k P h hl
    have s := built_or N inp hN h (Or.inr rfl) (Or.inl (hl a List.mem_cons_self))
    have s' : Built N inp (k + 1) (fun φ => P φ ∨ φ = fun t => a0 t || a t) := by
      refine built_weaken N inp s ?_ le_rfl
      rintro φ (h | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
    have s2 := ih _ (k + 1) P s' (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    refine built_weaken N inp s2 ?_ (by simp only [List.length_cons]; omega)
    rintro φ (h | rfl)
    · exact Or.inl h
    · exact Or.inr (funext fun t => by simp [Bool.or_assoc])

end build

theorem W_other (gs : List Gate) (g : Gate) (x : List Bool) (i : ℕ) (hi : i ≠ x.length + gs.length) :
    (W (gs ++ [g]) x).getD i false = (W gs x).getD i false := by
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · exact W_old gs g x i h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [W_length]; simp only [List.length_append, List.length_singleton]; omega),
      List.getElem?_eq_none (by rw [W_length]; omega)]

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : Fin n) : (List.ofFn x).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD]

theorem W_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (W gs x).getD i false = x.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [W_old _ _ _ _ (by omega)]
    exact ih

/-- Moving a gate list behind `off` other gates: input wires stay, gate wires shift by `off`. -/
def sh (n off i : ℕ) : ℕ := if i < n then i else i + off

def shg (n off : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (sh n off)⟩

theorem embed (gs : List Gate) (x : List Bool) : ∀ (D : List Gate) (i : ℕ),
    (W (gs ++ D.map (shg x.length gs.length)) x).getD (sh x.length gs.length i) false =
      (W D x).getD i false := by
  intro D
  induction D using List.reverseRecOn with
  | nil =>
    intro i
    simp only [List.map_nil, List.append_nil]
    unfold sh
    split
    · rename_i h
      rw [W_input _ _ _ h]
      rfl
    · rename_i h
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [W_length]; omega),
        List.getElem?_eq_none (by rw [W_length]; simp only [List.length_nil]; omega)]
  | append_singleton D g ih =>
    intro i
    rw [List.map_append, List.map_singleton, ← List.append_assoc]
    by_cases hi : i = x.length + D.length
    · subst hi
      have e : sh x.length gs.length (x.length + D.length) =
          x.length + (gs ++ D.map (shg x.length gs.length)).length := by
        unfold sh
        have hlt : ¬ (x.length + D.length < x.length) := by omega
        simp only [hlt, ite_false, List.length_append, List.length_map]
        omega
      rw [e, W_new, W_new]
      show g.op.eval ((g.inputs.map (sh x.length gs.length)).map _) = _
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      exact ih j
    · rw [W_other D g x i hi, W_other _ _ _ _ ?_]
      · exact ih i
      · unfold sh
        simp only [List.length_append, List.length_map]
        split <;> omega

section build3

variable {ι : Type} (N : ℕ) (inp : ι → List Bool)
variable (hN : ∀ t, (inp t).length = N)
include hN

theorem avail_append {gs : List Gate} {φ : ι → Bool} (ext : List Gate) (h : Avail N inp gs φ) :
    Avail N inp (gs ++ ext) φ := by
  induction ext using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton e g ih =>
    rw [← List.append_assoc]
    exact avail_mono N inp hN g ih

/-- A whole AND/OR gate list `D` on the same inputs is added behind the gates built so far. -/
theorem built_embed {k : ℕ} {P : (ι → Bool) → Prop} (h : Built N inp k P) (hf : P (fun _ => false))
    (D : List Gate) (hD : Mono D) :
    Built N inp (k + D.length) (fun φ => P φ ∨ ∃ i, φ = fun t => (W D (inp t)).getD i false) := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  refine ⟨gs ++ D.map (shg N gs.length), ?_, by simp only [List.length_append, List.length_map]; omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      have := hD g' hg'
      exact ⟨this.1, by simpa [shg] using this.2⟩
  · rintro φ (hφ | ⟨i, rfl⟩)
    · exact avail_append N inp hN _ (hP φ hφ)
    · by_cases hi : i < N + D.length
      · refine ⟨sh N gs.length i, ?_, fun t => ?_⟩
        · unfold sh
          simp only [List.length_append, List.length_map]
          split <;> omega
        · have := embed gs (inp t) D i
          rw [hN] at this
          exact this
      · have e : (fun t => (W D (inp t)).getD i false) = fun _ => false := by
          funext t
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length, hN]; omega)]
          rfl
        rw [e]
        exact avail_append N inp hN _ (hP _ hf)

theorem embedfamily {Y : Type} (D : Y → List Gate) (S k : ℕ) (P : (ι → Bool) → Prop)
    (h : Built N inp k P) (hf : P (fun _ => false)) : ∀ L : List Y,
    (∀ y ∈ L, Mono (D y) ∧ (D y).length ≤ S) →
    Built N inp (k + L.length * S)
      (fun φ => P φ ∨ ∃ y ∈ L, ∃ i, φ = fun t => (W (D y) (inp t)).getD i false) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine built_weaken N inp h ?_ (by simp)
    rintro φ (h | ⟨y, hy, _⟩)
    · exact h
    · simp at hy
  | cons y L ih =>
    intro hL
    have s1 := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    have s2 := built_embed N inp hN s1 (Or.inl hf) (D y) (hL y List.mem_cons_self).1
    refine built_weaken N inp s2 ?_ ?_
    · rintro φ (h | ⟨z, hz, i, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inl (Or.inr ⟨z, hz, i, rfl⟩)
    · have := (hL y List.mem_cons_self).2
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

end build3

/-- The number of true inputs among the first `i`. -/
def cnt (n i : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun q : Fin n => q.val < i ∧ x q = true)).card

/-- At least `j` of the first `i` inputs are true. -/
def thr (n i j : ℕ) (x : Fin n → Bool) : Bool := decide (j ≤ cnt n i x)

theorem cnt_zero (n : ℕ) (x : Fin n → Bool) : cnt n 0 x = 0 := by simp [cnt]

theorem cnt_full (n : ℕ) (x : Fin n → Bool) :
    cnt n n x = (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro q _
  exact ⟨fun h => h.2, fun h => ⟨q.isLt, h⟩⟩

theorem cnt_succ (n i : ℕ) (hi : i < n) (x : Fin n → Bool) :
    cnt n (i + 1) x = cnt n i x + (if x ⟨i, hi⟩ = true then 1 else 0) := by
  unfold cnt
  by_cases hx : x ⟨i, hi⟩ = true
  · simp only [hx, ite_true]
    have e : (Finset.univ.filter (fun q : Fin n => q.val < i + 1 ∧ x q = true)) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun q : Fin n => q.val < i ∧ x q = true)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hq : q.val < i
        · exact Or.inr ⟨hq, h2⟩
        · exact Or.inl (Fin.ext (by show q.val = i; omega))
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by show i < i + 1; omega, hx⟩
        · exact ⟨by omega, h2⟩
    rw [e, Finset.card_insert_of_notMem]
    simp
  · have hx' : x ⟨i, hi⟩ = false := by simpa using hx
    simp only [hx', Bool.false_eq_true, ite_false, Nat.add_zero]
    congr 1
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hq
      have : q = ⟨i, hi⟩ := Fin.ext (by show q.val = i; omega)
      exact hx (this ▸ h2)
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

theorem thr_succ (n i j : ℕ) (hi : i < n) (x : Fin n → Bool) :
    thr n (i + 1) (j + 1) x = (thr n i (j + 1) x || (thr n i j x && x ⟨i, hi⟩)) := by
  unfold thr
  rw [cnt_succ n i hi, Bool.eq_iff_iff]
  by_cases hx : x ⟨i, hi⟩ = true
  · simp only [hx, ite_true, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have hx' : x ⟨i, hi⟩ = false := by simpa using hx
    simp [hx']

section thrbuild

variable (n : ℕ)

/-- The inputs and the two constants. -/
def PB (φ : (Fin n → Bool) → Bool) : Prop :=
  (∃ q : Fin n, φ = fun x => x q) ∨ φ = (fun _ => false) ∨ φ = (fun _ => true)

theorem built_step2 {ι : Type} (N : ℕ) (inp : ι → List Bool) (hN : ∀ t, (inp t).length = N) {k : ℕ}
    {P : (ι → Bool) → Prop} {a b c : ι → Bool} (h : Built N inp k P) (ha : P a) (hb : P b) (hc : P c) :
    Built N inp (k + 2) (fun φ => P φ ∨ φ = fun t => c t || (a t && b t)) := by
  have s1 := built_and N inp hN h ha hb
  have s2 := built_or N inp hN s1 (Or.inl hc) (Or.inr rfl)
  refine built_weaken N inp s2 ?_ le_rfl
  rintro φ (h | rfl)
  · exact Or.inl (Or.inl h)
  · exact Or.inr rfl

theorem thr_built (K : ℕ) : ∀ i, i ≤ n →
    Built n (fun x : Fin n → Bool => List.ofFn x) (2 + 2 * i * K)
      (fun φ => PB n φ ∨ ∃ j, j ≤ K ∧ φ = thr n i j) := by
  have hN : ∀ t : Fin n → Bool, (List.ofFn t).length = n := fun t => by simp
  intro i
  induction i with
  | zero =>
    intro _
    have B0 : Built n (fun x : Fin n → Bool => List.ofFn x) 0 (fun φ => ∃ q : Fin n, φ = fun x => x q) := by
      refine ⟨[], by intro g hg; simp at hg, le_rfl, ?_⟩
      rintro φ ⟨j, rfl⟩
      exact ⟨j.val, by simp only [List.length_nil]; omega, fun t => ofFn_getD t j⟩
    have B1 := built_const n _ hN false B0
    have B2 := built_const n _ hN true B1
    refine built_weaken n _ B2 ?_ (by omega)
    rintro φ (h | ⟨j, _, rfl⟩)
    · rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · refine Or.inr (funext fun x => ?_)
        simp [thr]
      · refine Or.inl (Or.inr (funext fun x => ?_))
        simp only [thr, cnt_zero]
        exact decide_eq_false (by omega)
  | succ i ih =>
    intro hi
    have hi' : i < n := by omega
    have s0 := ih (by omega)
    have inner : ∀ j, j ≤ K →
        Built n (fun x : Fin n → Bool => List.ofFn x) (2 + 2 * i * K + 2 * j)
          (fun φ => (PB n φ ∨ ∃ j', j' ≤ K ∧ φ = thr n i j') ∨
            ∃ j', 1 ≤ j' ∧ j' ≤ j ∧ φ = thr n (i + 1) j') := by
      intro j
      induction j with
      | zero =>
        intro _
        refine built_weaken n _ s0 ?_ le_rfl
        rintro φ (h | ⟨j', h1, h2, _⟩)
        · exact h
        · omega
      | succ j ihj =>
        intro hj
        have s1 := ihj (by omega)
        have s2 := built_step2 n _ hN s1
          (a := thr n i j) (b := fun x => x ⟨i, hi'⟩) (c := thr n i (j + 1))
          (Or.inl (Or.inr ⟨j, by omega, rfl⟩)) (Or.inl (Or.inl (Or.inl ⟨⟨i, hi'⟩, rfl⟩)))
          (Or.inl (Or.inr ⟨j + 1, hj, rfl⟩))
        refine built_weaken n _ s2 ?_ (by omega)
        rintro φ (h | ⟨j', h1, h2, rfl⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_ge j' (j + 1) with h3 | h3
          · exact Or.inl (Or.inr ⟨j', h1, by omega, rfl⟩)
          · have : j' = j + 1 := by omega
            subst this
            exact Or.inr (funext fun x => thr_succ n i j hi' x)
    refine built_weaken n _ (inner K le_rfl) ?_ ?_
    · rintro φ (h | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · refine Or.inl (Or.inl (Or.inr (Or.inr (funext fun x => ?_))))
          simp [thr]
        · exact Or.inr ⟨j, hj0, hj, rfl⟩
    · have : 2 * (i + 1) * K = 2 * i * K + 2 * K := by ring
      omega

end thrbuild

section combine

variable (n e W : ℕ) (G : ℕ → ℕ → (Fin n → Bool) → Bool)

/-- The separator of levels e+u, e+v, ORed with the threshold e+v+1 unless v is the top level. -/
def Hf (u v : ℕ) (x : Fin n → Bool) : Bool :=
  G u v x || (decide (v + 1 < W) && thr n n (e + v + 1) x)

/-- Threshold e+u and the first `j` terms of the AND for level u. -/
def Bf (u j : ℕ) (x : Fin n → Bool) : Bool :=
  thr n n (e + u) x && decide (∀ v, u ≤ v → v < u + j → Hf n e W G u v x = true)

/-- The OR over the top `m` levels. -/
def Rf (m : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ d, d < m + 1 ∧ (1 ≤ d ∧ Bf n e W G (W - d) d x = true))

theorem Bf_zero (u : ℕ) : Bf n e W G u 0 = thr n n (e + u) := by
  funext x
  unfold Bf
  have : ∀ v, u ≤ v → v < u + 0 → Hf n e W G u v x = true := fun v h1 h2 => by omega
  rw [decide_eq_true this, Bool.and_true]

theorem Bf_succ (u j : ℕ) (x : Fin n → Bool) :
    Bf n e W G u (j + 1) x = (Bf n e W G u j x && Hf n e W G u (u + j) x) := by
  unfold Bf
  rw [Bool.and_assoc]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun v h1 h2 => h v h1 (by omega), h (u + j) (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ v hv1 hv2
    rcases Nat.lt_or_ge v (u + j) with h3 | h3
    · exact h1 v hv1 h3
    · have : v = u + j := by omega
      rw [this]
      exact h2

theorem Rf_zero : Rf n e W G 0 = fun _ => false := by
  funext x
  unfold Rf
  exact decide_eq_false (by rintro ⟨d, h1, h2, _⟩; omega)

theorem Rf_succ (m : ℕ) (x : Fin n → Bool) :
    Rf n e W G (m + 1) x = (Rf n e W G m x || Bf n e W G (W - (m + 1)) (m + 1) x) := by
  unfold Rf
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    rcases Nat.lt_or_ge d (m + 1) with h4 | h4
    · exact Or.inl ⟨d, h4, h2, h3⟩
    · have : d = m + 1 := by omega
      subst this
      exact Or.inr h3
  · rintro (⟨d, h1, h2, h3⟩ | h)
    · exact ⟨d, by omega, h2, h3⟩
    · exact ⟨m + 1, by omega, by omega, h⟩

variable {ι : Type}

/-- The AND for level u = W - d: 2 d - 1 gates. -/
theorem chainA (hN : ∀ t : Fin n → Bool, (List.ofFn t).length = n) (u d k : ℕ) (hd : 1 ≤ d)
    (hu : u + d = W) (Q : ((Fin n → Bool) → Bool) → Prop)
    (h : Built n (fun x : Fin n → Bool => List.ofFn x) k Q)
    (hT : ∀ j, j + 1 ≤ e + W → Q (thr n n j))
    (hG : ∀ v, u ≤ v → v < W → Q (G u v)) :
    Built n (fun x : Fin n → Bool => List.ofFn x) (k + (2 * d - 1))
      (fun φ => Q φ ∨ φ = Bf n e W G u d) := by
  have inner : ∀ j, j + 1 ≤ d →
      Built n (fun x : Fin n → Bool => List.ofFn x) (k + 2 * j)
        (fun φ => Q φ ∨ φ = Bf n e W G u j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine built_weaken n _ h ?_ le_rfl
      rintro φ (h | rfl)
      · exact h
      · rw [Bf_zero]
        exact hT _ (by omega)
    | succ j ih =>
      intro hj
      have s1 := ih (by omega)
      have s2 := built_or n _ hN s1 (a := G u (u + j)) (b := thr n n (e + (u + j) + 1))
        (Or.inl (hG _ (by omega) (by omega))) (Or.inl (hT _ (by omega)))
      have s3 := built_and n _ hN s2 (Or.inl (Or.inr rfl)) (Or.inr rfl)
      refine built_weaken n _ s3 ?_ (by omega)
      rintro φ (h | rfl)
      · exact Or.inl (Or.inl (Or.inl h))
      · refine Or.inr (funext fun x => ?_)
        rw [Bf_succ]
        congr 1
        unfold Hf
        have : u + j + 1 < W := by omega
        rw [decide_eq_true this, Bool.true_and]
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have s1 := inner j le_rfl
  have s2 := built_and n _ hN s1 (b := G u (u + j)) (Or.inr rfl) (Or.inl (hG _ (by omega) (by omega)))
  refine built_weaken n _ s2 ?_ (by omega)
  rintro φ (h | rfl)
  · exact Or.inl (Or.inl h)
  · refine Or.inr (funext fun x => ?_)
    rw [Bf_succ]
    congr 1
    unfold Hf
    have : ¬ (u + j + 1 < W) := by omega
    rw [decide_eq_false this, Bool.false_and, Bool.or_false]

/-- All levels: m^2 + m more gates for the top m levels. -/
theorem chainR (hN : ∀ t : Fin n → Bool, (List.ofFn t).length = n) (k : ℕ)
    (Q : ((Fin n → Bool) → Bool) → Prop)
    (h : Built n (fun x : Fin n → Bool => List.ofFn x) k Q)
    (hF : Q (fun _ => false))
    (hT : ∀ j, j + 1 ≤ e + W → Q (thr n n j))
    (hG : ∀ u v, u ≤ v → v < W → Q (G u v)) : ∀ m, m ≤ W →
    Built n (fun x : Fin n → Bool => List.ofFn x) (k + m * m + m)
      (fun φ => Q φ ∨ φ = Rf n e W G m) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine built_weaken n _ h ?_ (by omega)
    rintro φ (h | rfl)
    · exact h
    · rw [Rf_zero]
      exact hF
  | succ m ih =>
    intro hm
    have s1 := ih (by omega)
    have s2 := chainA n e W G hN (W - (m + 1)) (m + 1) _ (by omega) (by omega) _ s1
      (fun j hj => Or.inl (hT j hj)) (fun v h1 h2 => Or.inl (hG _ v h1 h2))
    have s3 := built_or n _ hN s2 (Or.inl (Or.inr rfl)) (Or.inr rfl)
    refine built_weaken n _ s3 ?_ ?_
    · rintro φ (h | rfl)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (funext fun x => Rf_succ n e W G m x)
    · have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega

end combine

theorem main (n e w S : ℕ) (f : (Fin n → Bool) → Bool) (g : ℕ → ℕ → Circuit) (hW : 1 ≤ w)
    (hg : ∀ a b : ℕ, e ≤ a → a ≤ b → b + 1 ≤ e + w →
      Monotone2 (g a b) ∧ (g a b).size ≤ S ∧
      (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = a →
        f x = true → (g a b).eval (List.ofFn x) = true) ∧
      (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = b →
        f x = false → (g a b).eval (List.ofFn x) = false)) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ w * w * S + 2 * n * (e + w) + w * w + w ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card + 1 ≤ e + w →
        M.eval (List.ofFn x) = f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h1, h2, h3, h4⟩ := hg e e le_rfl le_rfl (by omega)
    refine ⟨g e e, h1, ?_, ?_⟩
    · have : S ≤ w * w * S := Nat.le_mul_of_pos_left _ (Nat.mul_pos hW hW)
      omega
    · intro x hx1 hx2
      have h0 : (Finset.univ.filter (fun i : Fin 0 => x i = true)).card = 0 := by simp
      rw [h0] at hx1
      have he : e = 0 := by omega
      subst he
      cases hf : f x
      · exact h4 x h0 hf
      · exact h3 x h0 hf
  · have hN : ∀ t : Fin n → Bool, (List.ofFn t).length = n := fun t => by simp
    obtain ⟨K, hK⟩ : ∃ K, e + w = K + 1 := ⟨e + w - 1, by omega⟩
    have B1 := thr_built n K n le_rfl
    let Dfam : ℕ × ℕ → List Gate := fun p => (g (e + p.1) (e + p.2)).gates
    let L : List (ℕ × ℕ) :=
      ((List.range w) ×ˢ (List.range w)).filter (fun p => decide (p.1 ≤ p.2))
    have hLmem : ∀ u v, u ≤ v → v < w → (u, v) ∈ L := by
      intro u v h1 h2
      have h3 : (u, v) ∈ (List.range w) ×ˢ (List.range w) := by
        simp only [List.mem_product, List.mem_range]
        omega
      exact List.mem_filter.mpr ⟨h3, decide_eq_true h1⟩
    have hL : ∀ p ∈ L, Mono (Dfam p) ∧ (Dfam p).length ≤ S := by
      rintro ⟨u, v⟩ hp
      obtain ⟨h3, h4⟩ := List.mem_filter.mp hp
      simp only [List.mem_product, List.mem_range] at h3
      have h5 : u ≤ v := of_decide_eq_true h4
      obtain ⟨m1, m2, _, _⟩ := hg (e + u) (e + v) (by omega) (by omega) (by omega)
      exact ⟨m1, m2⟩
    have hLlen : L.length ≤ w * w := by
      have h1 : L.length ≤ ((List.range w) ×ˢ (List.range w)).length := List.length_filter_le _ _
      rw [List.length_product, List.length_range] at h1
      exact h1
    have B2 := embedfamily n _ hN Dfam S _ _ B1 (Or.inl (Or.inr (Or.inl rfl))) L hL
    let G : ℕ → ℕ → (Fin n → Bool) → Bool := fun u v x => (g (e + u) (e + v)).eval (List.ofFn x)
    have B3 := chainR n e w G hN _ _ B2 (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      (fun j hj => Or.inl (Or.inr ⟨j, by omega, rfl⟩))
      (fun u v h1 h2 => Or.inr ⟨(u, v), hLmem u v h1 h2, (g (e + u) (e + v)).output, rfl⟩) w le_rfl
    obtain ⟨gs, hm, hl, hP⟩ := B3
    obtain ⟨idx, _, hidx⟩ := hP _ (Or.inr rfl)
    refine ⟨⟨gs, idx⟩, hm, ?_, ?_⟩
    · show gs.length ≤ _
      have h1 : L.length * S ≤ w * w * S := Nat.mul_le_mul_right S hLlen
      have h2 : 2 * n * (e + w) = 2 * n * K + 2 * n := by rw [hK]; ring
      omega
    · intro x hx1 hx2
      show (W gs (List.ofFn x)).getD idx false = f x
      rw [hidx x]
      have ht : ∀ j, thr n n j x =
          decide (j ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card) := fun j => by
        unfold thr
        rw [cnt_full]
      obtain ⟨c, hc⟩ : ∃ c, (Finset.univ.filter (fun i : Fin n => x i = true)).card = c := ⟨_, rfl⟩
      rw [hc] at hx1 hx2 ht
      cases hf : f x
      · unfold Rf
        refine decide_eq_false ?_
        rintro ⟨d, h1, h2, h3⟩
        unfold Bf at h3
        simp only [Bool.and_eq_true, decide_eq_true_eq, ht] at h3
        obtain ⟨t1, t2⟩ := h3
        have t3 := t2 (c - e) (by omega) (by omega)
        unfold Hf at t3
        have e1 : e + (c - e) = c := by omega
        have t4 : G (w - d) (c - e) x = false := by
          show (g (e + (w - d)) (e + (c - e))).eval (List.ofFn x) = false
          rw [e1]
          exact (hg (e + (w - d)) c (by omega) (by omega) (by omega)).2.2.2 x hc hf
        rw [t4, ht, e1] at t3
        simp at t3
      · unfold Rf
        refine decide_eq_true ⟨e + w - c, by omega, by omega, ?_⟩
        have e1 : e + (w - (e + w - c)) = c := by omega
        unfold Bf
        rw [ht, e1]
        simp only [le_refl, decide_true, Bool.true_and, decide_eq_true_eq]
        intro v hv1 hv2
        unfold Hf
        have t4 : G (w - (e + w - c)) v x = true := by
          show (g (e + (w - (e + w - c))) (e + v)).eval (List.ofFn x) = true
          rw [e1]
          exact (hg c (e + v) (by omega) (by omega) (by omega)).2.2.1 x hc hf
        rw [t4]
        rfl

end PEqualNP.Outside.L_clb_487_aux

theorem PEqualNP.Outside.L_clb_487 : ∀ (n e W S : ℕ) (f : (Fin n → Bool) → Bool) (g : ℕ → ℕ → PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ W → e + W ≤ n + 1 →
  (∀ a b : ℕ, e ≤ a → a ≤ b → b + 1 ≤ e + W →
    PEqualNP.MetaComplexity.Monotone2 (g a b) ∧ (g a b).size ≤ S ∧
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = a →
      f x = true → (g a b).eval (List.ofFn x) = true) ∧
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = b →
      f x = false → (g a b).eval (List.ofFn x) = false)) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ W * W * S + 2 * n * (e + W) + W * W + W ∧
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card + 1 ≤ e + W →
      M.eval (List.ofFn x) = f x :=   fun n e W S f g hW _ hg => PEqualNP.Outside.L_clb_487_aux.main n e W S f g hW hg
