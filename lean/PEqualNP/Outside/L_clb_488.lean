import Mathlib
import PEqualNP.Defs

/-
L-clb-488. Idea: put s i for the value of the circuit P i (false from i = m on); the sequence s is sorted, so the wanted
value is the parity of the number of true entries of a sorted sequence of length 2^(T+1) - 1 >= m, T = clog2(m/2 + 1).
One NOT gate halves the length: with h = 2^T - 1 and nu = NOT s h, the sequence z j = (s j AND nu) OR s (h+1+j), j < h, is
the lower half of s if s h is false and the upper half if it is true; it is sorted, and its number of true entries differs
from that of s by 0 or by h + 1 = 2^T, an even number. A sequence of length 1 is its own parity.
Gates: one constant false, the m circuits (placed behind each other with shifted wire numbers), and for each of the T halvings
one NOT gate and 2 h AND/OR gates: under 4 * 2^T in all.

The wire-list model W of Circuit.wires and its append lemmas follow the pattern of koolkao's merged L-meta-427 / L-meta-425
files (Apache-2.0); the builder (Avail, Built) is the one of jascal's L-clb-450 and L-meta-25456 files.
-/

namespace PEqualNP.Outside.L_clb_488_aux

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

section builtN

variable {ι : Type} (N : ℕ) (inp : ι → List Bool)

def FanIn (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

/-- The number of NOT gates, counted as the statement counts them. -/
def nots (gs : List Gate) : ℕ := (gs.filter (fun g => g.op.eval [true] = false)).length

/-- As `Built`, with NOT gates allowed: at most `k` gates, at most `c` of them NOT gates. -/
def BuiltN (k c : ℕ) (P : (ι → Bool) → Prop) : Prop :=
  ∃ gs, FanIn gs ∧ gs.length ≤ k ∧ nots gs ≤ c ∧ ∀ φ, P φ → Avail N inp gs φ

theorem builtN_of_built {k : ℕ} {P : (ι → Bool) → Prop} (h : Built N inp k P) : BuiltN N inp k 0 P := by
  obtain ⟨gs, hm, hl, hP⟩ := h
  refine ⟨gs, ?_, hl, ?_, hP⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := hm g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · unfold nots
    have : gs.filter (fun g => g.op.eval [true] = false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg
      obtain ⟨h1, _⟩ := hm g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h1 | h1 <;> simp [h1, GateOp.eval]
    rw [this]
    simp

theorem builtN_weaken {k k' c c' : ℕ} {P Q : (ι → Bool) → Prop} (h : BuiltN N inp k c P)
    (hQ : ∀ φ, Q φ → P φ) (hk : k ≤ k') (hc : c ≤ c') : BuiltN N inp k' c' Q := by
  obtain ⟨gs, hm, hl, hn, hP⟩ := h
  exact ⟨gs, hm, le_trans hl hk, le_trans hn hc, fun φ hφ => hP φ (hQ φ hφ)⟩

variable (hN : ∀ t, (inp t).length = N)
include hN

theorem builtN_gate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    {k c c' : ℕ} (hc : c + (if op.eval [true] = false then 1 else 0) ≤ c')
    {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : BuiltN N inp k c P) (ha : P a) (hb : P b) :
    BuiltN N inp (k + 1) c' (fun φ => P φ ∨ φ = fun t => op.eval [a t, b t]) := by
  obtain ⟨gs, hm, hl, hn, hP⟩ := h
  obtain ⟨i, hi, hia⟩ := hP a ha
  obtain ⟨j, hj, hjb⟩ := hP b hb
  refine ⟨gs ++ [⟨op, [i, j]⟩], ?_, by simp only [List.length_append, List.length_singleton]; omega,
    ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg
    · rw [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hop
  · unfold nots at hn ⊢
    rw [List.filter_append, List.length_append]
    by_cases h1 : op.eval [true] = false
    · simp only [h1, ite_true] at hc
      have : ([(⟨op, [i, j]⟩ : Gate)].filter (fun g => g.op.eval [true] = false)).length ≤ 1 :=
        le_trans (List.length_filter_le _ _) (by simp)
      omega
    · have : [(⟨op, [i, j]⟩ : Gate)].filter (fun g => g.op.eval [true] = false) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g hg
        rw [List.mem_singleton] at hg
        subst hg
        simpa using h1
      rw [this]
      simp only [List.length_nil]
      omega
  · rintro φ (hφ | rfl)
    · exact avail_mono N inp hN _ (hP φ hφ)
    · refine ⟨N + gs.length, by simp, fun t => ?_⟩
      have := W_new gs ⟨op, [i, j]⟩ (inp t)
      rw [hN] at this
      rw [this]
      simp only [List.map_cons, List.map_nil]
      rw [hia t, hjb t]

theorem builtN_or {k c : ℕ} {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : BuiltN N inp k c P)
    (ha : P a) (hb : P b) : BuiltN N inp (k + 1) c (fun φ => P φ ∨ φ = fun t => a t || b t) := by
  refine builtN_weaken N inp (builtN_gate N inp hN GateOp.or (Or.inr (Or.inl rfl))
    (by simp [GateOp.eval]) h ha hb) ?_ le_rfl le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

theorem builtN_and {k c : ℕ} {P : (ι → Bool) → Prop} {a b : ι → Bool} (h : BuiltN N inp k c P)
    (ha : P a) (hb : P b) : BuiltN N inp (k + 1) c (fun φ => P φ ∨ φ = fun t => a t && b t) := by
  refine builtN_weaken N inp (builtN_gate N inp hN GateOp.and (Or.inl rfl)
    (by simp [GateOp.eval]) h ha hb) ?_ le_rfl le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

theorem builtN_not {k c : ℕ} {P : (ι → Bool) → Prop} {a : ι → Bool} (h : BuiltN N inp k c P)
    (ha : P a) : BuiltN N inp (k + 1) (c + 1) (fun φ => P φ ∨ φ = fun t => !a t) := by
  refine builtN_weaken N inp (builtN_gate N inp hN GateOp.not (Or.inr (Or.inr rfl))
    (c' := c + 1) (by split <;> omega) h ha ha) ?_ le_rfl le_rfl
  rintro φ (h | rfl)
  · exact Or.inl h
  · refine Or.inr (funext fun t => ?_)
    simp [GateOp.eval]

end builtN

section parity

variable {ι : Type}

/-- The number of true values among the first `L` functions is odd. -/
def par (y : ℕ → ι → Bool) (L : ℕ) (x : ι) : Bool :=
  decide ((∑ j ∈ Finset.range L, if y j x = true then 1 else 0) % 2 = 1)

/-- The half of a sorted sequence that still varies: the lower half if the middle is false, else the upper half. -/
def zz (y : ℕ → ι → Bool) (h : ℕ) (j : ℕ) (x : ι) : Bool :=
  (y j x && !y h x) || y (h + 1 + j) x

theorem anti (y : ℕ → ι → Bool) (hy : ∀ j x, y (j + 1) x = true → y j x = true) :
    ∀ i j, i ≤ j → ∀ x, y j x = true → y i x = true := by
  intro i j hij x
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ j _ ih =>
    intro h
    exact ih (hy j x h)

theorem zz_sorted (y : ℕ → ι → Bool) (hy : ∀ j x, y (j + 1) x = true → y j x = true) (h : ℕ) :
    ∀ j x, zz y h (j + 1) x = true → zz y h j x = true := by
  intro j x hz
  unfold zz at hz ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hz ⊢
  rcases hz with ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨hy j x h1, h2⟩
  · exact Or.inr (hy _ x h1)

theorem par_step (y : ℕ → ι → Bool) (hy : ∀ j x, y (j + 1) x = true → y j x = true) (h : ℕ)
    (heven : (h + 1) % 2 = 0) (x : ι) : par y (h + 1 + h) x = par (zz y h) h x := by
  have key : (∑ j ∈ Finset.range (h + 1 + h), if y j x = true then 1 else 0) % 2 =
      (∑ j ∈ Finset.range h, if zz y h j x = true then 1 else 0) % 2 := by
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    cases hm : y h x
    · have e1 : ∀ j, y (h + 1 + j) x = false := by
        intro j
        by_contra hc
        have h1 : y (h + 1 + j) x = true := by simpa using hc
        have := anti y hy h (h + 1 + j) (by omega) x h1
        rw [hm] at this
        exact Bool.false_ne_true this
      have e2 : (∑ j ∈ Finset.range h, if y (h + 1 + j) x = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [e1 j])
      have e3 : (∑ j ∈ Finset.range h, if zz y h j x = true then 1 else 0) =
          ∑ j ∈ Finset.range h, if y j x = true then 1 else 0 :=
        Finset.sum_congr rfl (fun j _ => by simp [zz, hm, e1 j])
      rw [e2, e3]
      simp
    · have e1 : ∀ j, j ≤ h → y j x = true := fun j hj => anti y hy j h hj x hm
      have e2 : (∑ j ∈ Finset.range h, if y j x = true then 1 else 0) = h := by
        rw [Finset.sum_congr rfl (fun j hj => by
          rw [e1 j (le_of_lt (Finset.mem_range.mp hj))]
          rfl
          : ∀ j ∈ Finset.range h, (if y j x = true then 1 else 0) = 1)]
        simp
      have e3 : (∑ j ∈ Finset.range h, if zz y h j x = true then 1 else 0) =
          ∑ j ∈ Finset.range h, if y (h + 1 + j) x = true then 1 else 0 :=
        Finset.sum_congr rfl (fun j _ => by simp [zz, hm])
      rw [e2, e3]
      simp only [ite_true]
      omega
  unfold par
  rw [key]

variable (N : ℕ) (inp : ι → List Bool)
variable (hN : ∀ t, (inp t).length = N)
include hN

/-- The parity of a sorted sequence of length 2^(T+1) - 1: T NOT gates, under 4 * 2^T gates. -/
theorem par_built : ∀ (T : ℕ) (y : ℕ → ι → Bool), (∀ j x, y (j + 1) x = true → y j x = true) →
    ∀ (k c : ℕ) (P : (ι → Bool) → Prop), BuiltN N inp k c P →
    (∀ j, j < 2 ^ (T + 1) - 1 → P (y j)) →
    BuiltN N inp (k + (4 * 2 ^ T - 4)) (c + T) (fun φ => P φ ∨ φ = par y (2 ^ (T + 1) - 1)) := by
  intro T
  induction T with
  | zero =>
    intro y hy k c P h hP
    refine builtN_weaken N inp h ?_ (by omega) (by omega)
    rintro φ (h | rfl)
    · exact h
    · have : par y (2 ^ (0 + 1) - 1) = y 0 := by
        funext x
        unfold par
        rw [show 2 ^ (0 + 1) - 1 = 1 from rfl, Finset.sum_range_one]
        cases hx : y 0 x <;> simp
      rw [this]
      exact hP 0 (by norm_num)
  | succ T ih =>
    intro y hy k c P h hP
    have hpos : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    have hpow : 2 ^ (T + 1) = 2 * 2 ^ T := by ring
    have hpow2 : 2 ^ (T + 1 + 1) = 4 * 2 ^ T := by ring
    obtain ⟨hh, hhd⟩ : ∃ hh, 2 ^ (T + 1) = hh + 1 := ⟨2 ^ (T + 1) - 1, by omega⟩
    have hL : 2 ^ (T + 1 + 1) - 1 = hh + 1 + hh := by omega
    have hL' : 2 ^ (T + 1) - 1 = hh := by omega
    have s1 := builtN_not N inp hN h (hP hh (by omega))
    have inner : ∀ j, j ≤ hh → BuiltN N inp (k + 1 + 2 * j) (c + 1)
        (fun φ => (P φ ∨ φ = fun t => !y hh t) ∨ ∃ j', j' < j ∧ φ = zz y hh j') := by
      intro j
      induction j with
      | zero =>
        intro _
        refine builtN_weaken N inp s1 ?_ le_rfl le_rfl
        rintro φ (h | ⟨j', h1, _⟩)
        · exact h
        · omega
      | succ j ihj =>
        intro hj
        have t1 := ihj (by omega)
        have t2 := builtN_and N inp hN t1 (a := y j) (b := fun t => !y hh t)
          (Or.inl (Or.inl (hP j (by omega)))) (Or.inl (Or.inr rfl))
        have t3 := builtN_or N inp hN t2 (a := fun t => y j t && !y hh t) (b := y (hh + 1 + j))
          (Or.inr rfl) (Or.inl (Or.inl (Or.inl (hP _ (by omega)))))
        refine builtN_weaken N inp t3 ?_ (by omega) le_rfl
        rintro φ (h | ⟨j', h1, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases Nat.lt_or_ge j' j with h2 | h2
          · exact Or.inl (Or.inl (Or.inr ⟨j', h2, rfl⟩))
          · have : j' = j := by omega
            subst this
            exact Or.inr rfl
    have s2 := inner hh le_rfl
    have s3 := ih (zz y hh) (zz_sorted y hy hh) _ _ _ s2
      (fun j hj => Or.inr ⟨j, by omega, rfl⟩)
    refine builtN_weaken N inp s3 ?_ (by omega) (by omega)
    rintro φ (h | rfl)
    · exact Or.inl (Or.inl (Or.inl h))
    · refine Or.inr ?_
      rw [hL, hL']
      funext x
      exact par_step y hy hh (by omega) x

end parity

theorem main (n m S : ℕ) (Pc : ℕ → Circuit) (hm : 1 ≤ m)
    (hP : ∀ i, i < m → Monotone2 (Pc i) ∧ (Pc i).size ≤ S)
    (hch : ∀ i, i + 1 < m → ∀ x : Fin n → Bool,
      (Pc (i + 1)).eval (List.ofFn x) = true → (Pc i).eval (List.ofFn x) = true) :
    ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 (m / 2 + 1) ∧
      C.size ≤ m * S + m + 4 * 2 ^ Nat.clog 2 (m / 2 + 1) ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) =
        decide (((Finset.range m).filter (fun i => (Pc i).eval (List.ofFn x) = true)).card % 2 = 1) := by
  have hN : ∀ t : Fin n → Bool, (List.ofFn t).length = n := fun t => by simp
  obtain ⟨T, hTdef⟩ : ∃ T, Nat.clog 2 (m / 2 + 1) = T := ⟨_, rfl⟩
  have hT : m / 2 + 1 ≤ 2 ^ T := by
    rw [← hTdef]
    exact Nat.le_pow_clog (by norm_num) _
  rw [hTdef]
  let s : ℕ → (Fin n → Bool) → Bool := fun i x => if i < m then (Pc i).eval (List.ofFn x) else false
  have hs : ∀ j x, s (j + 1) x = true → s j x = true := by
    intro j x h
    by_cases hj : j + 1 < m
    · have hj' : j < m := by omega
      simp only [s, hj, hj', ite_true] at h ⊢
      exact hch j hj x h
    · simp [s, hj] at h
  have B0 : Built n (fun x : Fin n → Bool => List.ofFn x) 0 (fun _ => False) :=
    ⟨[], by intro g hg; simp at hg, le_rfl, fun φ h => h.elim⟩
  have B1 := built_const n _ hN false B0
  have B2 := embedfamily n _ hN (fun i => (Pc i).gates) S _ _ B1 (Or.inr rfl) (List.range m)
    (fun i hi => hP i (List.mem_range.mp hi))
  rw [List.length_range] at B2
  have B3 := par_built n _ hN T s hs _ _ _ (builtN_of_built n _ B2) (by
    intro j _
    by_cases hj : j < m
    · refine Or.inr ⟨j, List.mem_range.mpr hj, (Pc j).output, ?_⟩
      funext x
      simp only [s, hj, ite_true]
      rfl
    · refine Or.inl (Or.inr ?_)
      funext x
      simp [s, hj])
  obtain ⟨gs, hf, hl, hn, hPp⟩ := B3
  obtain ⟨idx, _, hidx⟩ := hPp _ (Or.inr rfl)
  have hpos : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  refine ⟨⟨gs, idx⟩, hf, ?_, ?_, ?_⟩
  · show (gs.filter (fun g => g.op.eval [true] = false)).length ≤ T
    unfold nots at hn
    omega
  · show gs.length ≤ _
    omega
  · intro x
    show (W gs (List.ofFn x)).getD idx false = _
    rw [hidx x]
    unfold par
    have hpow : 2 ^ (T + 1) = 2 * 2 ^ T := by ring
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ (T + 1) - 1 = m + r := ⟨2 ^ (T + 1) - 1 - m, by omega⟩
    have key : (∑ j ∈ Finset.range (2 ^ (T + 1) - 1), if s j x = true then 1 else 0) =
        ((Finset.range m).filter (fun i => (Pc i).eval (List.ofFn x) = true)).card := by
      rw [hr, Finset.sum_range_add, Finset.card_filter]
      have z : (∑ j ∈ Finset.range r, if s (m + j) x = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [s])
      rw [z, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      simp [s, this]
    rw [key]

end PEqualNP.Outside.L_clb_488_aux

theorem PEqualNP.Outside.L_clb_488 : ∀ (n m S : ℕ) (P : ℕ → PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ m →
  (∀ i : ℕ, i < m → PEqualNP.MetaComplexity.Monotone2 (P i) ∧ (P i).size ≤ S) →
  (∀ i : ℕ, i + 1 < m → ∀ x : Fin n → Bool,
    (P (i + 1)).eval (List.ofFn x) = true → (P i).eval (List.ofFn x) = true) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 (m / 2 + 1) ∧
    C.size ≤ m * S + m + 4 * 2 ^ Nat.clog 2 (m / 2 + 1) ∧
    ∀ x : Fin n → Bool,
      C.eval (List.ofFn x) =
        decide (((Finset.range m).filter (fun i => (P i).eval (List.ofFn x) = true)).card % 2 = 1) :=   fun n m S P hm hP hch => PEqualNP.Outside.L_clb_488_aux.main n m S P hm hP hch
