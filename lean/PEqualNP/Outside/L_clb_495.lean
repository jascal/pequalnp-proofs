import Mathlib
import PEqualNP.Defs

/-
L-clb-495. Idea: every input of restriction j is at most every input of a later restriction j' (blocks before j are true in both,
block j is free against true, the blocks between are false against true, block j' is false against free, the rest grows).
An AND/OR circuit is monotone, so a wire that is not constant under restriction j is constantly true under every later
restriction and constantly false under every earlier one: each gate is non-constant under at most one restriction.
Under restriction j the circuit is rebuilt on the k free inputs with one gate for each non-constant gate (a gate with a constant
argument is constant or a copy of its other argument), and a constant output costs at most one gate. So S j is at most the
number of gates that are non-constant under restriction j, plus one, and these sets of gates are disjoint.

The wire-list model W of Circuit.wires and its append lemmas follow the pattern of koolkao's merged L-meta-427 / L-meta-425
files (Apache-2.0); the builder (Avail, Mono) is the one of jascal's L-clb-450 and L-meta-25456 files.
-/

namespace PEqualNP.Outside.L_clb_495_aux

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

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (f f' : ℕ → Bool)
    (h : ∀ i, f i = true → f' i = true) : op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro H b ⟨i, hi, rfl⟩
    exact h i (H _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hb⟩

/-- AND/OR gate lists are monotone in the input. -/
theorem W_mono (x x' : List Bool) (hlen : x.length = x'.length)
    (hx : ∀ i, x.getD i false = true → x'.getD i false = true) : ∀ cs : List Gate, Mono cs →
    ∀ i, (W cs x).getD i false = true → (W cs x').getD i false = true := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil =>
    intro _ i
    exact hx i
  | append_singleton cs g ih =>
    intro hm i
    have ih' := ih (fun q hq => hm q (List.mem_append_left _ hq))
    obtain ⟨hop, _⟩ := hm g (List.mem_append_right _ (List.mem_singleton_self g))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    by_cases hi : i = x.length + cs.length
    · subst hi
      rw [W_new]
      rw [hlen, W_new]
      exact eval_mono g.op hop g.inputs _ _ ih'
    · rw [W_other cs g x i hi, W_other cs g x' i (by rw [← hlen]; exact hi)]
      exact ih' i

section sim

variable {ι : Type} (Nd : ℕ) (inp : ι → List Bool)
variable (hN : ∀ t, (inp t).length = Nd)
include hN

theorem avail_append {gs : List Gate} {φ : ι → Bool} (ext : List Gate) (h : Avail Nd inp gs φ) :
    Avail Nd inp (gs ++ ext) φ := by
  induction ext using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton e g ih =>
    rw [← List.append_assoc]
    exact avail_mono Nd inp hN g ih

theorem avail_gate (op : GateOp) {gs : List Gate} {a b : ι → Bool} (ha : Avail Nd inp gs a)
    (hb : Avail Nd inp gs b) :
    ∃ g : Gate, (g.op = op ∧ g.inputs.length ≤ 2) ∧
      Avail Nd inp (gs ++ [g]) (fun t => op.eval [a t, b t]) := by
  obtain ⟨i, hi, hia⟩ := ha
  obtain ⟨j, hj, hjb⟩ := hb
  refine ⟨⟨op, [i, j]⟩, ⟨rfl, by simp⟩, Nd + gs.length, by simp, fun t => ?_⟩
  have := W_new gs ⟨op, [i, j]⟩ (inp t)
  rw [hN] at this
  rw [this]
  simp only [List.map_cons, List.map_nil]
  rw [hia t, hjb t]

variable (N : ℕ) (src : ι → List Bool) (hsrc : ∀ t, (src t).length = N)
include hsrc

/-- An AND/OR gate list `cs`, read on the inputs `src t`, is rebuilt on the inputs `inp t`: every wire is constant or
available, and the new list has at most one gate for each gate of `cs` that is not constant. -/
theorem sim
    (h0 : ∀ i, (∃ c, (fun t => (src t).getD i false) = fun _ => c) ∨
      Avail Nd inp [] (fun t => (src t).getD i false)) :
    ∀ cs : List Gate, Mono cs →
    ∃ (gs : List Gate) (S : Finset ℕ), Mono gs ∧
      (∀ i, (∃ c, (fun t => (W cs (src t)).getD i false) = fun _ => c) ∨
        Avail Nd inp gs (fun t => (W cs (src t)).getD i false)) ∧
      (∀ q ∈ S, q < cs.length ∧ ¬ ∃ c, (fun t => (W cs (src t)).getD (N + q) false) = fun _ => c) ∧
      gs.length ≤ S.card := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨[], ∅, by intro g hg; simp at hg, h0, by intro q hq; simp at hq, by simp⟩
  | append_singleton cs g ih =>
    intro hm
    obtain ⟨gs, S, hgm, hinv, hS, hlen⟩ := ih (fun q hq => hm q (List.mem_append_left _ hq))
    obtain ⟨hop, hfan⟩ := hm g (List.mem_append_right _ (List.mem_singleton_self g))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have hnew : (fun t => (W (cs ++ [g]) (src t)).getD (N + cs.length) false) =
        fun t => g.op.eval (g.inputs.map fun i => (W cs (src t)).getD i false) := by
      funext t
      have := W_new cs g (src t)
      rw [hsrc] at this
      exact this
    have hold : ∀ i, i ≠ N + cs.length → (fun t => (W (cs ++ [g]) (src t)).getD i false) =
        fun t => (W cs (src t)).getD i false :=
      fun i hi => funext fun t => W_other cs g (src t) i (by rw [hsrc]; exact hi)
    have nil_mono : Mono ([] : List Gate) := by intro g hg; simp at hg
    have claim : (∃ c, (fun t => g.op.eval (g.inputs.map fun i => (W cs (src t)).getD i false)) =
          fun _ => c) ∨
        ∃ ext : List Gate, ext.length ≤ 1 ∧ Mono ext ∧
          Avail Nd inp (gs ++ ext)
            (fun t => g.op.eval (g.inputs.map fun i => (W cs (src t)).getD i false)) := by
      obtain ⟨op, ins⟩ := g
      match ins, hfan with
      | [], _ => exact Or.inl ⟨op.eval [], rfl⟩
      | [i1], _ =>
        have e : (fun t => op.eval ([i1].map fun i => (W cs (src t)).getD i false)) =
            fun t => (W cs (src t)).getD i1 false := by
          funext t
          rcases hop with rfl | rfl <;> simp [GateOp.eval]
        rw [e]
        rcases hinv i1 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨[], by simp, nil_mono, by simpa using h⟩
      | [i1, i2], _ =>
        rcases hinv i1 with ⟨c1, hc1⟩ | hA1
        · rcases hinv i2 with ⟨c2, hc2⟩ | hA2
          · refine Or.inl ⟨op.eval [c1, c2], funext fun t => ?_⟩
            show op.eval [(W cs (src t)).getD i1 false, (W cs (src t)).getD i2 false] = _
            rw [congrFun hc1 t, congrFun hc2 t]
          · have e : (fun t => op.eval ([i1, i2].map fun i => (W cs (src t)).getD i false)) =
                fun t => op.eval [c1, (W cs (src t)).getD i2 false] := by
              funext t
              show op.eval [(W cs (src t)).getD i1 false, (W cs (src t)).getD i2 false] = _
              rw [congrFun hc1 t]
            rw [e]
            rcases hop with rfl | rfl <;> cases c1
            · exact Or.inl ⟨false, funext fun t => by simp [GateOp.eval]⟩
            · refine Or.inr ⟨[], by simp, nil_mono, ?_⟩
              have e2 : (fun t => GateOp.and.eval [true, (W cs (src t)).getD i2 false]) =
                  fun t => (W cs (src t)).getD i2 false := by
                funext t; simp [GateOp.eval]
              rw [e2]
              simpa using hA2
            · refine Or.inr ⟨[], by simp, nil_mono, ?_⟩
              have e2 : (fun t => GateOp.or.eval [false, (W cs (src t)).getD i2 false]) =
                  fun t => (W cs (src t)).getD i2 false := by
                funext t; simp [GateOp.eval]
              rw [e2]
              simpa using hA2
            · exact Or.inl ⟨true, funext fun t => by simp [GateOp.eval]⟩
        · rcases hinv i2 with ⟨c2, hc2⟩ | hA2
          · have e : (fun t => op.eval ([i1, i2].map fun i => (W cs (src t)).getD i false)) =
                fun t => op.eval [(W cs (src t)).getD i1 false, c2] := by
              funext t
              show op.eval [(W cs (src t)).getD i1 false, (W cs (src t)).getD i2 false] = _
              rw [congrFun hc2 t]
            rw [e]
            rcases hop with rfl | rfl <;> cases c2
            · exact Or.inl ⟨false, funext fun t => by simp [GateOp.eval]⟩
            · refine Or.inr ⟨[], by simp, nil_mono, ?_⟩
              have e2 : (fun t => GateOp.and.eval [(W cs (src t)).getD i1 false, true]) =
                  fun t => (W cs (src t)).getD i1 false := by
                funext t; simp [GateOp.eval]
              rw [e2]
              simpa using hA1
            · refine Or.inr ⟨[], by simp, nil_mono, ?_⟩
              have e2 : (fun t => GateOp.or.eval [(W cs (src t)).getD i1 false, false]) =
                  fun t => (W cs (src t)).getD i1 false := by
                funext t; simp [GateOp.eval]
              rw [e2]
              simpa using hA1
            · exact Or.inl ⟨true, funext fun t => by simp [GateOp.eval]⟩
          · obtain ⟨g', ⟨o', l'⟩, A⟩ := avail_gate Nd inp hN op hA1 hA2
            refine Or.inr ⟨[g'], by simp, ?_, A⟩
            intro q hq
            rw [List.mem_singleton] at hq
            subst hq
            refine ⟨?_, l'⟩
            rw [o']
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            exact hop
      | _ :: _ :: _ :: _, h => simp at h
    have oldS : ∀ q ∈ S, q < (cs ++ [g]).length ∧
        ¬ ∃ c, (fun t => (W (cs ++ [g]) (src t)).getD (N + q) false) = fun _ => c := by
      intro q hq
      obtain ⟨h1, h2⟩ := hS q hq
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [hold (N + q) (by omega)]
      exact h2
    by_cases hconst : ∃ c, (fun t => g.op.eval (g.inputs.map fun i => (W cs (src t)).getD i false)) =
        fun _ => c
    · refine ⟨gs, S, hgm, ?_, oldS, hlen⟩
      intro i
      by_cases hi : i = N + cs.length
      · subst hi
        rw [hnew]
        exact Or.inl hconst
      · rw [hold i hi]
        exact hinv i
    · obtain ⟨ext, hel, hem, hA⟩ := claim.resolve_left hconst
      refine ⟨gs ++ ext, insert cs.length S, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hgm q hq
        · exact hem q hq
      · intro i
        by_cases hi : i = N + cs.length
        · subst hi
          rw [hnew]
          exact Or.inr hA
        · rw [hold i hi]
          rcases hinv i with h | h
          · exact Or.inl h
          · exact Or.inr (avail_append Nd inp hN ext h)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · refine ⟨by simp, ?_⟩
          rw [hnew]
          exact hconst
        · exact oldS q hq
      · rw [Finset.card_insert_of_notMem (fun h => by have := (hS _ h).1; omega)]
        simp only [List.length_append]
        omega

end sim

section final

variable (m k r : ℕ) (a : Fin m → Fin r → Bool)

/-- Restriction j: blocks before j true, blocks after j false, block j free, the rest a j. -/
def rho (j : Fin m) (y : Fin k → Bool) : Fin (m * k + r) → Bool := fun p =>
  if (p : ℕ) < m * k then
    (if (p : ℕ) / k < (j : ℕ) then true
     else if (j : ℕ) < (p : ℕ) / k then false
     else (List.ofFn y).getD ((p : ℕ) % k) false)
  else (List.ofFn (a j)).getD ((p : ℕ) - m * k) false

theorem rho_getD (j : Fin m) (y : Fin k → Bool) (i : ℕ) :
    (List.ofFn (rho m k r a j y)).getD i false =
      if i < m * k then
        (if i / k < j.val then true
         else if j.val < i / k then false
         else (List.ofFn y).getD (i % k) false)
      else if i < m * k + r then (List.ofFn (a j)).getD (i - m * k) false else false := by
  by_cases hi : i < m * k + r
  · refine (ofFn_getD (rho m k r a j y) ⟨i, hi⟩).trans ?_
    unfold rho
    by_cases h1 : i < m * k
    · simp only [h1, ite_true]
    · simp only [h1, ite_false, hi, ite_true]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [List.length_ofFn]; omega)]
    have h1 : ¬ i < m * k := by omega
    simp only [h1, ite_false, hi]
    rfl

theorem rho_le (ha : ∀ j j' : Fin m, j ≤ j' → ∀ u : Fin r, a j u = true → a j' u = true)
    (j j' : Fin m) (hjj : j < j') (y y' : Fin k → Bool) (i : ℕ) :
    (List.ofFn (rho m k r a j y)).getD i false = true →
      (List.ofFn (rho m k r a j' y')).getD i false = true := by
  have hv : j.val < j'.val := Fin.lt_def.mp hjj
  rw [rho_getD, rho_getD]
  by_cases h1 : i < m * k
  · simp only [h1, ite_true]
    by_cases h2 : i / k < j.val
    · have h5 : i / k < j'.val := by omega
      simp only [h5, ite_true]
      exact fun _ => trivial
    · by_cases h3 : j.val < i / k
      · simp only [h2, h3, ite_true, ite_false]
        intro h
        exact absurd h Bool.false_ne_true
      · have h5 : i / k < j'.val := by omega
        simp only [h5, ite_true]
        exact fun _ => trivial
  · simp only [h1, ite_false]
    by_cases h4 : i < m * k + r
    · simp only [h4, ite_true]
      have hu : i - m * k < r := by omega
      rw [show (List.ofFn (a j)).getD (i - m * k) false = a j ⟨i - m * k, hu⟩ from
        ofFn_getD (a j) ⟨_, hu⟩,
        show (List.ofFn (a j')).getD (i - m * k) false = a j' ⟨i - m * k, hu⟩ from
        ofFn_getD (a j') ⟨_, hu⟩]
      exact ha j j' (le_of_lt hjj) _
    · simp only [h4, ite_false]
      exact fun h => h

theorem base (j : Fin m) (i : ℕ) :
    (∃ c, (fun y : Fin k → Bool => (List.ofFn (rho m k r a j y)).getD i false) = fun _ => c) ∨
      Avail k (fun y : Fin k → Bool => List.ofFn y) []
        (fun y : Fin k → Bool => (List.ofFn (rho m k r a j y)).getD i false) := by
  by_cases h1 : i < m * k
  · by_cases h2 : i / k < j.val
    · exact Or.inl ⟨true, funext fun y => by rw [rho_getD]; simp only [h1, h2, ite_true]⟩
    · by_cases h3 : j.val < i / k
      · exact Or.inl ⟨false, funext fun y => by rw [rho_getD]; simp only [h1, h2, h3, ite_true, ite_false]⟩
      · have hk : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at h1
          · exact hk
        refine Or.inr ⟨i % k, by have := Nat.mod_lt i hk; simp only [List.length_nil]; omega, fun y => ?_⟩
        show (List.ofFn y).getD (i % k) false = (List.ofFn (rho m k r a j y)).getD i false
        rw [rho_getD]
        simp only [h1, h2, h3, ite_true, ite_false]
  · exact Or.inl ⟨if i < m * k + r then (List.ofFn (a j)).getD (i - m * k) false else false,
      funext fun y => by rw [rho_getD]; simp only [h1, ite_false]⟩

theorem main (Γ : Circuit) (o : Fin m → ℕ) (S : Fin m → ℕ) (hΓ : Monotone2 Γ)
    (ha : ∀ j j' : Fin m, j ≤ j' → ∀ u : Fin r, a j u = true → a j' u = true)
    (hS : ∀ j : Fin m, ∀ D : Circuit, Monotone2 D →
      (∀ y : Fin k → Bool, D.eval (List.ofFn y) =
        (W Γ.gates (List.ofFn (rho m k r a j y))).getD (o j) false) → S j ≤ D.size) :
    ∑ j : Fin m, S j ≤ Γ.size + m := by
  have hNk : ∀ y : Fin k → Bool, (List.ofFn y).length = k := fun y => by simp
  have H : ∀ j : Fin m, ∃ (gs : List Gate) (Sj : Finset ℕ), Mono gs ∧
      (∀ i, (∃ c, (fun y : Fin k → Bool =>
          (W Γ.gates (List.ofFn (rho m k r a j y))).getD i false) = fun _ => c) ∨
        Avail k (fun y : Fin k → Bool => List.ofFn y) gs
          (fun y : Fin k → Bool => (W Γ.gates (List.ofFn (rho m k r a j y))).getD i false)) ∧
      (∀ q ∈ Sj, q < Γ.gates.length ∧ ¬ ∃ c, (fun y : Fin k → Bool =>
          (W Γ.gates (List.ofFn (rho m k r a j y))).getD (m * k + r + q) false) = fun _ => c) ∧
      gs.length ≤ Sj.card :=
    fun j => sim k (fun y : Fin k → Bool => List.ofFn y) hNk (m * k + r)
      (fun y : Fin k → Bool => List.ofFn (rho m k r a j y)) (fun y => by simp)
      (base m k r a j) Γ.gates hΓ
  choose gsf Sf h1 h2 h3 h4 using H
  have hSj : ∀ j, S j ≤ (Sf j).card + 1 := by
    intro j
    rcases h2 j (o j) with ⟨c, hc⟩ | ⟨idx, _, hidx⟩
    · cases c
      · have h5 := hS j ⟨[], k⟩ (by intro g hg; simp at hg) (fun y => by
          show (List.ofFn y).getD k false = _
          rw [congrFun hc y, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]
          rfl)
        have e : (⟨[], k⟩ : Circuit).size = 0 := rfl
        omega
      · have h5 := hS j ⟨[⟨GateOp.and, []⟩], k⟩ (by
            intro g hg
            rw [List.mem_singleton] at hg
            subst hg
            exact ⟨Set.mem_insert _ _, by simp⟩) (fun y => by
          rw [congrFun hc y]
          have h6 := W_new [] ⟨GateOp.and, []⟩ (List.ofFn y)
          simp only [List.nil_append, List.length_ofFn, List.length_nil, Nat.add_zero] at h6
          show (W [⟨GateOp.and, []⟩] (List.ofFn y)).getD k false = true
          rw [h6]
          rfl)
        have e : (⟨[⟨GateOp.and, []⟩], k⟩ : Circuit).size = 1 := rfl
        omega
    · have h5 := hS j ⟨gsf j, idx⟩ (h1 j) (fun y => hidx y)
      have h6 := h4 j
      have e : (⟨gsf j, idx⟩ : Circuit).size = (gsf j).length := rfl
      omega
  have hdisj : ∀ j j' : Fin m, j < j' → Disjoint (Sf j) (Sf j') := by
    intro j j' hjj
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨_, hn⟩ := h3 j q hq
    obtain ⟨_, hn'⟩ := h3 j' q hq'
    have ex1 : ∃ y, (W Γ.gates (List.ofFn (rho m k r a j y))).getD (m * k + r + q) false = true := by
      by_contra hc
      refine hn ⟨false, funext fun y => ?_⟩
      by_contra hy
      exact hc ⟨y, by simpa using hy⟩
    have ex2 : ∃ y', (W Γ.gates (List.ofFn (rho m k r a j' y'))).getD (m * k + r + q) false = false := by
      by_contra hc
      refine hn' ⟨true, funext fun y => ?_⟩
      by_contra hy
      exact hc ⟨y, by simpa using hy⟩
    obtain ⟨y, hy⟩ := ex1
    obtain ⟨y', hy'⟩ := ex2
    have := W_mono (List.ofFn (rho m k r a j y)) (List.ofFn (rho m k r a j' y')) (by simp)
      (rho_le m k r a ha j j' hjj y y') Γ.gates hΓ _ hy
    rw [hy'] at this
    exact Bool.false_ne_true this
  have hcard : (Finset.univ.biUnion Sf).card = ∑ j : Fin m, (Sf j).card :=
    Finset.card_biUnion (fun j _ j' _ hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdisj j j' h
      · exact (hdisj j' j h).symm)
  have hsub : Finset.univ.biUnion Sf ⊆ Finset.range Γ.gates.length := by
    intro q hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_range.mpr (h3 j q hj).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range, hcard] at hle
  calc ∑ j : Fin m, S j ≤ ∑ j : Fin m, ((Sf j).card + 1) := Finset.sum_le_sum (fun j _ => hSj j)
    _ = ∑ j : Fin m, (Sf j).card + m := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ Γ.size + m := by
      show _ ≤ Γ.gates.length + m
      omega

end final

end PEqualNP.Outside.L_clb_495_aux

theorem PEqualNP.Outside.L_clb_495 : ∀ (m k r : ℕ) (Γ : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin m → ℕ)
  (a : Fin m → Fin r → Bool) (S : Fin m → ℕ),
  PEqualNP.MetaComplexity.Monotone2 Γ →
  (∀ j j' : Fin m, j ≤ j' → ∀ u : Fin r, a j u = true → a j' u = true) →
  (∀ j : Fin m, ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
    (∀ y : Fin k → Bool,
      D.eval (List.ofFn y) =
        (Γ.wires (List.ofFn (fun p : Fin (m * k + r) =>
          if (p : ℕ) < m * k then
            (if (p : ℕ) / k < (j : ℕ) then true
             else if (j : ℕ) < (p : ℕ) / k then false
             else (List.ofFn y).getD ((p : ℕ) % k) false)
          else (List.ofFn (a j)).getD ((p : ℕ) - m * k) false))).getD (o j) false) →
    S j ≤ D.size) →
  ∑ j : Fin m, S j ≤ Γ.size + m :=   fun m k r Γ o a S hΓ ha hS => PEqualNP.Outside.L_clb_495_aux.main m k r a Γ o S hΓ ha hS
