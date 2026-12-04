import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135932

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def M : ℕ := 18446744073709551615

def XS : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def L0 : List ℕ := XS ++ [0]

def gtab : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def Reach : ℕ → ℕ → Prop
  | 0, t => t ∈ XS ∨ t = 0
  | d + 1, t => Reach d t ∨ t = M ∨ (∃ a, Reach d a ∧ t = M ^^^ a) ∨
      ∃ a b, Reach d a ∧ Reach d b ∧ (t = a &&& b ∨ t = a ||| b)

theorem reach_succ (d t : ℕ) : Reach (d + 1) t ↔ (Reach d t ∨ t = M ∨ (∃ a, Reach d a ∧ t = M ^^^ a) ∨
    ∃ a b, Reach d a ∧ Reach d b ∧ (t = a &&& b ∨ t = a ||| b)) := Iff.rfl

theorem reach_zero (t : ℕ) : Reach 0 t ↔ (t ∈ XS ∨ t = 0) := Iff.rfl

theorem reach_mono {d e : ℕ} (h : d ≤ e) {t : ℕ} (ht : Reach d t) : Reach e t := by
  induction h with
  | refl => exact ht
  | step _ ih => exact (reach_succ _ _).2 (Or.inl ih)

theorem M_lt : M < 2 ^ 64 := by decide +kernel

theorem XS_lt : ∀ t ∈ XS, t < 2 ^ 64 := by decide +kernel

theorem reach_lt : ∀ (d t : ℕ), Reach d t → t < 2 ^ 64
  | 0, t, h => by
      rcases (reach_zero t).1 h with h | h
      · exact XS_lt t h
      · subst h; decide +kernel
  | d + 1, t, h => by
      rcases (reach_succ d t).1 h with h | h | ⟨a, ha, h⟩ | ⟨a, b, ha, hb, h | h⟩
      · exact reach_lt d t h
      · subst h; exact M_lt
      · subst h; exact Nat.xor_lt_two_pow M_lt (reach_lt d a ha)
      · subst h; exact Nat.and_lt_two_pow _ (reach_lt d b hb)
      · subst h; exact Nat.or_lt_two_pow (reach_lt d a ha) (reach_lt d b hb)

theorem hMbit : ∀ i < 64, M.testBit i = true := by decide +kernel

def Inv (idx : ℕ) (w : List Bool) (tw dw : List ℕ) : Prop :=
  w.length = tw.length ∧ dw.length = tw.length ∧
  ∀ i, w.getD i false = (tw.getD i 0).testBit idx ∧ Reach (dw.getD i 0) (tw.getD i 0)

theorem getD_snoc {α : Type} (l : List α) (v d : α) (i : ℕ) :
    (l ++ [v]).getD i d = if i < l.length then l.getD i d else if i = l.length then v else d := by
  by_cases h : i < l.length
  · rw [if_pos h, List.getD_append _ _ _ _ h]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h)]
    by_cases h2 : i = l.length
    · subst h2; simp
    · rw [if_neg h2]
      apply List.getD_eq_default
      show 1 ≤ i - l.length
      omega

theorem gate0 (idx : ℕ) (hidx : idx < 64) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) :
    op.eval [] = (gtab op []).testBit idx ∧ Reach (0 + 1) (gtab op []) := by
  have hM : M.testBit idx = true := hMbit idx hidx
  rcases hop with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [hM]; rfl
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inr (Or.inl rfl))
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [Nat.zero_testBit]; rfl
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inl ((reach_zero _).2 (Or.inr rfl)))
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [hM]; rfl
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inr (Or.inl rfl))

theorem gate1 (idx : ℕ) (hidx : idx < 64) (op : GateOp) (wa : Bool) (A da : ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (ha : wa = A.testBit idx) (ra : Reach da A) :
    op.eval [wa] = (gtab op [A]).testBit idx ∧ Reach (max da 0 + 1) (gtab op [A]) := by
  have hM : M.testBit idx = true := hMbit idx hidx
  have ra' : Reach (max da 0) A := reach_mono (le_max_left _ _) ra
  subst ha
  rcases hop with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; simp [GateOp.eval]
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inl ra')
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; simp [GateOp.eval]
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inl ra')
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [Nat.testBit_xor, hM]; simp [GateOp.eval]
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inr (Or.inr (Or.inl ⟨A, ra', rfl⟩)))

theorem gate2 (idx : ℕ) (hidx : idx < 64) (op : GateOp) (wa wb : Bool) (A B da db : ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (ha : wa = A.testBit idx) (hb : wb = B.testBit idx) (ra : Reach da A) (rb : Reach db B) :
    op.eval [wa, wb] = (gtab op [A, B]).testBit idx ∧ Reach (max da (max db 0) + 1) (gtab op [A, B]) := by
  have hM : M.testBit idx = true := hMbit idx hidx
  have ra' : Reach (max da (max db 0)) A := reach_mono (le_max_left _ _) ra
  have rb' : Reach (max da (max db 0)) B := reach_mono (le_trans (le_max_left _ _) (le_max_right _ _)) rb
  subst ha
  subst hb
  rcases hop with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [Nat.testBit_and]; simp [GateOp.eval]
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inr (Or.inr (Or.inr ⟨A, B, ra', rb', Or.inl rfl⟩)))
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [Nat.testBit_or]; simp [GateOp.eval]
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inr (Or.inr (Or.inr ⟨A, B, ra', rb', Or.inr rfl⟩)))
  · refine ⟨?_, ?_⟩
    · simp only [gtab]; rw [Nat.testBit_xor, hM]; simp [GateOp.eval]
    · simp only [gtab]; exact (reach_succ _ _).2 (Or.inr (Or.inr (Or.inl ⟨A, ra', rfl⟩)))

theorem gate_ok (idx : ℕ) (hidx : idx < 64) (w : List Bool) (tw dw : List ℕ) (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h3 : ∀ i, w.getD i false = (tw.getD i 0).testBit idx ∧ Reach (dw.getD i 0) (tw.getD i 0)) :
    op.eval (ins.map fun i => w.getD i false) = (gtab op (ins.map fun i => tw.getD i 0)).testBit idx ∧
    Reach ((ins.map fun i => dw.getD i 0).foldr max 0 + 1) (gtab op (ins.map fun i => tw.getD i 0)) := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp only [List.map_nil, List.foldr_nil]
    exact gate0 idx hidx op hop
  · simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    exact gate1 idx hidx op _ _ _ hop (h3 a).1 (h3 a).2
  · simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    exact gate2 idx hidx op _ _ _ _ _ _ hop (h3 a).1 (h3 b).1 (h3 a).2 (h3 b).2
  · simp only [List.length_cons] at hlen
    omega

theorem inv_step (idx : ℕ) (hidx : idx < 64) (w : List Bool) (tw dw : List ℕ) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) (hlen : g.inputs.length ≤ 2)
    (h : Inv idx w tw dw) :
    Inv idx (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (tw ++ [gtab g.op (g.inputs.map fun i => tw.getD i 0)])
      (dw ++ [(g.inputs.map fun i => dw.getD i 0).foldr max 0 + 1]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun i => ?_⟩
  simp only [getD_snoc, h1, h2]
  by_cases hi : i < tw.length
  · simp only [if_pos hi]
    exact h3 i
  · simp only [if_neg hi]
    by_cases hi2 : i = tw.length
    · simp only [if_pos hi2]
      exact gate_ok idx hidx w tw dw g.op g.inputs hop hlen h3
    · simp only [if_neg hi2]
      exact ⟨by simp, (reach_zero _).2 (Or.inr rfl)⟩

theorem inv_fold (idx : ℕ) (hidx : idx < 64) : ∀ (gs : List Gate) (w : List Bool) (tw dw : List ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
    Inv idx w tw dw →
    Inv idx (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w)
      (gs.foldl (fun w g => w ++ [gtab g.op (g.inputs.map fun i => w.getD i 0)]) tw)
      (gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) dw)
  | [], _, _, _, _, h => h
  | g :: gs, w, tw, dw, hg, h => by
      simp only [List.foldl_cons]
      exact inv_fold idx hidx gs _ _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
        (inv_step idx hidx w tw dw g (hg g (by simp)).1 (hg g (by simp)).2 h)

theorem idx_lt : ∀ x : Fin 6 → Bool, tableIndex x < 64 := by decide +kernel

theorem idx_surj : ∀ i : Fin 64, tableIndex (fun j : Fin 6 => (i : ℕ).testBit j) = i := by decide +kernel

theorem base_bits : ∀ x : Fin 6 → Bool, ∀ i : Fin 6,
    (List.ofFn x).getD i false = (XS.getD i 0).testBit (tableIndex x) := by decide +kernel

theorem base_mem : ∀ i : Fin 6, XS.getD i 0 ∈ XS := by decide +kernel

theorem inv0 (x : Fin 6 → Bool) : Inv (tableIndex x) (List.ofFn x) XS (List.replicate 6 0) := by
  refine ⟨by simp [XS], by simp [XS], fun i => ?_⟩
  have hd : (List.replicate 6 0).getD i 0 = 0 := by
    by_cases hi : i < 6
    · exact List.getD_replicate _ hi
    · exact List.getD_eq_default _ _ (by simp; omega)
  rw [hd]
  by_cases hi : i < 6
  · exact ⟨base_bits x ⟨i, hi⟩, (reach_zero _).2 (Or.inl (base_mem ⟨i, hi⟩))⟩
  · have e1 : (List.ofFn x).getD i false = false := List.getD_eq_default _ _ (by simp; omega)
    have e2 : XS.getD i 0 = 0 := List.getD_eq_default _ _ (by simp [XS]; omega)
    rw [e1, e2]
    exact ⟨by simp, (reach_zero _).2 (Or.inr rfl)⟩

def allR (L : List ℕ) (p : ℕ → Bool) : Bool := List.rec true (fun a _ ih => Bool.rec false ih (p a)) L

theorem allR_spec (L : List ℕ) (p : ℕ → Bool) (h : allR L p = true) : ∀ x ∈ L, p x = true := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    have h' : (Bool.rec false (allR l p) (p a) : Bool) = true := h
    cases hp : p a with
    | false => rw [hp] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hp] at h'
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hp
      · exact ih h' x hx

def anyR (L : List ℕ) (q : ℕ → Bool) : Bool := List.rec false (fun a _ ih => Bool.rec ih true (q a)) L

theorem anyR_spec (L : List ℕ) (q : ℕ → Bool) (h : anyR L q = true) : ∃ x ∈ L, q x = true := by
  induction L with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    have h' : (Bool.rec (anyR l q) true (q a) : Bool) = true := h
    cases hq : q a with
    | true => exact ⟨a, by simp, hq⟩
    | false =>
      rw [hq] at h'
      obtain ⟨x, hx, hqx⟩ := ih h'
      exact ⟨x, List.mem_cons_of_mem _ hx, hqx⟩

def memB (L : List ℕ) (t : ℕ) : Bool := List.rec false (fun a _ ih => Bool.rec ih true (Nat.beq a t)) L

theorem memB_spec (L : List ℕ) (t : ℕ) (h : memB L t = true) : t ∈ L := by
  induction L with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    have h' : (Bool.rec (memB l t) true (Nat.beq a t) : Bool) = true := h
    cases hq : Nat.beq a t with
    | true => rw [Nat.eq_of_beq_eq_true hq]; simp
    | false =>
      rw [hq] at h'
      exact List.mem_cons_of_mem _ (ih h')

def allLvlR (L : List ℕ) (p : ℕ → Bool) : Bool :=
  allR L p && p M && allR L (fun a => p (M ^^^ a)) &&
  allR L (fun a => allR L fun b => Bool.rec false (p (a ||| b)) (p (a &&& b)))

theorem pair_spec (x y : Bool) (h : (Bool.rec false y x : Bool) = true) : x = true ∧ y = true := by
  cases x with
  | false => exact absurd h Bool.false_ne_true
  | true => exact ⟨rfl, h⟩

theorem allLvlR_spec (L : List ℕ) (p : ℕ → Bool) (h : allLvlR L p = true) (d : ℕ) (hL : ∀ t, Reach d t → t ∈ L) :
    ∀ t, Reach (d + 1) t → p t = true := by
  simp only [allLvlR, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro t ht
  rcases (reach_succ d t).1 ht with ht | ht | ⟨a, ha, ht⟩ | ⟨a, b, ha, hb, ht | ht⟩
  · exact allR_spec L p h1 t (hL t ht)
  · subst ht; exact h2
  · subst ht; exact allR_spec L _ h3 a (hL a ha)
  · subst ht; exact (pair_spec _ _ (allR_spec L _ (allR_spec L _ h4 a (hL a ha)) b (hL b hb))).1
  · subst ht; exact (pair_spec _ _ (allR_spec L _ (allR_spec L _ h4 a (hL a ha)) b (hL b hb))).2

def pf (f : ℕ) (lmin lmax : List ℕ) (a : ℕ) : Bool :=
  !(Nat.beq a f) && !(Nat.beq (M ^^^ a) f) &&
  (!(Nat.beq (a &&& f) f) || lmin.any (fun m => Nat.beq (m &&& a) m)) &&
  (!(Nat.beq (a ||| f) f) || lmax.any (fun m => Nat.beq (m ||| a) m))

theorem pf_spec (f : ℕ) (lmin lmax : List ℕ) (a : ℕ) (h : pf f lmin lmax a = true) :
    a ≠ f ∧ M ^^^ a ≠ f ∧ (a &&& f = f → ∃ m ∈ lmin, m &&& a = m) ∧ (a ||| f = f → ∃ m ∈ lmax, m ||| a = m) := by
  simp only [pf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨Nat.ne_of_beq_eq_false h1, Nat.ne_of_beq_eq_false h2, fun he => ?_, fun he => ?_⟩
  · rcases h3 with h3 | ⟨m, hm, hb⟩
    · exact absurd he (Nat.ne_of_beq_eq_false h3)
    · exact ⟨m, hm, Nat.eq_of_beq_eq_true hb⟩
  · rcases h4 with h4 | ⟨m, hm, hb⟩
    · exact absurd he (Nat.ne_of_beq_eq_false h4)
    · exact ⟨m, hm, Nat.eq_of_beq_eq_true hb⟩

def side (f : ℕ) (lmin lmax : List ℕ) : Bool :=
  lmin.all (fun m => Nat.beq (m &&& f) f && lmin.all (fun m' => !(Nat.beq (m &&& m') f))) &&
  lmax.all (fun m => Nat.beq (m ||| f) f && lmax.all (fun m' => !(Nat.beq (m ||| m') f)))

theorem side_spec (f : ℕ) (lmin lmax : List ℕ) (h : side f lmin lmax = true) :
    (∀ m ∈ lmin, m &&& f = f ∧ ∀ m' ∈ lmin, m &&& m' ≠ f) ∧ (∀ m ∈ lmax, m ||| f = f ∧ ∀ m' ∈ lmax, m ||| m' ≠ f) := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun m hm => ⟨Nat.eq_of_beq_eq_true (h.1 m hm).1, fun m' hm' => Nat.ne_of_beq_eq_false ((h.1 m hm).2 m' hm')⟩,
    fun m hm => ⟨Nat.eq_of_beq_eq_true (h.2 m hm).1, fun m' hm' => Nat.ne_of_beq_eq_false ((h.2 m hm).2 m' hm')⟩⟩

theorem and_cert {m m' a b f : ℕ} (h1 : m &&& a = m) (h2 : m' &&& b = m') (h3 : m &&& f = f) (h4 : m' &&& f = f)
    (h5 : f = a &&& b) : m &&& m' = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun t => Nat.testBit t i) h1
  have e2 := congrArg (fun t => Nat.testBit t i) h2
  have e3 := congrArg (fun t => Nat.testBit t i) h3
  have e4 := congrArg (fun t => Nat.testBit t i) h4
  have e5 := congrArg (fun t => Nat.testBit t i) h5
  simp only [Nat.testBit_and] at e1 e2 e3 e4 e5 ⊢
  revert e1 e2 e3 e4 e5
  cases m.testBit i <;> cases m'.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases f.testBit i <;> simp

theorem or_cert {m m' a b f : ℕ} (h1 : m ||| a = m) (h2 : m' ||| b = m') (h3 : m ||| f = f) (h4 : m' ||| f = f)
    (h5 : f = a ||| b) : m ||| m' = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun t => Nat.testBit t i) h1
  have e2 := congrArg (fun t => Nat.testBit t i) h2
  have e3 := congrArg (fun t => Nat.testBit t i) h3
  have e4 := congrArg (fun t => Nat.testBit t i) h4
  have e5 := congrArg (fun t => Nat.testBit t i) h5
  simp only [Nat.testBit_or] at e1 e2 e3 e4 e5 ⊢
  revert e1 e2 e3 e4 e5
  cases m.testBit i <;> cases m'.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases f.testBit i <;> simp

theorem and_abs (a b : ℕ) : a &&& (a &&& b) = a &&& b ∧ b &&& (a &&& b) = a &&& b := by
  constructor <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem or_abs (a b : ℕ) : a ||| (a ||| b) = a ||| b ∧ b ||| (a ||| b) = a ||| b := by
  constructor <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem and_sub {b c f : ℕ} (h : (b &&& c) &&& f = f) : b &&& f = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun t => Nat.testBit t i) h
  simp only [Nat.testBit_and] at e ⊢
  revert e
  cases b.testBit i <;> cases c.testBit i <;> cases f.testBit i <;> simp

theorem or_sub {b c f : ℕ} (h : (b ||| c) ||| f = f) : b ||| f = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun t => Nat.testBit t i) h
  simp only [Nat.testBit_or] at e ⊢
  revert e
  cases b.testBit i <;> cases c.testBit i <;> cases f.testBit i <;> simp

theorem xor_flip {u f : ℕ} (e : M ^^^ u = f) : u = M ^^^ f := by
  rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem imp_spec {x y : ℕ} {c : Bool} (h : (!(Nat.beq x y) || c) = true) (e : x = y) : c = true := by
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact absurd e (Nat.ne_of_beq_eq_false h)
  · exact h

theorem ne_spec {x y : ℕ} (h : (!(Nat.beq x y)) = true) : x ≠ y := by
  simp only [Bool.not_eq_true'] at h
  exact Nat.ne_of_beq_eq_false h

def covMin (lmin : List ℕ) (u : ℕ) : Bool := lmin.any (fun m => Nat.beq (m &&& u) m)

def covMax (lmax : List ℕ) (u : ℕ) : Bool := lmax.any (fun m => Nat.beq (m ||| u) m)

theorem covMin_spec (lmin : List ℕ) (u : ℕ) (h : covMin lmin u = true) : ∃ m ∈ lmin, m &&& u = m := by
  obtain ⟨m, hm, hb⟩ := List.any_eq_true.1 h
  exact ⟨m, hm, Nat.eq_of_beq_eq_true hb⟩

theorem covMax_spec (lmax : List ℕ) (u : ℕ) (h : covMax lmax u = true) : ∃ m ∈ lmax, m ||| u = m := by
  obtain ⟨m, hm, hb⟩ := List.any_eq_true.1 h
  exact ⟨m, hm, Nat.eq_of_beq_eq_true hb⟩

/-- all checks for the candidates `b &&& c` and `b ||| c`, `c` in `L`; the rare tests run only for the few `b` that can pass them -/
def rowOK (L lmin lmax : List ℕ) (f b : ℕ) : Bool :=
  allR L (fun c => (!(Nat.beq ((b ||| c) &&& f) f) || covMin lmin (b ||| c)) &&
                   (!(Nat.beq ((b &&& c) ||| f) f) || covMax lmax (b &&& c))) &&
  (!(Nat.beq (b ||| f) f) || allR L (fun c => !(Nat.beq ((b ||| c) ||| f) f) || covMax lmax (b ||| c))) &&
  (!(Nat.beq (b &&& f) f) || allR L (fun c => !(Nat.beq ((b &&& c) &&& f) f) || covMin lmin (b &&& c))) &&
  (!(Nat.beq (b ||| (M ^^^ f)) (M ^^^ f)) || allR L (fun c => !(Nat.beq (b ||| c) (M ^^^ f)))) &&
  (!(Nat.beq (b &&& (M ^^^ f)) (M ^^^ f)) || allR L (fun c => !(Nat.beq (b &&& c) (M ^^^ f))))

abbrev P (f : ℕ) (lmin lmax : List ℕ) (u : ℕ) : Prop :=
  u ≠ f ∧ M ^^^ u ≠ f ∧ (u &&& f = f → ∃ m ∈ lmin, m &&& u = m) ∧ (u ||| f = f → ∃ m ∈ lmax, m ||| u = m)

theorem row_spec (L lmin lmax : List ℕ) (f b : ℕ)
    (sA : ∀ m ∈ lmin, m &&& f = f ∧ ∀ m' ∈ lmin, m &&& m' ≠ f)
    (sO : ∀ m ∈ lmax, m ||| f = f ∧ ∀ m' ∈ lmax, m ||| m' ≠ f)
    (h : rowOK L lmin lmax f b = true) : ∀ c ∈ L, P f lmin lmax (b &&& c) ∧ P f lmin lmax (b ||| c) := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩ := h
  intro c hc
  have h1c := allR_spec L _ h1 c hc
  simp only [Bool.and_eq_true] at h1c
  obtain ⟨t1, t4⟩ := h1c
  have covA_or : (b ||| c) &&& f = f → ∃ m ∈ lmin, m &&& (b ||| c) = m := fun e => covMin_spec _ _ (imp_spec t1 e)
  have covO_and : (b &&& c) ||| f = f → ∃ m ∈ lmax, m ||| (b &&& c) = m := fun e => covMax_spec _ _ (imp_spec t4 e)
  have covO_or : (b ||| c) ||| f = f → ∃ m ∈ lmax, m ||| (b ||| c) = m := fun e =>
    covMax_spec _ _ (imp_spec (allR_spec L _ (imp_spec h2 (or_sub e)) c hc) e)
  have covA_and : (b &&& c) &&& f = f → ∃ m ∈ lmin, m &&& (b &&& c) = m := fun e =>
    covMin_spec _ _ (imp_spec (allR_spec L _ (imp_spec h3 (and_sub e)) c hc) e)
  have nA : b &&& c ≠ f := by
    intro e
    obtain ⟨m, hm, e1⟩ := covA_and (by rw [e]; exact Nat.and_self f)
    rw [e] at e1
    have hmf : m = f := e1.symm.trans (sA m hm).1
    exact (sA m hm).2 m hm (by rw [hmf]; exact Nat.and_self f)
  have nO : b ||| c ≠ f := by
    intro e
    obtain ⟨m, hm, e1⟩ := covO_or (by rw [e]; exact Nat.or_self f)
    rw [e] at e1
    have hmf : m = f := e1.symm.trans (sO m hm).1
    exact (sO m hm).2 m hm (by rw [hmf]; exact Nat.or_self f)
  have xA : M ^^^ (b &&& c) ≠ f := by
    intro e
    have eg : b &&& c = M ^^^ f := xor_flip e
    have hb : b &&& (M ^^^ f) = M ^^^ f := by rw [← eg]; exact (and_abs b c).1
    exact ne_spec (allR_spec L _ (imp_spec h6 hb) c hc) eg
  have xO : M ^^^ (b ||| c) ≠ f := by
    intro e
    have eg : b ||| c = M ^^^ f := xor_flip e
    have hb : b ||| (M ^^^ f) = M ^^^ f := by rw [← eg]; exact (or_abs b c).1
    exact ne_spec (allR_spec L _ (imp_spec h5 hb) c hc) eg
  exact ⟨⟨nA, xA, covA_and, covO_and⟩, ⟨nO, xO, covA_or, covO_or⟩⟩

def chk3 (L lmin lmax : List ℕ) (f : ℕ) : Bool :=
  allR L (pf f lmin lmax) && pf f lmin lmax M && allR L (fun a => pf f lmin lmax (M ^^^ a)) &&
  allR L (rowOK L lmin lmax f)

theorem chk3_spec (L lmin lmax : List ℕ) (f : ℕ) (hs : side f lmin lmax = true) (h : chk3 L lmin lmax f = true)
    (hL : ∀ t, Reach 2 t → t ∈ L) : ∀ t, Reach 3 t → P f lmin lmax t := by
  obtain ⟨sA, sO⟩ := side_spec f lmin lmax hs
  simp only [chk3, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro t ht
  rcases (reach_succ 2 t).1 ht with ht | ht | ⟨a, ha, ht⟩ | ⟨a, b, ha, hb, ht | ht⟩
  · exact pf_spec f lmin lmax t (allR_spec L _ h1 t (hL t ht))
  · subst ht; exact pf_spec f lmin lmax M h2
  · subst ht; exact pf_spec f lmin lmax _ (allR_spec L _ h3 a (hL a ha))
  · subst ht; exact (row_spec L lmin lmax f a sA sO (allR_spec L _ h4 a (hL a ha)) b (hL b hb)).1
  · subst ht; exact (row_spec L lmin lmax f a sA sO (allR_spec L _ h4 a (hL a ha)) b (hL b hb)).2

theorem top (f : ℕ) (lmin lmax : List ℕ) (hs : side f lmin lmax = true)
    (h3 : ∀ t, Reach 3 t → P f lmin lmax t) : ¬ Reach 4 f := by
  intro h
  obtain ⟨sA, sO⟩ := side_spec f lmin lmax hs
  rcases (reach_succ 3 f).1 h with h | h | ⟨a, ha, h⟩ | ⟨a, b, ha, hb, h | h⟩
  · exact (h3 f h).1 rfl
  · have hM : Reach 3 M := (reach_succ 2 M).2 (Or.inr (Or.inl rfl))
    exact (h3 M hM).1 h.symm
  · exact (h3 a ha).2.1 h.symm
  · obtain ⟨m, hm, e1⟩ := (h3 a ha).2.2.1 (by rw [h]; exact (and_abs a b).1)
    obtain ⟨m', hm', e2⟩ := (h3 b hb).2.2.1 (by rw [h]; exact (and_abs a b).2)
    exact (sA m hm).2 m' hm' (and_cert e1 e2 (sA m hm).1 (sA m' hm').1 h)
  · obtain ⟨m, hm, e1⟩ := (h3 a ha).2.2.2 (by rw [h]; exact (or_abs a b).1)
    obtain ⟨m', hm', e2⟩ := (h3 b hb).2.2.2 (by rw [h]; exact (or_abs a b).2)
    exact (sO m hm).2 m' hm' (or_cert e1 e2 (sO m hm).1 (sO m' hm').1 h)

theorem main (T K : ℕ) (L1 L2 lmin lmax : List ℕ) (hT : T < 2 ^ 64)
    (c1 : allLvlR L0 (memB L1) = true) (c2 : allLvlR L1 (memB L2) = true)
    (c3 : chk3 L2 lmin lmax T = true) (hs : side T lmin lmax = true) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
      C.size = K ∧ C.depth 6 ≤ 4 ∧
      ∀ x : Fin 6 → Bool,
        C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (T : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  rintro ⟨C, hF, -, -, hD, hE⟩
  have hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hF g hg
    exact ⟨by simpa using h.1, h.2⟩
  have hinv : ∀ x : Fin 6 → Bool, Inv (tableIndex x) (C.wires (List.ofFn x))
      (C.gates.foldl (fun w g => w ++ [gtab g.op (g.inputs.map fun i => w.getD i 0)]) XS) (C.depths 6) := fun x =>
    inv_fold _ (idx_lt x) C.gates _ _ _ hg (inv0 x)
  have hr : Reach (C.depth 6)
      ((C.gates.foldl (fun w g => w ++ [gtab g.op (g.inputs.map fun i => w.getD i 0)]) XS).getD C.output 0) :=
    ((hinv (fun _ => false)).2.2 C.output).2
  have hr4 := reach_mono hD hr
  have hlt := reach_lt _ _ hr4
  have heq : (C.gates.foldl (fun w g => w ++ [gtab g.op (g.inputs.map fun i => w.getD i 0)]) XS).getD C.output 0 = T := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 64
    · have hx := idx_surj ⟨i, hi⟩
      have h1 := ((hinv (fun j : Fin 6 => i.testBit j)).2.2 C.output).1
      have h2 := hE (fun j : Fin 6 => i.testBit j)
      simp only [hx] at h1 h2
      exact h1.symm.trans h2
    · have h64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt h64), Nat.testBit_lt_two_pow (lt_of_lt_of_le hT h64)]
  rw [heq] at hr4
  have l0 : ∀ t, Reach 0 t → t ∈ L0 := by
    intro t ht
    rcases (reach_zero t).1 ht with h | h
    · exact List.mem_append_left _ h
    · subst h; exact List.mem_append_right _ (by simp)
  have l1 : ∀ t, Reach 1 t → t ∈ L1 := fun t ht => memB_spec _ _ (allLvlR_spec L0 _ c1 0 l0 t ht)
  have l2 : ∀ t, Reach 2 t → t ∈ L2 := fun t ht => memB_spec _ _ (allLvlR_spec L1 _ c2 1 l1 t ht)
  exact top T lmin lmax hs (chk3_spec L2 lmin lmax T hs c3 l2) hr4

def L1 : List ℕ := [0, 4294967295, 281470681808895, 71777214294589695, 1085102592571150095, 3689348814741910323, 6148914691236517205, 9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880, 12297829382473034410, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456, 14757395258967641292, 17216961135462248174, 17294086455919964160, 17361376567555522560, 17361641477096079360, 17361641481138401520, 18085043209519168250, 18229723555195321596, 18374686483949813760, 18374966855136706560, 18374966859414961920, 18422818335611355050, 18432388630850633676, 18442521884633399280, 18446462598732840960, 18446462603027742720, 18446650250148948650, 18446687779573189836, 18446727516610621680, 18446742978492890880, 18446744069414584320, 18446744072277895850, 18446744072850558156, 18446744073456906480, 18446744073692839680, 18446744073709486080, 18446744073709551615]

def L2 : List ℕ := [0, 65535, 16711935, 252645135, 858993459, 1431655765, 2290649224, 2694881440, 2852170240, 2863267840, 2863311530, 3233857728, 3422604288, 3435921408, 3435973836, 4008636142, 4026593280, 4042260480, 4042322160, 4210752250, 4244438268, 4278190080, 4278255360, 4289396650, 4291624908, 4293984240, 4294901760, 4294945450, 4294954188, 4294963440, 4294967040, 4294967295, 1095216660735, 16557098929935, 56294136361779, 93823560602965, 150117696964744, 176609055252640, 186916976765440, 187647121162240, 187647121205930, 211930866303168, 224300372118528, 225176545394688, 225176545447116, 262705969688302, 263882790727680, 264913582817280, 264913582878960, 275951648832250, 278159262022908, 280375465082880, 280375465148160, 281105609588650, 281251638476748, 281406257299440, 281470681743360, 281470681787050, 281470681795788, 281470681805040, 281470681808640, 281470681808895, 281474976710655, 4222189076152335, 14355442858917939, 23925738098196565, 38281180957114504, 45036683478958240, 47850746051952640, 47851476185251840, 47851476196393130, 54044020174749888, 57420895262343168, 57421771422302208, 57421771435671756, 66992066674950382, 67553994426286080, 67555025202708480, 67555025218437360, 70369817935872250, 70932776479359228, 71776119061217280, 71776119077928960, 71776849222369450, 71776995251257548, 71777149870080240, 71777214277877760, 71777214289019050, 71777214291247308, 71777214293606640, 71777214294589440, 71777214294589695, 71777218572845055, 72057589759737855, 217020518514230019, 361700864190383365, 578721382704613384, 720586935663331840, 723390690314813440, 723401728212336640, 723401728380766730, 864704322795998208, 868068828377776128, 868082073854803968, 868082074056920076, 1012762419733073422, 1080863910820577280, 1080880403243335680, 1080880403494997760, 1083695196212432650, 1084258154755919628, 1085086035219578880, 1085086035472220160, 1085097073538173450, 1085099281151364108, 1085102528146640640, 1085102592318504960, 1085102592486935050, 1085102592520621068, 1085102592570167040, 1085102592571146240, 1085102592571150095, 1085102596613472255, 1085367506154029055, 1152657617789587455, 1229782938247303441, 2314885530818453536, 2449995581255328256, 2459528347070365696, 2459565875921944576, 2459565876494606882, 3458817291183992832, 3472275313511104512, 3472328295419215872, 3472328296227680304, 3617008641903833650, 3674937296789962752, 3674993371027341312, 3674993371882992384, 3684563667122271010, 3688504376926679856, 3689292519746568192, 3689292520605548544, 3689330050029789730, 3689345503322124336, 3689348595698578176, 3689348813882916864, 3689348814455579170, 3689348814691381296, 3689348814738567936, 3689348814741897216, 3689348814741910323, 3689348818177884159, 3689573991287357439, 3746770586177582079, 4557430888798830399, 4629771061636907072, 4899991162510656512, 4919056694140731392, 4919131751843889152, 4919131752989213764, 5764695485306654720, 5787125522518507520, 5787213825698693120, 5787213827046133840, 6076574518398440532, 6124895494649937920, 6124988951712235520, 6124988953138320640, 6144129543616877892, 6147507294877799760, 6148820866244280320, 6148820867675914240, 6148895926524396612, 6148909172203540560, 6148914326164296960, 6148914689804861440, 6148914690950186052, 6148914691152302160, 6148914691230946560, 6148914691236495360, 6148914691236517205, 6148914694099828735, 6149102338357723135, 6196766167432910335, 6872316419617283935, 8608480567731124087, 9223512776490647552, 9259400836029612032, 9259542121117908992, 9259542123273814144, 9799832791439900672, 9799982322739576832, 9799982325021313024, 9836011671804479616, 9838113385990848512, 9838113388281462784, 9838254675525664896, 9838262921862875136, 9838263503687778304, 9838263505843683456, 9838263505969514496, 9838263505978392576, 9838263505978427528, 9838263507982745599, 9838394858963271679, 9871759539315902719, 10344644715844964239, 11529215048752824320, 11529390967928913920, 11529390970613309440, 11565420317396476032, 11574251042342174720, 11574251045037015040, 11574392332281217152, 11574426966897500160, 11574427651397386240, 11574427653553291392, 11574427654081781760, 11574427654092226560, 11574427654092267680, 11574427655692353535, 11574532515718823935, 11601168184907899135, 12105860519143974912, 12152963597288865792, 12153149033967255552, 12153149036796881064, 12249790986447749120, 12249790989299875840, 12249940522881288192, 12249966911160360960, 12249977903424471040, 12249977905706207232, 12249977906108866560, 12249977906276597760, 12249977906276641280, 12249977907719438335, 12250072459981684735, 12288071586141437952, 12288259084372672512, 12288259087233755784, 12294826985584066560, 12295014586892943360, 12295014589755599520, 12297641732488560640, 12297641734779174912, 12297641735183400960, 12297641735340687360, 12297641735351828480, 12297641736783527935, 12297791850185490432, 12297791853048793224, 12297818341543772160, 12297818344407081120, 12297828649465282560, 12297828652328593920, 12297829379609722880, 12297829381900372104, 12297829382304604320, 12297829382461893120, 12297829382472990720, 12297829382473034410, 12297829383904690175, 12297923203170369535, 12297923206033637375, 12321568203594465535, 12321755117719060735, 12321755120571230975, 12614493563184459535, 12659353637608165135, 12659530243968536335, 12659530246663417775, 12948890938015724467, 13489331139763223347, 13527462203023373107, 13527612318429688627, 13527612320720337851, 13835058058503389184, 13835269161514696704, 13835269164735971328, 13871298511519137920, 13889101250810609664, 13889101254044418048, 13889242541288620160, 13889312360277000192, 13889313181676863488, 13889313183832768640, 13889313184898138112, 13889313184910671872, 13889313184910721216, 13889313185971830783, 13889382724726226943, 13907046379030561023, 14411738713266636800, 14467813806296268800, 14468034564246732800, 14468034567615334600, 14699749183737298944, 14699749187159851008, 14699898720741263360, 14699960293392433152, 14699973484109365248, 14699973486391101440, 14699973487330639872, 14699973487531917312, 14699973487531969536, 14699973488404332543, 14700030657841659903, 14738029784001413120, 14738254665057566720, 14738254668489084040, 14753792382700879872, 14754017504271532032, 14754017507706719424, 14757170078986272768, 14757170081276887040, 14757170082220081152, 14757170082408824832, 14757170082422194176, 14757170083281240063, 14757320196683202560, 14757320200119158920, 14757382009852526592, 14757382013288497344, 14757394379358339072, 14757394382794312704, 14757395255531667456, 14757395257822316680, 14757395258765525184, 14757395258954271744, 14757395258967588864, 14757395258967641292, 14757395259826634751, 14757451549668081663, 14757451553104003071, 14771526401454440703, 14771750698403954943, 14771750701826559231, 14920371757307121423, 14974203846615568143, 14974415774248013583, 14974415777481871311, 15408456814510331349, 15948897016257830229, 15987028079517979989, 15987178194924295509, 15987178197214944733, 16141147358858633216, 16203951463051821056, 16204198711956340736, 16204198715729174752, 16915778314696714944, 16927554084232937664, 16927600443402535104, 16927600444109941482, 17050888365133589664, 17072196900484849824, 17072280788506026144, 17072280789786094828, 17149707385019826176, 17149969064794259456, 17149969068787297792, 17197782431443897344, 17197820544402115584, 17197820544983690922, 17207315197258934784, 17207390839068731904, 17207390840222969548, 17213020425657839328, 17216698425483984896, 17216698429492559872, 17216886076041068544, 17216886076613765802, 17216923604892647424, 17216923606038006988, 17216945682169913568, 17216960113260031488, 17216961131453612032, 17216961134316923562, 17216961134889585868, 17216961135226446048, 17216961135446650368, 17216961135462187008, 17216961135462248174, 17216961135748579327, 17216979900174368767, 17221746283081887487, 17289301308300324847, 17293822569102704640, 17293822573129236480, 17293998494989721600, 17294033679361818624, 17294086451893370880, 17294086454577766400, 17294086455114645504, 17294086455919902720, 17294086455919964160, 17294086456188338175, 17294104043811045375, 17338858569413427200, 17339123135361843200, 17339123139398922400, 17347865768670265344, 17348130472055537664, 17348130476094714048, 17361376563513262080, 17361376566208102400, 17361376566747070464, 17361376567539793920, 17361376567555522560, 17361376567808229375, 17361553172568473600, 17361553176610775200, 17361588494379515904, 17361588498421825728, 17361640446303928320, 17361640450346250240, 17361641477096079360, 17361641479790960800, 17361641480329937088, 17361641481122672640, 17361641481138339840, 17361641481138401520, 17361641481391046655, 17361658034195070975, 17361658038237331455, 17365599787423826175, 17365863666187960575, 17365863670214553855, 17524617979477881651, 17578450068786328371, 17578661996418773811, 17578661999652631539, 17678305661849826645, 17723165736273532245, 17723342342633903445, 17723342345328784885, 17908837185407744136, 17940239237504338056, 17940362861956597896, 17940362863843014904, 18014398513676288000, 18014673387388928000, 18014673391583296000, 18062513142518968320, 18062524867600773120, 18062524867779689130, 18070969245931993800, 18082139425079339520, 18082228415443806720, 18082228416801733360, 18084767253659648000, 18084767257870336000, 18084954904823070720, 18084954904991541930, 18084988019189401800, 18085032170105733120, 18085032171453214960, 18085042135777344000, 18085043205308416000, 18085043208171727530, 18085043208677017800, 18085043209350738160, 18085043209502784000, 18085043209519104000, 18085043209519168250, 18085043209603383295, 18085048728552144895, 18086450605877885695, 18157383382357244923, 18158513701785698304, 18158790774488039424, 18158790778715962368, 18206079296368868520, 18216198479838769152, 18216212549936934912, 18216212550151634124, 18226291996584102912, 18226345803113352192, 18226345803934399728, 18229445391688925184, 18229445395933298688, 18229630835441313960, 18229670572276580352, 18229670572478745804, 18229710308707663872, 18229710309516177648, 18229722472863562752, 18229723550950883328, 18229723553780508840, 18229723554386857164, 18229723554993205488, 18229723555178806272, 18229723555195256832, 18229723555195321596, 18229723555245850623, 18229726866615107583, 18230567993010552063, 18302063728033398269, 18369900232523579118, 18373277983784500986, 18373840942327987964, 18374386239965949678, 18374399485645093626, 18374401693258284284, 18374403900601986798, 18374403900804102906, 18374403900837788924, 18374403900871474942, 18374686479671623680, 18374686482523750400, 18374686483094175744, 18374686483698155520, 18374686483949813760, 18374686483966590975, 18374873396648345600, 18374873400926579200, 18374910780043689984, 18374910784321932288, 18374950362462289920, 18374950366740541440, 18374966855136706560, 18374966857988876800, 18374966858559310848, 18374966859163299840, 18374966859414896640, 18374966859414961920, 18374966859431673855, 18374967950353432575, 18374967954631622655, 18378925165700386575, 18379189044464520975, 18379189048491114255, 18389098001901761331, 18389322298851275571, 18389322302273879859, 18398705680536393045, 18398892594660988245, 18398892597513158485, 18413117198488340616, 18413248038375557256, 18413248040372076424, 18419899089289257120, 18420003541300060320, 18420003542893920160, 18422537225712435200, 18422537230001766400, 18422724877111787520, 18422724877122972330, 18422762114489437320, 18422801799987261600, 18422817604040785920, 18422817605466914560, 18422818331321958400, 18422818334185269930, 18422818334753475720, 18422818335359037600, 18422818335600213760, 18422818335611289600, 18422818335611355050, 18422818335616925695, 18422818700683575295, 18424225731970072495, 18427603483230994363, 18428941610357145792, 18429010878532731072, 18429010879589711808, 18432107374920597504, 18432107379212156928, 18432294880304474760, 18432332555744182272, 18432332555757604044, 18432372086636605632, 18432387753821601792, 18432387754677305088, 18432388626559008768, 18432388629420092040, 18432388629994982604, 18432388630598185152, 18432388630837264128, 18432388630850568192, 18432388630850633676, 18432388630853976063, 18432388849893965823, 18433233068665864143, 18437173778470272989, 18440833009002938346, 18441395967546425324, 18441940234392235758, 18441958634032136106, 18441958780061024204, 18441958925804695278, 18441958926085455786, 18441958926087684044, 18441958926089912302, 18442240474082181120, 18442240478376099840, 18442428082547632800, 18442465603381939392, 18442505391943188480, 18442505391958978800, 18442520853589524480, 18442520853841248000, 18442521880339415040, 18442521883202071200, 18442521883774602432, 18442521884381737200, 18442521884617670400, 18442521884633333760, 18442521884633399280, 18442521884634382335, 18442521949057908735, 18443366322448629747, 18443929280992116725, 18444773718807347192, 18445331179792694010, 18445336333753450410, 18445336634401161200, 18445336677266946810, 18445336677345591210, 18445336677350178800, 18445336677350834170, 18445896337359437052, 18445899429735890892, 18445899584354713584, 18445899635843988732, 18445899635891175372, 18445899635893534704, 18445899635894321148, 18446462594437808126, 18446462598732840960, 18446462601596108800, 18446462602168762368, 18446462602775101440, 18446462603011031040, 18446462603027742720, 18446462603027808255, 18446463693966213375, 18446463698244403455, 18446479156084412175, 18446479160126672655, 18446518893728183091, 18446518897164104499, 18446556423725077845, 18446556426588345685, 18446612718720419976, 18446612720724707464, 18446639210482933920, 18446639212082995360, 18446649518561733120, 18446649520004508160, 18446650245854003200, 18446650248717314730, 18446650249289959560, 18446650249896304800, 18446650250132236800, 18446650250148904960, 18446650250148948650, 18446650250148970495, 18446650615221168895, 18446655769181925295, 18446669014861069243, 18446674532832952512, 18446674533894045888, 18446686902527511552, 18446686903399861248, 18446687775278235648, 18446687778141538440, 18446687778714209484, 18446687779320545472, 18446687779556477952, 18446687779573137408, 18446687779573189836, 18446687779573202943, 18446687998616521983, 18446691090992975823, 18446706544285310429, 18446720893771049706, 18446723101384240364, 18446725016939654826, 18446725162968542924, 18446725308711104238, 18446725308997413546, 18446725308997422284, 18446725308997431022, 18446726485550100480, 18446726485818470400, 18446727512315658240, 18446727515178967200, 18446727515751628992, 18446727516357980400, 18446727516593909760, 18446727516610560000, 18446727516610621680, 18446727516610625535, 18446727581035131135, 18446730828030407667, 18446733035643598325, 18446736347063384312, 18446738211079191210, 18446738511726902000, 18446738554592361210, 18446738554676554410, 18446738554676572400, 18446738554676574970, 18446740556131335372, 18446740710750158064, 18446740762239237372, 18446740762289753292, 18446740762289762544, 18446740762289765628, 18446742969902956286, 18446742974197923840, 18446742977061235200, 18446742977633897472, 18446742978240245760, 18446742978476179200, 18446742978492825600, 18446742978492890880, 18446742978492891135, 18446743042917400335, 18446743197536223027, 18446743343565111125, 18446743562608443272, 18446743665687658400, 18446743708631760810, 18446743708637309610, 18446743708637331200, 18446743708637331370, 18446743803126611904, 18446743854662877132, 18446743854666206412, 18446743854666219264, 18446743854666219468, 18446744000695107566, 18446744009284059120, 18446744009285038320, 18446744009285041920, 18446744009285042160, 18446744052234715130, 18446744060824649724, 18446744069414584320, 18446744069414649855, 18446744069431296255, 18446744069667229455, 18446744070273577779, 18446744070846240085, 18446744071705233544, 18446744072109465760, 18446744072266754560, 18446744072277852160, 18446744072277895850, 18446744072277917695, 18446744072283466495, 18446744072362110895, 18446744072564227003, 18446744072648442048, 18446744072837188608, 18446744072850505728, 18446744072850558156, 18446744072850571263, 18446744072853900543, 18446744072901087183, 18446744073136889309, 18446744073355848426, 18446744073389534444, 18446744073418763946, 18446744073420992204, 18446744073423202986, 18446744073423211724, 18446744073423220462, 18446744073441177600, 18446744073456844800, 18446744073456906480, 18446744073456910335, 18446744073457889535, 18446744073507435507, 18446744073541121525, 18446744073591650552, 18446744073620093610, 18446744073624681200, 18446744073625316010, 18446744073625334000, 18446744073625336570, 18446744073655876812, 18446744073658236144, 18446744073659010252, 18446744073659019504, 18446744073659022588, 18446744073692708606, 18446744073692774400, 18446744073692839680, 18446744073692839935, 18446744073693822735, 18446744073696182067, 18446744073698410325, 18446744073701752712, 18446744073703325600, 18446744073703959210, 18446744073703980800, 18446744073703980970, 18446744073705422784, 18446744073706196172, 18446744073706209024, 18446744073706209228, 18446744073708437486, 18446744073708564720, 18446744073708568320, 18446744073708568560, 18446744073709223930, 18446744073709355004, 18446744073709486080, 18446744073709486335, 18446744073709489935, 18446744073709499187, 18446744073709507925, 18446744073709521032, 18446744073709527200, 18446744073709529600, 18446744073709529770, 18446744073709535424, 18446744073709538304, 18446744073709538508, 18446744073709547246, 18446744073709547520, 18446744073709547760, 18446744073709550330, 18446744073709550844, 18446744073709551360, 18446744073709551530, 18446744073709551564, 18446744073709551600, 18446744073709551615]

def lmin : List ℕ := [281474117717196, 281109045510058, 18422818334757932168, 281401675935470, 281401958924236, 14757451553104002952, 14757451480089558988, 14757451553103998634, 281268815134671, 14757451480089554670, 18432951588538338508, 17216979826587258060, 18432388776023870668, 14757451346945572815, 18432388642879885263, 17294103013287264255, 18379189047698378703, 18432951297336344458, 14974468554040004559, 16127354874274762703, 18413810998920085455, 18377781652148453375, 16131858542857412061, 18446743591864749967, 6849798080577929215, 6148925732165779455, 14974433438387396575, 1085190901141078015, 16131858199293714319, 6872316421773189087, 15987180404828135391, 1085366479404138495, 18446743571198377864, 18379189048506843055, 18446743042917400463]

def lmax : List ℕ := [3435973768, 16535624092680, 13194139585536, 74766790740992, 83562883730432, 8830452795528, 104453604638720, 8830587504648, 13194340862976, 93458488378368, 74767931556864]

theorem c1 : allLvlR L0 (memB L1) = true := by decide +kernel

theorem c2 : allLvlR L1 (memB L2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem c3 : chk3 L2 lmin lmax 104499990285448 = true := by decide +kernel

theorem cs : side 104499990285448 lmin lmax = true := by decide +kernel

end PEqualNP.Outside.L_meta_135932

theorem PEqualNP.Outside.L_meta_135932 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ C.depth 6 ≤ 4 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (104499990285448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) :=
  PEqualNP.Outside.L_meta_135932.main 104499990285448 9 PEqualNP.Outside.L_meta_135932.L1 PEqualNP.Outside.L_meta_135932.L2 PEqualNP.Outside.L_meta_135932.lmin PEqualNP.Outside.L_meta_135932.lmax (by decide +kernel) PEqualNP.Outside.L_meta_135932.c1 PEqualNP.Outside.L_meta_135932.c2 PEqualNP.Outside.L_meta_135932.c3 PEqualNP.Outside.L_meta_135932.cs
