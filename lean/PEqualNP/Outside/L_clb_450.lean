import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_450_aux

/-
Idea: take a step t whose new positions D = E(t+1) minus E(t) number at most n / L (the L steps share at most n positions), and a
base h inside E(t), with P h false, that cannot be enlarged inside E(t) without making P true. The circuit is
  OR of the inputs outside h and D   (1 constant gate and at most n OR gates)
  OR  the monotone function y -> P(h with y), y inside D, by the expansion on one variable at a time (3 * 2^|D| - 2 gates).
The wire-list model W of Circuit.wires and its append lemmas follow the pattern of koolkao's merged L-meta-427 / L-meta-425
files (Apache-2.0); the builder (Avail, Built) is the one of our L-meta-25456 file.
-/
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

section shannon

variable {n : ℕ} (P : (Fin n → Bool) → Prop)

/-- The function x -> P (b with the true positions of x inside l). -/
noncomputable def phi (b : Fin n → Bool) (l : List (Fin n)) : (Fin n → Bool) → Bool :=
  fun x => @decide (P (fun j => b j || (x j && decide (j ∈ l)))) (Classical.propDecidable _)

theorem phi_true (b : Fin n → Bool) (l : List (Fin n)) (x : Fin n → Bool) :
    phi P b l x = true ↔ P (fun j => b j || (x j && decide (j ∈ l))) := by
  unfold phi
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

variable (up : ∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → P x → P y)
include up

theorem phi_cons (b : Fin n → Bool) (i : Fin n) (l : List (Fin n)) (x : Fin n → Bool) :
    phi P b (i :: l) x = (phi P b l x || (x i && phi P (Function.update b i true) l x)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, phi_true, phi_true, phi_true]
  have mono01 : P (fun j => b j || (x j && decide (j ∈ l))) →
      P (fun j => Function.update b i true j || (x j && decide (j ∈ l))) := by
    apply up
    intro j hj
    by_cases e : j = i
    · subst e; simp
    · simpa [Function.update_of_ne e] using hj
  by_cases hx : x i = true
  · have e1 : (fun j => b j || (x j && decide (j ∈ i :: l))) =
        (fun j => Function.update b i true j || (x j && decide (j ∈ l))) := by
      funext j
      by_cases e : j = i
      · subst e; simp [hx]
      · simp [e]
    rw [e1]
    constructor
    · intro h; exact Or.inr ⟨hx, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact mono01 h
      · exact h
  · have e0 : (fun j => b j || (x j && decide (j ∈ i :: l))) =
        (fun j => b j || (x j && decide (j ∈ l))) := by
      funext j
      by_cases e : j = i
      · subst e; simp [hx]
      · simp [e]
    rw [e0]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h hx

theorem shannon (inp : (Fin n → Bool) → List Bool) (hN : ∀ t, (inp t).length = n) :
    ∀ (l : List (Fin n)) (b : Fin n → Bool) (K : ℕ) (Q : ((Fin n → Bool) → Bool) → Prop),
      Built n inp K Q → (∀ i : Fin n, Q (fun x => x i)) →
      Built n inp (K + (3 * 2 ^ l.length - 2)) (fun φ => Q φ ∨ φ = phi P b l) := by
  intro l
  induction l with
  | nil =>
    intro b K Q h _
    refine built_weaken n inp (built_const n inp hN (@decide (P b) (Classical.propDecidable _)) h) ?_
      (by simp)
    rintro φ (h | rfl)
    · exact Or.inl h
    · refine Or.inr (funext fun x => ?_)
      have e : (fun j => b j || (x j && decide (j ∈ ([] : List (Fin n))))) = b := by
        funext j; simp
      show phi P b [] x = @decide (P b) (Classical.propDecidable _)
      rw [Bool.eq_iff_iff, phi_true, e]
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
  | cons i l ih =>
    intro b K Q h hX
    have s1 := ih b K Q h hX
    have s2 := ih (Function.update b i true) _ _ s1 (fun j => Or.inl (hX j))
    have s3 := built_and n inp hN s2 (a := fun x => x i) (b := phi P (Function.update b i true) l)
      (Or.inl (Or.inl (hX i))) (Or.inr rfl)
    have s4 := built_or n inp hN s3 (a := phi P b l)
      (b := fun x => x i && phi P (Function.update b i true) l x)
      (Or.inl (Or.inl (Or.inr rfl))) (Or.inr rfl)
    have p1 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    have p2 : 2 ^ (i :: l).length = 2 * 2 ^ l.length := by
      rw [List.length_cons, pow_succ]; ring
    refine built_weaken n inp s4 ?_ (by rw [p2]; omega)
    rintro φ (h | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inr (funext fun x => phi_cons P up b i l x)

end shannon

def cnt {n : ℕ} (h : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => h i = true)).card

theorem cnt_le {n : ℕ} (h : Fin n → Bool) : cnt h ≤ n := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => h i = true)
  simpa [cnt] using this

theorem cnt_update {n : ℕ} (h : Fin n → Bool) (i : Fin n) (hi : ¬ h i = true) :
    cnt (Function.update h i true) = cnt h + 1 := by
  unfold cnt
  have e : Finset.univ.filter (fun j => Function.update h i true j = true) =
      insert i (Finset.univ.filter (fun j => h j = true)) := by
    ext j
    by_cases e : j = i
    · subst e; simp
    · simp [e]
  rw [e, Finset.card_insert_of_notMem (by simp [hi])]

/-- A base inside `e`, with `P` false, that no further position of `e` can join. -/
theorem maximal {n : ℕ} (P : (Fin n → Bool) → Prop) (e : Fin n → Bool) :
    ∀ (m : ℕ) (h : Fin n → Bool), n - cnt h ≤ m → (∀ i, h i = true → e i = true) → ¬ P h →
      ∃ h' : Fin n → Bool, (∀ i, h' i = true → e i = true) ∧ ¬ P h' ∧
        ∀ i, ¬ h' i = true → e i = true → P (Function.update h' i true) := by
  intro m
  induction m with
  | zero =>
    intro h hm he hP
    refine ⟨h, he, hP, ?_⟩
    intro i hi _
    exfalso
    have h1 := cnt_update h i hi
    have h2 := cnt_le (Function.update h i true)
    omega
  | succ m ih =>
    intro h hm he hP
    by_cases hall : ∀ i, ¬ h i = true → e i = true → P (Function.update h i true)
    · exact ⟨h, he, hP, hall⟩
    · obtain ⟨i, hi'⟩ := not_forall.mp hall
      obtain ⟨hi, hrest⟩ := Classical.not_imp.mp hi'
      obtain ⟨hei, hPi⟩ := Classical.not_imp.mp hrest
      have h1 := cnt_update h i hi
      have h2 := cnt_le (Function.update h i true)
      refine ih (Function.update h i true) (by omega) ?_ hPi
      intro j hj
      by_cases ej : j = i
      · subst ej; exact hei
      · rw [Function.update_of_ne ej] at hj; exact he j hj

/-- Some step adds at most n / L positions. -/
theorem pigeon (n L : ℕ) (e : ℕ → Fin n → Bool) (hL : 1 ≤ L)
    (chain : ∀ k, k < L → ∀ i, e k i = true → e (k + 1) i = true) :
    ∃ k, k < L ∧
      (Finset.univ.filter (fun i => e (k + 1) i = true ∧ ¬ e k i = true)).card ≤ n / L := by
  by_contra hcon0
  have hcon : ∀ k, k < L →
      n / L < (Finset.univ.filter (fun i => e (k + 1) i = true ∧ ¬ e k i = true)).card := by
    intro k hk
    by_contra hle
    exact hcon0 ⟨k, hk, by omega⟩
  have step : ∀ k, k < L → cnt (e (k + 1)) =
      cnt (e k) + (Finset.univ.filter (fun i => e (k + 1) i = true ∧ ¬ e k i = true)).card := by
    intro k hk
    unfold cnt
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun i => e (k + 1) i = true)) (p := fun i => e k i = true)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have e1 : Finset.univ.filter (fun i => e (k + 1) i = true ∧ e k i = true) =
        Finset.univ.filter (fun i => e k i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨chain k hk i h, h⟩⟩
    rw [e1] at h
    omega
  have grow : ∀ k, k ≤ L → k * (n / L + 1) ≤ cnt (e k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := step k (by omega)
      have h3 := hcon k (by omega)
      have h4 : (k + 1) * (n / L + 1) = k * (n / L + 1) + (n / L + 1) := by ring
      omega
  have h1 := grow L le_rfl
  have h2 := cnt_le (e L)
  have h3 := Nat.lt_mul_div_succ n (by omega : 0 < L)
  omega

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : Fin n) : (List.ofFn x).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD]

theorem main (n L : ℕ) (e : ℕ → Fin n → Bool) (P : (Fin n → Bool) → Prop) (hL : 1 ≤ L)
    (chain : ∀ k, k < L → ∀ i, e k i = true → e (k + 1) i = true)
    (up : ∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → P x → P y)
    (h0 : ¬ P (fun _ => false)) :
    ∃ k, k < L ∧ ∃ (h : Fin n → Bool) (M : Circuit),
      (∀ i : Fin n, h i = true → e k i = true) ∧ ¬ P h ∧ Monotone2 M ∧
      M.size ≤ n + 3 * 2 ^ (n / L) ∧
      (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → P x →
        M.eval (List.ofFn x) = true) ∧
      (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) →
        (∀ i : Fin n, x i = true → e (k + 1) i = true) → ¬ P x → M.eval (List.ofFn x) = false) := by
  obtain ⟨k, hk, hD⟩ := pigeon n L e hL chain
  obtain ⟨h, he, hP, hmax⟩ := maximal P (e k) (n - cnt (fun _ : Fin n => false)) (fun _ => false) le_rfl
    (by intro i hi; simp at hi) h0
  refine ⟨k, hk, h, ?_⟩
  let D : Finset (Fin n) := Finset.univ.filter (fun i => e (k + 1) i = true ∧ ¬ e k i = true)
  let O : Finset (Fin n) := Finset.univ.filter (fun i => ¬ h i = true ∧ i ∉ D)
  let inp : (Fin n → Bool) → List Bool := fun x => List.ofFn x
  have hN : ∀ t, (inp t).length = n := by intro t; simp [inp]
  let Q0 : ((Fin n → Bool) → Bool) → Prop := fun φ => ∃ i : Fin n, φ = fun x => x i
  have B0 : Built n inp 0 Q0 := by
    refine ⟨[], by intro g hg; simp at hg, le_rfl, ?_⟩
    rintro φ ⟨i, rfl⟩
    exact ⟨i.val, by simp only [List.length_nil]; omega, fun t => ofFn_getD t i⟩
  have B1 := built_const n inp hN false B0
  have B2 := orchain n inp hN (O.toList.map (fun i => fun x : Fin n → Bool => x i)) (fun _ => false) 1 Q0 B1
    (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact ⟨i, rfl⟩)
  have B3 := shannon P up inp hN D.toList h _ _ B2 (fun i => Or.inl ⟨i, rfl⟩)
  have B4 := built_or n inp hN B3
    (a := fun t => false || (O.toList.map (fun i => fun x : Fin n → Bool => x i)).any (fun a => a t))
    (b := phi P h D.toList) (Or.inl (Or.inr rfl)) (Or.inr rfl)
  obtain ⟨gs, hmono, hlen, hav⟩ := B4
  obtain ⟨idx, _, hval⟩ := hav _ (Or.inr rfl)
  have hOlen : O.toList.length ≤ n := by
    rw [Finset.length_toList]
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ¬ h i = true ∧ i ∉ D)
    simpa [O] using this
  have hDlen : 2 ^ D.toList.length ≤ 2 ^ (n / L) := by
    rw [Finset.length_toList]
    exact Nat.pow_le_pow_right (by norm_num) hD
  have hpos : 1 ≤ 2 ^ D.toList.length := Nat.one_le_two_pow
  have hA : ∀ x : Fin n → Bool,
      ((O.toList.map (fun i => fun x : Fin n → Bool => x i)).any (fun a => a x)) = true ↔
        ∃ i, (¬ h i = true ∧ i ∉ D) ∧ x i = true := by
    intro x
    simp [List.any_map, List.any_eq_true, O]
  refine ⟨⟨gs, idx⟩, he, hP, hmono, ?_, ?_, ?_⟩
  · show gs.length ≤ n + 3 * 2 ^ (n / L)
    simp only [List.length_map] at hlen
    omega
  · intro x hx hPx
    show (W gs (List.ofFn x)).getD idx false = true
    rw [hval x]
    simp only [Bool.false_or, Bool.or_eq_true]
    by_cases hO : ∃ i, (¬ h i = true ∧ i ∉ D) ∧ x i = true
    · exact Or.inl ((hA x).mpr hO)
    · right
      rw [phi_true]
      refine up x _ ?_ hPx
      intro j hj
      by_cases hh : h j = true
      · simp [hh]
      · have : j ∈ D := by
          by_contra hjD
          exact hO ⟨j, ⟨hh, hjD⟩, hj⟩
        simp [hj, this]
  · intro x hx hxe hPx
    show (W gs (List.ofFn x)).getD idx false = false
    rw [hval x]
    simp only [Bool.false_or]
    rw [Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨i, ⟨hh, hiD⟩, hxi⟩ := (hA x).mp hc
      have hek : e k i = true := by
        by_contra hne
        exact hiD (by simp [D, hxe i hxi, hne])
      have hPu := hmax i hh hek
      apply hPx
      refine up _ x ?_ hPu
      intro j hj
      by_cases ej : j = i
      · subst ej; exact hxi
      · rw [Function.update_of_ne ej] at hj; exact hx j hj
    · rw [Bool.eq_false_iff]
      intro hc
      rw [phi_true] at hc
      apply hPx
      refine up _ x ?_ hc
      intro j hj
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hj
      rcases hj with hj | ⟨hj, _⟩
      · exact hx j hj
      · exact hj

end PEqualNP.Outside.L_clb_450_aux

theorem PEqualNP.Outside.L_clb_450 : ∀ (n L : ℕ) (E : Fin (L + 1) → Fin n → Bool) (P : (Fin n → Bool) → Prop), 1 ≤ L → (∀ (t : Fin L) (i : Fin n), E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) → (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → P x → P y) → ¬ P (fun _ => false) → ∃ (t : Fin L) (h : Fin n → Bool) (M : PEqualNP.CircuitLowerBounds.Circuit), (∀ i : Fin n, h i = true → E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true) ∧ ¬ P h ∧ PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ n + 3 * 2 ^ (n / L) ∧ (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → P x → M.eval (List.ofFn x) = true) ∧ (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → (∀ i : Fin n, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) → ¬ P x → M.eval (List.ofFn x) = false) := by
  intro n L E P hL chain up h0
  let e : ℕ → Fin n → Bool := fun k => if hk : k < L + 1 then E ⟨k, hk⟩ else fun _ => false
  have eE : ∀ (k : ℕ) (hk : k < L + 1), e k = E ⟨k, hk⟩ := by
    intro k hk
    show (if hk' : k < L + 1 then E ⟨k, hk'⟩ else fun _ => false) = E ⟨k, hk⟩
    split
    · rfl
    · contradiction
  obtain ⟨k, hk, h, M, h1, h2, h3, h4, h5, h6⟩ := PEqualNP.Outside.L_clb_450_aux.main n L e P hL
    (by
      intro k hk i hi
      rw [eE k (by omega)] at hi
      rw [eE (k + 1) (by omega)]
      exact chain ⟨k, hk⟩ i hi)
    up h0
  refine ⟨⟨k, hk⟩, h, M, ?_, h2, h3, h4, h5, ?_⟩
  · intro i hi
    have := h1 i hi
    rwa [eE k (by omega)] at this
  · intro x hx hxe hPx
    refine h6 x hx ?_ hPx
    intro i hi
    rw [eE (k + 1) (by omega)]
    exact hxe i hi
