import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25496_aux

/- Row L-lib-25496: for every width r >= 1, from N0 = 12 (r+1)^2 on, no well-formed unordered width-r rule list is right to N.
   The every-width form of the root L-lib-25398 (which is width four, N >= 60).
   The graphs are the parity gadget graphs of the checked row L-lib-25394 (public file by hbdaniels, PR 214556) over the torus on
   (r+1) x (r+1) base vertices, with zero charge and with one odd charge: 12 (r+1)^2 vertices. Reused from that file (credit
   hbdaniels): maskOf_testBit, T, T_succ, T_mono, T_inj, exists_mask, threeCol_iff, tup, dig_tup, setDig_tup, the simulation lemmas
   Sim .. answer_eq, and (with Fin ne, Fin nb replaced by types) the gadget graph A, the flip map, A_phi, A_charge, col0, side0,
   side1, four3, gadget. The torus base, the double count and the relation (the odd charge slides along a row or column without
   pebbles) are ours, the same as in our file for row L-lib-25476 (Discussion 214750). -/
open PEqualNP.UniformTemplate

lemma maskOf_testBit (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [h, this]
    · rw [if_neg hp, ih]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [this]

def T (h : ℕ) : ℕ := h * (h - 1) / 2

lemma T_succ (h : ℕ) : T (h + 1) = T h + h := by
  unfold T
  have : (h + 1) * (h + 1 - 1) = h * (h - 1) + h * 2 := by
    cases h with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma T_mono : Monotone T :=
  monotone_nat_of_le_succ (fun n => by rw [T_succ]; omega)

lemma T_inj (h l h' l' : ℕ) (a : l < h) (b : l' < h') (e : T h + l = T h' + l') :
    h = h' ∧ l = l' := by
  rcases lt_trichotomy h h' with c | c | c
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega
  · subst c; omega
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega

lemma exists_mask (n : ℕ) (A : ℕ → ℕ → Bool) (hs : ∀ u v, A u v = A v u)
    (hl : ∀ u, A u u = false) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧ ∀ u v, u < n → v < n → adj m u v = A u v := by
  classical
  let p : ℕ → Bool := fun i => decide (∃ lo hi, lo < hi ∧ hi < n ∧ T hi + lo = i ∧ A lo hi = true)
  refine ⟨maskOf (T n) p, ?_, ?_⟩
  · change _ < 2 ^ (T n)
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [maskOf_testBit]
    have : ¬ i < T n := by omega
    simp [this]
  · intro u v hu hv
    unfold adj
    by_cases huv : u = v
    · subst huv; simp [hl]
    have key : ∀ lo hi, lo < hi → hi < n → (maskOf (T n) p).testBit (T hi + lo) = A lo hi := by
      intro lo hi h1 h2
      rw [maskOf_testBit]
      have h3 : T hi + lo < T n := by
        have := T_mono (Nat.succ_le_of_lt h2)
        rw [Nat.succ_eq_add_one, T_succ] at this
        omega
      rw [decide_eq_true h3, Bool.true_and, Bool.eq_iff_iff]
      simp only [p, decide_eq_true_eq]
      constructor
      · rintro ⟨lo', hi', a, _, e, hA⟩
        obtain ⟨rfl, rfl⟩ := T_inj _ _ _ _ a h1 e
        exact hA
      · intro hA
        exact ⟨lo, hi, h1, h2, rfl, hA⟩
    have hne : (u != v) = true := by simpa using huv
    rw [hne, Bool.true_and]
    change (maskOf (T n) p).testBit (T (max u v) + min u v) = A u v
    rcases Nat.lt_or_ge u v with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact key u v h hv
    · have h' : v < u := by omega
      rw [max_eq_left h'.le, min_eq_right h'.le, hs]
      exact key v u h' hu

lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔ ∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v := by
  unfold threeCol
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [List.mem_range] at hc
    refine ⟨finFunctionFinEquiv.symm ⟨c, hc⟩, ?_⟩
    intro u v huv e
    rw [List.all_eq_true] at h
    have h1 := h u.val (List.mem_range.2 u.isLt)
    rw [List.all_eq_true] at h1
    have h2 := h1 v.val (List.mem_range.2 v.isLt)
    have e' : dig 3 c (u.val + 1) = dig 3 c (v.val + 1) := congrArg Fin.val e
    simp [huv, e'] at h2
  · rintro ⟨χ, h⟩
    refine ⟨(finFunctionFinEquiv χ).val, List.mem_range.2 (finFunctionFinEquiv χ).isLt, ?_⟩
    have hd : ∀ u : Fin n, dig 3 (finFunctionFinEquiv χ).val (u.val + 1) = (χ u).val := by
      intro u
      have := congrFun (finFunctionFinEquiv.symm_apply_apply χ) u
      exact congrArg Fin.val this
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have h1 := hd ⟨u, hu⟩
    have h2 := hd ⟨v, hv⟩
    simp only at h1 h2
    rw [h1, h2]
    cases ha : adj m u v with
    | false => simp
    | true =>
      have := h ⟨u, hu⟩ ⟨v, hv⟩ ha
      have hv' : (χ ⟨u, hu⟩).val ≠ (χ ⟨v, hv⟩).val := fun e => this (Fin.ext e)
      simp [hv']

def tup (n r t : ℕ) (h : t < n ^ r) : Fin r → Fin n := finFunctionFinEquiv.symm ⟨t, h⟩

lemma dig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) :
    dig n t a = (tup n r t h ⟨a - 1, ha⟩).val := rfl

lemma setDig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) (v : Fin n) :
    setDig n t a v.val =
      (finFunctionFinEquiv (Function.update (tup n r t h) ⟨a - 1, ha⟩ v)).val := by
  have ht : (finFunctionFinEquiv (tup n r t h)).val = t := by
    unfold tup; rw [Equiv.apply_symm_apply]
  have key : ∀ f : Fin r → Fin n, (finFunctionFinEquiv f).val =
      (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (f i).val * n ^ i.val)
        + (f ⟨a - 1, ha⟩).val * n ^ (a - 1) := by
    intro f
    rw [finFunctionFinEquiv_apply]
    exact (Finset.sum_erase_add Finset.univ (fun i : Fin r => (f i).val * n ^ i.val)
      (Finset.mem_univ (⟨a - 1, ha⟩ : Fin r))).symm
  have hrest : (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r),
        (Function.update (tup n r t h) ⟨a - 1, ha⟩ v i).val * n ^ i.val)
      = ∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (tup n r t h i).val * n ^ i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [key, hrest, Function.update_self]
  unfold setDig
  rw [dig_tup n r t h a ha]
  have := key (tup n r t h)
  rw [ht] at this
  omega

section
variable (n r m m' : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)

def Sim (x y : ℕ) : Prop :=
  (∀ t, n ^ r ≤ t → x.testBit t = false) ∧ (∀ t, n ^ r ≤ t → y.testBit t = false) ∧
  ∀ (t t' : ℕ) (h : t < n ^ r) (h' : t' < n ^ r), R (tup n r t h) (tup n r t' h') →
    x.testBit t = y.testBit t'

lemma Sim_zero : Sim n r R 0 0 :=
  ⟨fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _, fun _ _ _ _ _ => by simp⟩

lemma Sim_mask (p q : ℕ → Bool)
    (h : ∀ (t t' : ℕ) (h : t < n ^ r) (h' : t' < n ^ r), R (tup n r t h) (tup n r t' h') → p t = q t') :
    Sim n r R (maskOf (n ^ r) p) (maskOf (n ^ r) q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have : ¬ t < n ^ r := by omega
    rw [maskOf_testBit]; simp [this]
  · intro t ht
    have : ¬ t < n ^ r := by omega
    rw [maskOf_testBit]; simp [this]
  · intro t t' h1 h2 hR
    rw [maskOf_testBit, maskOf_testBit, h t t' h1 h2 hR]
    simp [h1, h2]

lemma Sim_getRel (s s' : List ℕ) (h : List.Forall₂ (Sim n r R) s s') (i : ℕ) :
    Sim n r R (getRel s i) (getRel s' i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => simpa using Sim_zero n r R
  | cons hx _ ih =>
    cases j with
    | zero => simpa using hx
    | succ j => simpa using ih j

def good : Rule → Prop
  | .E a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .eq a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

lemma wf_good (d : ℕ) (j : ℕ) (rules : List Rule) (h : wfAux r d false j rules = true) :
    ∀ rl ∈ rules, good r rl := by
  induction rules generalizing j with
  | nil => simp
  | cons a l ih =>
    unfold wfAux at h
    simp only [Bool.and_eq_true] at h
    intro rl hrl
    rcases List.mem_cons.1 hrl with rfl | hrl
    · have h1 := h.1
      cases rl <;> simp [good] at h1 ⊢ <;> omega
    · exact ih _ h.2 rl hrl

variable (hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j))
variable (hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j))
variable (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
variable (hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z'))
include hE hQ hforth hback

lemma Sim_eval (prv prv' cur cur' : List ℕ) (hp : List.Forall₂ (Sim n r R) prv prv')
    (hc : List.Forall₂ (Sim n r R) cur cur') (rl : Rule) (hg : good r rl) :
    Sim n r R (evalRule n r m prv cur rl) (evalRule n r m' prv' cur' rl) := by
  cases rl with
  | E a b =>
    obtain ⟨ha, hb⟩ := hg
    apply Sim_mask
    intro t t' h h' hR
    have a1 : a - 1 < r := by omega
    have b1 : b - 1 < r := by omega
    rw [dig_tup n r t h a a1, dig_tup n r t h b b1, dig_tup n r t' h' a a1,
      dig_tup n r t' h' b b1]
    exact hE _ _ hR _ _
  | eq a b =>
    obtain ⟨ha, hb⟩ := hg
    apply Sim_mask
    intro t t' h h' hR
    have a1 : a - 1 < r := by omega
    have b1 : b - 1 < r := by omega
    rw [dig_tup n r t h a a1, dig_tup n r t h b b1, dig_tup n r t' h' a a1,
      dig_tup n r t' h' b b1]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Fin.val_inj]
    exact hQ _ _ hR _ _
  | lt a b => exact absurd hg (by simp [good])
  | and i k =>
    have x := Sim_getRel n r R _ _ hc i
    have y := Sim_getRel n r R _ _ hc k
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp [evalRule, Nat.testBit_and, x.1 t ht]
    · intro t ht
      simp [evalRule, Nat.testBit_and, x.2.1 t ht]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_and, x.2.2 t t' h h' hR, y.2.2 t t' h h' hR]
  | or i k =>
    have x := Sim_getRel n r R _ _ hc i
    have y := Sim_getRel n r R _ _ hc k
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp [evalRule, Nat.testBit_or, x.1 t ht, y.1 t ht]
    · intro t ht
      simp [evalRule, Nat.testBit_or, x.2.1 t ht, y.2.1 t ht]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_or, x.2.2 t t' h h' hR, y.2.2 t t' h h' hR]
  | not i =>
    have x := Sim_getRel n r R _ _ hc i
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have : ¬ t < n ^ r := by omega
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.1 t ht]
      simp [this]
    · intro t ht
      have : ¬ t < n ^ r := by omega
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.2.1 t ht]
      simp [this]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.2.2 t t' h h' hR]
      simp [h, h']
  | ex a i =>
    have ha : 1 ≤ a ∧ a ≤ r := hg
    have a1 : a - 1 < r := by omega
    have x := Sim_getRel n r R _ _ hc i
    apply Sim_mask
    intro t t' h h' hR
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    have tr : ∀ z z' : Fin n,
        R (Function.update (tup n r t h) ⟨a - 1, a1⟩ z)
          (Function.update (tup n r t' h') ⟨a - 1, a1⟩ z') →
        (getRel cur i).testBit (setDig n t a z.val)
          = (getRel cur' i).testBit (setDig n t' a z'.val) := by
      intro z z' hz
      rw [setDig_tup n r t h a a1 z, setDig_tup n r t' h' a a1 z']
      apply x.2.2 _ _ (Fin.isLt _) (Fin.isLt _)
      unfold tup at hz ⊢
      simpa only [Fin.eta, Equiv.symm_apply_apply] using hz
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨z', hz⟩ := hforth _ _ hR ⟨a - 1, a1⟩ ⟨v, hv⟩
      refine ⟨z'.val, z'.isLt, ?_⟩
      rw [← tr ⟨v, hv⟩ z' hz]
      exact hb
    · rintro ⟨v, hv, hb⟩
      obtain ⟨z, hz⟩ := hback _ _ hR ⟨a - 1, a1⟩ ⟨v, hv⟩
      refine ⟨z.val, z.isLt, ?_⟩
      rw [tr z ⟨v, hv⟩ hz]
      exact hb
  | prev i => exact Sim_getRel n r R _ _ hp i

lemma Sim_round (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) (prv prv' : List ℕ)
    (hp : List.Forall₂ (Sim n r R) prv prv') :
    List.Forall₂ (Sim n r R) (PEqualNP.UniformTemplate.round n r m rules prv)
      (PEqualNP.UniformTemplate.round n r m' rules prv') := by
  unfold PEqualNP.UniformTemplate.round
  have main : ∀ (l : List Rule), (∀ rl ∈ l, good r rl) → ∀ cur cur',
      List.Forall₂ (Sim n r R) cur cur' →
      List.Forall₂ (Sim n r R) (l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
        (l.foldl (fun cur rl => cur ++ [evalRule n r m' prv' cur rl]) cur') := by
    intro l
    induction l with
    | nil => intro _ cur cur' h; simpa using h
    | cons a l ih =>
      intro hl cur cur' h
      simp only [List.foldl_cons]
      apply ih (fun rl hrl => hl rl (List.mem_cons_of_mem _ hrl))
      apply List.rel_append h
      exact List.Forall₂.cons
        (Sim_eval n r m m' R hE hQ hforth hback _ _ _ _ hp h a (hl a List.mem_cons_self))
        List.Forall₂.nil
  exact main rules hg [] [] List.Forall₂.nil

lemma Sim_iter (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) (k : ℕ) (s s' : List ℕ)
    (hs : List.Forall₂ (Sim n r R) s s') :
    List.Forall₂ (Sim n r R) (iter n r m rules k s) (iter n r m' rules k s') := by
  induction k generalizing s s' with
  | zero => simpa [iter] using hs
  | succ k ih =>
    simp only [iter]
    exact ih _ _ (Sim_round n r m m' R hE hQ hforth hback rules hg _ _ hs)

lemma answer_eq (htot : ∀ f, ∃ g, R f g) (htot' : ∀ g, ∃ f, R f g)
    (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) :
    answer n r m rules = answer n r m' rules := by
  have h0 : List.Forall₂ (Sim n r R) (rules.map fun _ => 0) (rules.map fun _ => 0) := by
    clear hg
    induction rules with
    | nil => exact List.Forall₂.nil
    | cons a l ih => exact List.Forall₂.cons (Sim_zero n r R) ih
  have h := Sim_getRel n r R _ _
    (Sim_iter n r m m' R hE hQ hforth hback rules hg (rules.length * n ^ r) _ _ h0) rules.length
  unfold answer
  simp only []
  revert h
  generalize getRel (iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0))
    rules.length = x
  generalize getRel (iter n r m' rules (rules.length * n ^ r) (rules.map fun _ => 0))
    rules.length = y
  intro h
  have full : ∀ z : ℕ, (∀ t, n ^ r ≤ t → z.testBit t = false) →
      (z = 2 ^ (n ^ r) - 1 ↔ ∀ t, t < n ^ r → z.testBit t = true) := by
    intro z hz
    constructor
    · intro e t ht
      rw [e, Nat.testBit_two_pow_sub_one]
      simpa using ht
    · intro hh
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n ^ r
      · rw [hh t ht]; simp [ht]
      · rw [hz t (by omega)]; simp [ht]
  have hxy : x = 2 ^ (n ^ r) - 1 ↔ y = 2 ^ (n ^ r) - 1 := by
    rw [full x h.1, full y h.2.1]
    have back : ∀ f : Fin r → Fin n, ∃ (t : ℕ) (ht : t < n ^ r), tup n r t ht = f := by
      intro f
      refine ⟨(finFunctionFinEquiv f).val, Fin.isLt _, ?_⟩
      unfold tup
      simp only [Fin.eta, Equiv.symm_apply_apply]
    constructor
    · intro hh t' ht'
      obtain ⟨f, hf⟩ := htot' (tup n r t' ht')
      obtain ⟨t, ht, e⟩ := back f
      rw [← e] at hf
      rw [← h.2.2 t t' ht ht' hf]
      exact hh t ht
    · intro hh t ht
      obtain ⟨g, hg'⟩ := htot (tup n r t ht)
      obtain ⟨t', ht', e⟩ := back g
      rw [← e] at hg'
      rw [h.2.2 t t' ht ht' hg']
      exact hh t' ht'
  rw [Bool.eq_iff_iff]
  simpa only [beq_iff_eq] using hxy

end

abbrev V (E B : Type) := (E × Bool) ⊕ (B × Bool × Bool × Bool)

section
variable {E B : Type} [DecidableEq E] [DecidableEq B] (I : B → Fin 4 → E)

def sl0 (s : Bool) : Fin 4 := if s then 2 else 0
def sl1 (s : Bool) : Fin 4 := if s then 3 else 1

def A (c : B → Bool) : V E B → V E B → Prop
  | .inl (e, x), .inl (e', y) => e = e' ∧ x ≠ y
  | .inl (e, x), .inr (v, s, a, b) =>
      (e = I v (sl0 s) ∧ x = !a) ∨ (e = I v (sl1 s) ∧ x = !b)
  | .inr (v, s, a, b), .inl (e, x) =>
      (e = I v (sl0 s) ∧ x = !a) ∨ (e = I v (sl1 s) ∧ x = !b)
  | .inr (v, s, a, b), .inr (v', s', a', b') =>
      v = v' ∧ (a ^^ b ^^ (s && c v)) ≠ (a' ^^ b' ^^ (s' && c v'))

lemma A_symm (c : B → Bool) (p q : V E B) : A I c p q ↔ A I c q p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A]; exact and_congr eq_comm ne_comm
  · simp only [A]
  · simp only [A]
  · simp only [A]
    constructor
    · rintro ⟨h, k⟩; exact ⟨h.symm, k.symm⟩
    · rintro ⟨h, k⟩; exact ⟨h.symm, k.symm⟩

lemma A_irrefl (c : B → Bool) (p : V E B) : ¬ A I c p p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp [A]

def dF (F : E → Bool) (v : B) : Bool :=
  F (I v 0) ^^ F (I v 1) ^^ F (I v 2) ^^ F (I v 3)

def φ (F : E → Bool) : V E B → V E B
  | .inl (e, x) => .inl (e, x ^^ F e)
  | .inr (v, s, a, b) => .inr (v, s, a ^^ F (I v (sl0 s)), b ^^ F (I v (sl1 s)))

def base : V E B → Option B
  | .inl _ => none
  | .inr p => some p.1

lemma base_phi (F : E → Bool) (p : V E B) : base (φ I F p) = base p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rfl

lemma phi_phi (F : E → Bool) (p : V E B) : φ I F (φ I F p) = p := by
  have h : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := by decide
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp only [φ, h]

lemma phi_zero (p : V E B) : φ I (fun _ => false) p = p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp only [φ, Bool.xor_false]

lemma A_phi (c : B → Bool) (F : E → Bool) (p q : V E B) :
    A I (fun v => c v ^^ dF I F v) (φ I F p) (φ I F q) ↔ A I c p q := by
  have h1 : ∀ x a f : Bool, ((x ^^ f) = !(a ^^ f)) ↔ (x = !a) := by decide
  have h2 : ∀ (e e' : E) (x a : Bool),
      (e = e' ∧ (x ^^ F e) = !(a ^^ F e')) ↔ (e = e' ∧ x = !a) := by
    intro e e' x a
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (h1 _ _ _).1 h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (h1 _ _ _).2 h⟩
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A, φ]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, fun k => h (by rw [k])⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, fun k => h (by
        have := congrArg (fun z => z ^^ F e) k
        simpa using this)⟩
  · simp only [A, φ, h2]
  · simp only [A, φ, h2]
  · simp only [A, φ]
    apply and_congr_right
    rintro rfl
    have key : ∀ (s a b : Bool),
        ((a ^^ F (I v (sl0 s))) ^^ (b ^^ F (I v (sl1 s))) ^^ (s && (c v ^^ dF I F v)))
        = ((a ^^ b ^^ (s && c v)) ^^ (F (I v 0) ^^ F (I v 1))) := by
      intro s a b
      unfold dF
      cases s <;> simp only [sl0, sl1, Bool.false_eq_true, if_false, if_true] <;>
        generalize F (I v 0) = f0 <;> generalize F (I v 1) = f1 <;>
        generalize F (I v 2) = f2 <;> generalize F (I v 3) = f3 <;>
        generalize c v = d <;> revert a b d f0 f1 f2 f3 <;> decide
    rw [key, key]
    have h3 : ∀ x y z : Bool, ((x ^^ z) ≠ (y ^^ z)) ↔ x ≠ y := by decide
    exact h3 _ _ _

lemma A_charge (c c' : B → Bool) (w : B) (h : ∀ v, v ≠ w → c v = c' v)
    (p q : V E B) (hp : base p ≠ some w) : A I c p q ↔ A I c' p q := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A]
  · simp only [A]
  · simp only [A]
  · simp only [A]
    apply and_congr_right
    rintro rfl
    have : v ≠ w := fun e => hp (by simp [base, e])
    rw [h v this]

def col0 : V E B → Fin 3
  | .inl (_, x) => if x then 1 else 0
  | .inr (_, _, a, b) => if a = b then (if a then 1 else 0) else 2

lemma col0_proper (p q : V E B) (h : A I (fun _ => false) p q) : col0 p ≠ col0 q := by
  have h1 : ∀ x a b : Bool, x = !a →
      (if x then (1 : Fin 3) else 0) ≠ (if a = b then (if a then 1 else 0) else 2) := by decide
  have h1' : ∀ x a b : Bool, x = !b →
      (if x then (1 : Fin 3) else 0) ≠ (if a = b then (if a then 1 else 0) else 2) := by decide
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A] at h
    have h2 : ∀ x y : Bool, x ≠ y → (if x then (1 : Fin 3) else 0) ≠ (if y then 1 else 0) := by decide
    exact h2 _ _ h.2
  · simp only [A] at h
    rcases h with h | h
    · exact h1 _ _ _ h.2
    · exact h1' _ _ _ h.2
  · simp only [A] at h
    rcases h with h | h
    · exact (h1 _ _ _ h.2).symm
    · exact (h1' _ _ _ h.2).symm
  · simp only [A, Bool.and_false, Bool.xor_false] at h
    have h2 : ∀ a b a' b' : Bool, (a ^^ b) ≠ (a' ^^ b') →
        (if a = b then (if a then (1 : Fin 3) else 0) else 2)
          ≠ (if a' = b' then (if a' then 1 else 0) else 2) := by decide
    exact h2 _ _ _ _ h.2

def ori (x y : Fin 3) : Bool := decide (y = x + 2)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma side0 :∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → (ori p0 p1 ^^ ori q0 q1) = false →
    ∀ k00 : Fin 3, k00 ≠ p1 → k00 ≠ q1 → ∀ k11 : Fin 3, k11 ≠ p0 → k11 ≠ q0 →
    ∀ k01 : Fin 3, k01 ≠ p1 → k01 ≠ q0 → k01 ≠ k00 → k01 ≠ k11 →
    ∀ k10 : Fin 3, k10 ≠ p0 → k10 ≠ q1 → k10 ≠ k00 → k10 ≠ k11 → k00 ≠ k11 := by
  unfold ori; decide

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma side1 :∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → (ori p0 p1 ^^ ori q0 q1) = true →
    ∀ k00 : Fin 3, k00 ≠ p1 → k00 ≠ q1 → ∀ k11 : Fin 3, k11 ≠ p0 → k11 ≠ q0 →
    ∀ k01 : Fin 3, k01 ≠ p1 → k01 ≠ q0 → k01 ≠ k00 → k01 ≠ k11 →
    ∀ k10 : Fin 3, k10 ≠ p0 → k10 ≠ q1 → k10 ≠ k00 → k10 ≠ k11 → k01 ≠ k10 := by
  unfold ori; decide

set_option synthInstance.maxSize 4000 in
lemma four3 : ∀ p q u s : Fin 3, p ≠ q → u ≠ s → p ≠ u → p ≠ s → q ≠ u → q ≠ s → False := by
  decide

lemma gadget (c : B → Bool) (χ : V E B → Fin 3) (hχ : ∀ p q, A I c p q → χ p ≠ χ q)
    (v : B) :
    dF I (fun e => ori (χ (.inl (e, false))) (χ (.inl (e, true)))) v = c v := by
  have hpair : ∀ e : E, χ (.inl (e, false)) ≠ χ (.inl (e, true)) := by
    intro e
    apply hχ
    simp [A]
  have side : ∀ s : Bool, ∃ a b a' b' : Bool,
      (a ^^ b) = (ori (χ (.inl (I v (sl0 s), false))) (χ (.inl (I v (sl0 s), true)))
        ^^ ori (χ (.inl (I v (sl1 s), false))) (χ (.inl (I v (sl1 s), true))))
      ∧ (a' ^^ b') = (a ^^ b)
      ∧ χ (.inr (v, s, a, b)) ≠ χ (.inr (v, s, a', b')) := by
    intro s
    have l0 : ∀ a b : Bool, χ (.inr (v, s, a, b)) ≠ χ (.inl (I v (sl0 s), !a)) := by
      intro a b
      apply hχ
      simp [A]
    have l1 : ∀ a b : Bool, χ (.inr (v, s, a, b)) ≠ χ (.inl (I v (sl1 s), !b)) := by
      intro a b
      apply hχ
      simp [A]
    have cyc : ∀ a b a' b' : Bool, (a ^^ b) ≠ (a' ^^ b') →
        χ (.inr (v, s, a, b)) ≠ χ (.inr (v, s, a', b')) := by
      intro a b a' b' h
      apply hχ
      refine ⟨rfl, fun k => h ?_⟩
      have := congrArg (fun z => z ^^ (s && c v)) k
      simpa using this
    cases hσ : (ori (χ (.inl (I v (sl0 s), false))) (χ (.inl (I v (sl0 s), true)))
        ^^ ori (χ (.inl (I v (sl1 s), false))) (χ (.inl (I v (sl1 s), true))))
    · refine ⟨false, false, true, true, rfl, rfl, ?_⟩
      exact side0 _ _ _ _ (hpair _) (hpair _) hσ
        _ (l0 false false) (l1 false false) _ (l0 true true) (l1 true true)
        _ (l0 false true) (l1 false true) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
        _ (l0 true false) (l1 true false) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
    · refine ⟨false, true, true, false, rfl, rfl, ?_⟩
      exact side1 _ _ _ _ (hpair _) (hpair _) hσ
        _ (l0 false false) (l1 false false) _ (l0 true true) (l1 true true)
        _ (l0 false true) (l1 false true) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
        _ (l0 true false) (l1 true false) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
  obtain ⟨a, b, a', b', e1, e1', n1⟩ := side false
  obtain ⟨x, y, x', y', e2, e2', n2⟩ := side true
  simp only [sl0, sl1, Bool.false_eq_true, if_false, if_true] at e1 e2
  unfold dF
  simp only []
  rw [Bool.xor_assoc (_ ^^ _), ← e1, ← e2]
  by_contra hne
  have hk : ∀ k l d : Bool, (k ^^ l) ≠ d → k ≠ (l ^^ d) := by decide
  have h12 := hk _ _ _ hne
  have cross : ∀ p q p' q' : Bool, (p ^^ q) = (a ^^ b) → (p' ^^ q') = (x ^^ y) →
      χ (.inr (v, false, p, q)) ≠ χ (.inr (v, true, p', q')) := by
    intro p q p' q' h h'
    apply hχ
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false]
    rw [h, h']
    exact h12
  have c1 := cross a b x y rfl rfl
  have c2 := cross a b x' y' rfl e2'
  have c3 := cross a' b' x y e1' rfl
  have c4 := cross a' b' x' y' e1' e2'
  exact four3 _ _ _ _ n1 n2 c1 c2 c3 c4

/-- the flip of a sum of two edge sets -/
lemma dF_xor (F G : E → Bool) (v : B) :
    dF I (fun x => F x ^^ G x) v = (dF I F v ^^ dF I G v) := by
  unfold dF
  have l : ∀ a b c d a' b' c' d' : Bool,
      ((a ^^ a') ^^ (b ^^ b') ^^ (c ^^ c') ^^ (d ^^ d'))
        = ((a ^^ b ^^ c ^^ d) ^^ (a' ^^ b' ^^ c' ^^ d')) := by decide
  exact l _ _ _ _ _ _ _ _

end

/-! ### The torus base on (k+1) x (k+1) vertices -/

abbrev Bt (k : ℕ) := ZMod (k + 1) × ZMod (k + 1)
abbrev Et (k : ℕ) := Bt k × Bool

/-- slots of the base vertex (i, j): the horizontal edges h(i,j), h(i,j-1) and the vertical edges v(i,j), v(i-1,j) -/
def It (k : ℕ) (v : Bt k) : Fin 4 → Et k
  | ⟨0, _⟩ => (v, false)
  | ⟨1, _⟩ => ((v.1, v.2 - 1), false)
  | ⟨2, _⟩ => (v, true)
  | ⟨_ + 3, _⟩ => ((v.1 - 1, v.2), true)

lemma It_0 (k : ℕ) (v : Bt k) : It k v 0 = (v, false) := rfl
lemma It_1 (k : ℕ) (v : Bt k) : It k v 1 = ((v.1, v.2 - 1), false) := rfl
lemma It_2 (k : ℕ) (v : Bt k) : It k v 2 = (v, true) := rfl
lemma It_3 (k : ℕ) (v : Bt k) : It k v 3 = ((v.1 - 1, v.2), true) := rfl

/-- the base position of a pebble -/
def cop (k : ℕ) : V (Et k) (Bt k) → Bt k
  | .inl (e, _) => e.1
  | .inr (v, _) => v

lemma cop_phi (k : ℕ) (F : Et k → Bool) (p : V (Et k) (Bt k)) : cop k (φ (It k) F p) = cop k p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rfl

lemma base_cop (k : ℕ) (p : V (Et k) (Bt k)) (w : Bt k) (h : base p = some w) : cop k p = w := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩
  · cases h
  · exact Option.some.inj h

lemma It_row (k : ℕ) (v : Bt k) (t : Fin 4) : (It k v t).2 = true ∨ (It k v t).1.1 = v.1 := by
  fin_cases t
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

lemma It_col (k : ℕ) (v : Bt k) (t : Fin 4) : (It k v t).2 = false ∨ (It k v t).1.2 = v.2 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- two edge sets that differ only on horizontal edges of row i flip a pebble off that row in the same way -/
lemma phi_congr_row (k : ℕ) (F F' : Et k → Bool) (i : ZMod (k + 1))
    (h : ∀ e : Et k, ¬ (e.2 = false ∧ e.1.1 = i) → F' e = F e)
    (p : V (Et k) (Bt k)) (hp : (cop k p).1 ≠ i) : φ (It k) F' p = φ (It k) F p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩
  · have : F' e = F e := h e (fun hh => hp hh.2)
    simp only [φ, this]
  · have : ∀ t : Fin 4, F' (It k v t) = F (It k v t) := by
      intro t
      apply h
      rintro ⟨h1, h2⟩
      rcases It_row k v t with h3 | h3
      · rw [h3] at h1; cases h1
      · exact hp (h3.symm.trans h2)
    simp only [φ, this]

lemma phi_congr_col (k : ℕ) (F F' : Et k → Bool) (j : ZMod (k + 1))
    (h : ∀ e : Et k, ¬ (e.2 = true ∧ e.1.2 = j) → F' e = F e)
    (p : V (Et k) (Bt k)) (hp : (cop k p).2 ≠ j) : φ (It k) F' p = φ (It k) F p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩
  · have : F' e = F e := h e (fun hh => hp hh.2)
    simp only [φ, this]
  · have : ∀ t : Fin 4, F' (It k v t) = F (It k v t) := by
      intro t
      apply h
      rintro ⟨h1, h2⟩
      rcases It_col k v t with h3 | h3
      · rw [h3] at h1; cases h1
      · exact hp (h3.symm.trans h2)
    simp only [φ, this]

/-- one horizontal edge moves the charge one step along its row -/
lemma dF_hedge (k : ℕ) (u v : Bt k) :
    dF (It k) (fun x => decide (x = (u, false))) v = (decide (v = u) ^^ decide (v = (u.1, u.2 + 1))) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := u
  have e1 : decide (It k (a, b) 0 = ((c, d), false)) = decide (((a, b) : Bt k) = (c, d)) := by
    apply decide_eq_decide.2
    show (((a, b) : Bt k), false) = ((c, d), false) ↔ _
    simp only [Prod.mk.injEq, and_true]
  have e2 : decide (It k (a, b) 1 = ((c, d), false)) = decide (((a, b) : Bt k) = (c, d + 1)) := by
    apply decide_eq_decide.2
    show (((a, b - 1) : Bt k), false) = ((c, d), false) ↔ _
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, (sub_add_cancel b 1).symm⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, add_sub_cancel_right d 1⟩
  have e3 : decide (It k (a, b) 2 = ((c, d), false)) = false := by
    apply decide_eq_false
    show ¬ ((((a, b) : Bt k), true) = ((c, d), false))
    simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, not_false_eq_true]
  have e4 : decide (It k (a, b) 3 = ((c, d), false)) = false := by
    apply decide_eq_false
    show ¬ ((((a - 1, b) : Bt k), true) = ((c, d), false))
    simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, not_false_eq_true]
  show (decide (It k (a, b) 0 = ((c, d), false)) ^^ decide (It k (a, b) 1 = ((c, d), false))
    ^^ decide (It k (a, b) 2 = ((c, d), false)) ^^ decide (It k (a, b) 3 = ((c, d), false)))
    = (decide (((a, b) : Bt k) = (c, d)) ^^ decide (((a, b) : Bt k) = (c, d + 1)))
  rw [e1, e2, e3, e4, Bool.xor_false, Bool.xor_false]

/-- one vertical edge moves the charge one step along its column -/
lemma dF_vedge (k : ℕ) (u v : Bt k) :
    dF (It k) (fun x => decide (x = (u, true))) v = (decide (v = u) ^^ decide (v = (u.1 + 1, u.2))) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := u
  have e1 : decide (It k (a, b) 2 = ((c, d), true)) = decide (((a, b) : Bt k) = (c, d)) := by
    apply decide_eq_decide.2
    show (((a, b) : Bt k), true) = ((c, d), true) ↔ _
    simp only [Prod.mk.injEq, and_true]
  have e2 : decide (It k (a, b) 3 = ((c, d), true)) = decide (((a, b) : Bt k) = (c + 1, d)) := by
    apply decide_eq_decide.2
    show (((a - 1, b) : Bt k), true) = ((c, d), true) ↔ _
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨(sub_add_cancel a 1).symm, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨add_sub_cancel_right c 1, rfl⟩
  have e3 : decide (It k (a, b) 0 = ((c, d), true)) = false := by
    apply decide_eq_false
    show ¬ ((((a, b) : Bt k), false) = ((c, d), true))
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true]
  have e4 : decide (It k (a, b) 1 = ((c, d), true)) = false := by
    apply decide_eq_false
    show ¬ ((((a, b - 1) : Bt k), false) = ((c, d), true))
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true]
  show (decide (It k (a, b) 0 = ((c, d), true)) ^^ decide (It k (a, b) 1 = ((c, d), true))
    ^^ decide (It k (a, b) 2 = ((c, d), true)) ^^ decide (It k (a, b) 3 = ((c, d), true)))
    = (decide (((a, b) : Bt k) = (c, d)) ^^ decide (((a, b) : Bt k) = (c + 1, d)))
  rw [e1, e2, e3, e4, Bool.false_xor, Bool.false_xor]

lemma row_walk (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (n : ℕ) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (w.1, w.2 + (n : ZMod (k + 1)))))) ∧
      ∀ e : Et k, ¬ (e.2 = false ∧ e.1.1 = w.1) → F' e = F e := by
  induction n with
  | zero =>
    refine ⟨F, fun v => ?_, fun _ _ => rfl⟩
    rw [hF v, Nat.cast_zero, add_zero]
  | succ n ih =>
    obtain ⟨F', h1, h2⟩ := ih
    refine ⟨fun x => F' x ^^ decide (x = ((w.1, w.2 + (n : ZMod (k + 1))), false)), fun v => ?_, fun e he => ?_⟩
    · rw [dF_xor, h1, dF_hedge]
      have l : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
      rw [l, Nat.cast_succ, add_assoc]
    · have : decide (e = ((w.1, w.2 + (n : ZMod (k + 1))), false)) = false := by
        apply decide_eq_false
        intro hh
        apply he
        rw [hh]
        exact ⟨rfl, rfl⟩
      simp only [this, Bool.xor_false]
      exact h2 e he

lemma col_walk (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (n : ℕ) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (w.1 + (n : ZMod (k + 1)), w.2)))) ∧
      ∀ e : Et k, ¬ (e.2 = true ∧ e.1.2 = w.2) → F' e = F e := by
  induction n with
  | zero =>
    refine ⟨F, fun v => ?_, fun _ _ => rfl⟩
    rw [hF v, Nat.cast_zero, add_zero]
  | succ n ih =>
    obtain ⟨F', h1, h2⟩ := ih
    refine ⟨fun x => F' x ^^ decide (x = ((w.1 + (n : ZMod (k + 1)), w.2), true)), fun v => ?_, fun e he => ?_⟩
    · rw [dF_xor, h1, dF_vedge]
      have l : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
      rw [l, Nat.cast_succ, add_assoc]
    · have : decide (e = ((w.1 + (n : ZMod (k + 1)), w.2), true)) = false := by
        apply decide_eq_false
        intro hh
        apply he
        rw [hh]
        exact ⟨rfl, rfl⟩
      simp only [this, Bool.xor_false]
      exact h2 e he

lemma row_move (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (j : ZMod (k + 1)) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (w.1, j)))) ∧
      ∀ e : Et k, ¬ (e.2 = false ∧ e.1.1 = w.1) → F' e = F e := by
  obtain ⟨F', h1, h2⟩ := row_walk k v0 w F hF (j - w.2).val
  refine ⟨F', fun v => ?_, h2⟩
  rw [h1 v, ZMod.natCast_zmod_val, add_sub_cancel]

lemma col_move (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w))) (i : ZMod (k + 1)) :
    ∃ F' : Et k → Bool, (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = (i, w.2)))) ∧
      ∀ e : Et k, ¬ (e.2 = true ∧ e.1.2 = w.2) → F' e = F e := by
  obtain ⟨F', h1, h2⟩ := col_walk k v0 w F hF (i - w.1).val
  refine ⟨F', fun v => ?_, h2⟩
  rw [h1 v, ZMod.natCast_zmod_val, add_sub_cancel]

/-- k pebbles leave one of k+1 values free -/
lemma free_val (k : ℕ) (c : Fin k → ZMod (k + 1)) : ∃ x, ∀ a, c a ≠ x := by
  by_contra h
  have surj : Function.Surjective c := by
    intro x
    by_contra hx
    exact h ⟨x, fun a ha => hx ⟨a, ha⟩⟩
  have := Fintype.card_le_of_surjective c surj
  rw [ZMod.card, Fintype.card_fin] at this
  omega

/-- the charge vertex has a row or a column without pebbles -/
def Inv (k : ℕ) (w : Bt k) (c : Fin k → Bt k) : Prop :=
  (∀ a, (c a).1 ≠ w.1) ∨ (∀ a, (c a).2 ≠ w.2)

lemma Inv_ne (k : ℕ) (w : Bt k) (c : Fin k → Bt k) (h : Inv k w c) (a : Fin k) : c a ≠ w := by
  intro e
  rcases h with h | h
  · exact h a (by rw [e])
  · exact h a (by rw [e])

/-- the robber move: whatever pebble is lifted and wherever it lands, the charge can slide to a place that is good again,
without changing the flip of any pebble that was on the board -/
lemma move (k : ℕ) (v0 w : Bt k) (F : Et k → Bool)
    (hF : ∀ v, dF (It k) F v = (decide (v = v0) ^^ decide (v = w)))
    (c : Fin k → Bt k) (hinv : Inv k w c) (c' : Fin k → Bt k) :
    ∃ (w' : Bt k) (F' : Et k → Bool),
      (∀ v, dF (It k) F' v = (decide (v = v0) ^^ decide (v = w'))) ∧ Inv k w' c' ∧
      ∀ p : V (Et k) (Bt k), (∃ a, cop k p = c a) → φ (It k) F' p = φ (It k) F p := by
  obtain ⟨x, hx⟩ := free_val k (fun a => (c' a).1)
  obtain ⟨y, hy⟩ := free_val k (fun a => (c' a).2)
  rcases hinv with h | h
  · obtain ⟨F', h1, h2⟩ := row_move k v0 w F hF y
    refine ⟨(w.1, y), F', h1, Or.inr hy, ?_⟩
    rintro p ⟨a, ha⟩
    exact phi_congr_row k F F' w.1 h2 p (ha ▸ h a)
  · obtain ⟨F', h1, h2⟩ := col_move k v0 w F hF x
    refine ⟨(x, w.2), F', h1, Or.inl hx, ?_⟩
    rintro p ⟨a, ha⟩
    exact phi_congr_col k F F' w.2 h2 p (ha ▸ h a)

/-- one odd charge on the torus has no edge bits: every edge sits in two slots -/
lemma no_bits (k : ℕ) (v0 : Bt k) (β : Et k → Bool) (h : ∀ v, dF (It k) β v = decide (v = v0)) : False := by
  let b : Et k → ZMod 2 := fun e => if β e then 1 else 0
  have conv : ∀ a b c d e : Bool, (a ^^ b ^^ c ^^ d) = e →
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) + (if c then 1 else 0)
        + (if d then 1 else 0) = (if e then 1 else 0) := by decide
  have hrow : ∀ v : Bt k, b (v, false) + b ((v.1, v.2 - 1), false) + b (v, true) + b ((v.1 - 1, v.2), true)
      = if v = v0 then 1 else 0 := by
    intro v
    have h1 := h v
    unfold dF at h1
    rw [It_0, It_1, It_2, It_3] at h1
    have := conv _ _ _ _ _ h1
    simpa only [b, decide_eq_true_eq] using this
  have tot : (∑ v : Bt k, (b (v, false) + b ((v.1, v.2 - 1), false) + b (v, true) + b ((v.1 - 1, v.2), true))) = 1 := by
    rw [Finset.sum_congr rfl (fun v _ => hrow v), Finset.sum_ite_eq' Finset.univ v0]
    simp
  have s2 : (∑ v : Bt k, b ((v.1, v.2 - 1), false)) = ∑ v : Bt k, b (v, false) :=
    Fintype.sum_equiv ((Equiv.refl (ZMod (k + 1))).prodCongr (Equiv.subRight (1 : ZMod (k + 1))))
      (fun v : Bt k => b ((v.1, v.2 - 1), false)) (fun v : Bt k => b (v, false)) (fun v => rfl)
  have s4 : (∑ v : Bt k, b ((v.1 - 1, v.2), true)) = ∑ v : Bt k, b (v, true) :=
    Fintype.sum_equiv ((Equiv.subRight (1 : ZMod (k + 1))).prodCongr (Equiv.refl (ZMod (k + 1))))
      (fun v : Bt k => b ((v.1 - 1, v.2), true)) (fun v : Bt k => b (v, true)) (fun v => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s2, s4] at tot
  have two : ∀ x y : ZMod 2, x + x + y + y ≠ 1 := by decide
  exact two _ _ tot

/-- a pair mask for a symmetric loop-free relation on a finite type, through a numbering of the type -/
lemma mk_mask {α : Type} (n : ℕ) (eqv : α ≃ Fin n) (Aα : α → α → Prop)
    (hs : ∀ p q, Aα p q ↔ Aα q p) (hl : ∀ p, ¬ Aα p p) :
    ∃ m, ∀ x y : Fin n, (adj m x.val y.val = true ↔ Aα (eqv.symm x) (eqv.symm y)) := by
  classical
  let Bm : ℕ → ℕ → Bool := fun u v =>
    if h : u < n ∧ v < n then decide (Aα (eqv.symm ⟨u, h.1⟩) (eqv.symm ⟨v, h.2⟩)) else false
  have Bs : ∀ u v, Bm u v = Bm v u := by
    intro u v
    by_cases h : u < n ∧ v < n
    · have h' : v < n ∧ u < n := ⟨h.2, h.1⟩
      simp only [Bm, dif_pos h, dif_pos h']
      exact decide_eq_decide.2 (hs _ _)
    · have h' : ¬ (v < n ∧ u < n) := fun k => h ⟨k.2, k.1⟩
      simp only [Bm, dif_neg h, dif_neg h']
  have Bl : ∀ u, Bm u u = false := by
    intro u
    by_cases h : u < n ∧ u < n
    · simp only [Bm, dif_pos h]
      exact decide_eq_false (hl _)
    · simp only [Bm, dif_neg h]
  obtain ⟨m, _, hadj⟩ := exists_mask n Bm Bs Bl
  refine ⟨m, fun x y => ?_⟩
  rw [hadj _ _ x.isLt y.isLt]
  have h : x.val < n ∧ y.val < n := ⟨x.isLt, y.isLt⟩
  simp only [Bm, dif_pos h, Fin.eta, decide_eq_true_eq]

lemma tup_fe (n r : ℕ) (f : Fin r → Fin n) (h : (finFunctionFinEquiv f).val < n ^ r) :
    tup n r (finFunctionFinEquiv f).val h = f := by
  unfold tup
  simp only [Fin.eta, Equiv.symm_apply_apply]

lemma card_V (r : ℕ) : Fintype.card (V (Et r) (Bt r)) = 12 * (r + 1) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

/-- a pair mask with its size bound -/
lemma mk_mask' {α : Type} (n : ℕ) (eqv : α ≃ Fin n) (Aα : α → α → Prop)
    (hs : ∀ p q, Aα p q ↔ Aα q p) (hl : ∀ p, ¬ Aα p p) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧
      ∀ x y : Fin n, (adj m x.val y.val = true ↔ Aα (eqv.symm x) (eqv.symm y)) := by
  classical
  let Bm : ℕ → ℕ → Bool := fun u v =>
    if h : u < n ∧ v < n then decide (Aα (eqv.symm ⟨u, h.1⟩) (eqv.symm ⟨v, h.2⟩)) else false
  have Bs : ∀ u v, Bm u v = Bm v u := by
    intro u v
    by_cases h : u < n ∧ v < n
    · have h' : v < n ∧ u < n := ⟨h.2, h.1⟩
      simp only [Bm, dif_pos h, dif_pos h']
      exact decide_eq_decide.2 (hs _ _)
    · have h' : ¬ (v < n ∧ u < n) := fun k => h ⟨k.2, k.1⟩
      simp only [Bm, dif_neg h, dif_neg h']
  have Bl : ∀ u, Bm u u = false := by
    intro u
    by_cases h : u < n ∧ u < n
    · simp only [Bm, dif_pos h]
      exact decide_eq_false (hl _)
    · simp only [Bm, dif_neg h]
  obtain ⟨m, hm, hadj⟩ := exists_mask n Bm Bs Bl
  refine ⟨m, hm, fun x y => ?_⟩
  rw [hadj _ _ x.isLt y.isLt]
  have h : x.val < n ∧ y.val < n := ⟨x.isLt, y.isLt⟩
  simp only [Bm, dif_pos h, Fin.eta, decide_eq_true_eq]

/-- the torus pair at width r, as a relation on functions, with the number of vertices 12 (r+1)^2 written out -/
lemma core (r : ℕ) (hr : 1 ≤ r) :
    ∃ (m m' : ℕ) (R : (Fin r → Fin (12 * (r + 1) ^ 2)) → (Fin r → Fin (12 * (r + 1) ^ 2)) → Prop),
      m < 2 ^ (12 * (r + 1) ^ 2 * (12 * (r + 1) ^ 2 - 1) / 2) ∧
      m' < 2 ^ (12 * (r + 1) ^ 2 * (12 * (r + 1) ^ 2 - 1) / 2) ∧
      (∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j)) ∧
      (∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j)) ∧
      (∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z')) ∧
      (∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z')) ∧
      (∃ f g, R f g) ∧
      threeCol (12 * (r + 1) ^ 2) m = true ∧ threeCol (12 * (r + 1) ^ 2) m' = false := by
  classical
  let I := It r
  let v0 : Bt r := (0, 0)
  obtain ⟨n, hn⟩ : ∃ n, n = 12 * (r + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hn]
  let eqv : V (Et r) (Bt r) ≃ Fin n := Fintype.equivFinOfCardEq ((card_V r).trans hn.symm)
  obtain ⟨m, hm, hA⟩ := mk_mask' n eqv (A I (fun _ => false)) (A_symm I _) (A_irrefl I _)
  obtain ⟨m', hm', hA'⟩ := mk_mask' n eqv (A I (fun v => decide (v = v0))) (A_symm I _) (A_irrefl I _)
  have col : threeCol n m = true := by
    rw [threeCol_iff]
    refine ⟨fun x => col0 (eqv.symm x), fun x y h => ?_⟩
    exact col0_proper I _ _ ((hA x y).1 h)
  have nocol : threeCol n m' = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [threeCol_iff] at h
    obtain ⟨χ, hχ⟩ := h
    have hχ' : ∀ p q, A I (fun v => decide (v = v0)) p q → χ (eqv p) ≠ χ (eqv q) := by
      intro p q h
      apply hχ
      rw [hA', eqv.symm_apply_apply, eqv.symm_apply_apply]
      exact h
    exact no_bits r v0 _ (gadget I _ (fun p => χ (eqv p)) hχ')
  let R : (Fin r → Fin n) → (Fin r → Fin n) → Prop := fun f g =>
    ∃ (w : Bt r) (F : Et r → Bool),
      (∀ v, dF I F v = (decide (v = v0) ^^ decide (v = w))) ∧
      (∀ i, g i = eqv (φ I F (eqv.symm (f i)))) ∧
      Inv r w (fun i => cop r (eqv.symm (f i)))
  have hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j) := by
    rintro f g ⟨w, F, hF, hg, hb⟩ i j
    rw [Bool.eq_iff_iff, hA, hA', hg i, hg j, eqv.symm_apply_apply, eqv.symm_apply_apply]
    rw [← A_phi I (fun _ => false) F]
    apply A_charge I _ _ w
    · intro v hv
      simp [hF, hv]
    · rw [base_phi]
      intro hh
      exact Inv_ne r w _ hb i (base_cop r _ w hh)
  have hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j) := by
    rintro f g ⟨w, F, _, hg, _⟩ i j
    rw [hg i, hg j]
    constructor
    · intro h; rw [h]
    · intro h
      have h1 := congrArg (φ I F) (eqv.injective h)
      rw [phi_phi, phi_phi] at h1
      exact eqv.symm.injective h1
  have step : ∀ f g, R f g → ∀ (k : Fin r) (u : Bt r), ∃ F' : Et r → Bool,
      ∀ a b : Fin n, cop r (eqv.symm a) = u → b = eqv (φ I F' (eqv.symm a)) →
        R (Function.update f k a) (Function.update g k b) := by
    rintro f g ⟨w, F, hF, hg, hb⟩ k u
    obtain ⟨w', F', h1, h2, h3⟩ := move r v0 w F hF _ hb
      (Function.update (fun i => cop r (eqv.symm (f i))) k u)
    refine ⟨F', fun a b ha hbb => ⟨w', F', h1, ?_, ?_⟩⟩
    · intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact hbb
      · simp only [Function.update_of_ne hi]
        rw [h3 _ ⟨i, rfl⟩]; exact hg i
    · have e : (fun i => cop r (eqv.symm (Function.update f k a i)))
          = Function.update (fun i => cop r (eqv.symm (f i))) k u := by
        funext i
        by_cases hi : i = k
        · subst hi; simp only [Function.update_self]; exact ha
        · simp only [Function.update_of_ne hi]
      rw [e]; exact h2
  have hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z') := by
    intro f g h k z
    obtain ⟨F', hs⟩ := step f g h k (cop r (eqv.symm z))
    exact ⟨_, hs z _ rfl rfl⟩
  have hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z') := by
    intro f g h k z'
    obtain ⟨F', hs⟩ := step f g h k (cop r (eqv.symm z'))
    refine ⟨eqv (φ I F' (eqv.symm z')), hs _ _ ?_ ?_⟩
    · rw [eqv.symm_apply_apply, cop_phi]
    · rw [eqv.symm_apply_apply, phi_phi, eqv.apply_symm_apply]
  refine ⟨m, m', R, hm, hm', hE, hQ, hforth, hback, ?_, col, nocol⟩
  obtain ⟨x, hx⟩ := free_val r (fun _ => (0 : ZMod (r + 1)))
  have hx0 : (0 : ZMod (r + 1)) ≠ x := hx ⟨0, hr⟩
  let p0 : V (Et r) (Bt r) := .inl (((x, 0), false), false)
  refine ⟨fun _ => eqv p0, fun _ => eqv p0, v0, fun _ => false, ?_, ?_, ?_⟩
  · intro v
    simp [dF]
  · intro i
    rw [eqv.symm_apply_apply, phi_zero]
  · refine Or.inl (fun a => ?_)
    show (cop r (eqv.symm (eqv p0))).1 ≠ (0 : ZMod (r + 1))
    rw [eqv.symm_apply_apply]
    exact fun hh => hx0 hh.symm

/-- from functions to tuple codes -/
lemma Z_form (n r m m' : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)
    (hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j))
    (hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j))
    (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
    (hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z'))
    (hne : ∃ f g, R f g) :
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
         adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  let Z : ℕ → ℕ → Prop := fun s t => ∃ (hs : s < n ^ r) (ht : t < n ^ r), R (tup n r s hs) (tup n r t ht)
  have Zof : ∀ f g, R f g → Z (finFunctionFinEquiv f).val (finFunctionFinEquiv g).val := by
    intro f g h
    refine ⟨(finFunctionFinEquiv f).isLt, (finFunctionFinEquiv g).isLt, ?_⟩
    rw [tup_fe, tup_fe]; exact h
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t ⟨hs, ht, _⟩
    exact ⟨hs, ht⟩
  · rintro s t ⟨hs, ht, h⟩ a b ha har hb hbr
    have ha' : a - 1 < r := by omega
    have hb' : b - 1 < r := by omega
    rw [dig_tup n r s hs a ha', dig_tup n r s hs b hb', dig_tup n r t ht a ha', dig_tup n r t ht b hb']
    refine ⟨?_, hE _ _ h _ _⟩
    rw [Fin.val_inj, Fin.val_inj]
    exact hQ _ _ h _ _
  · rintro s t ⟨hs, ht, h⟩ a v ha har hv
    have ha' : a - 1 < r := by omega
    obtain ⟨z', hz'⟩ := hforth _ _ h ⟨a - 1, ha'⟩ ⟨v, hv⟩
    refine ⟨z'.val, z'.isLt, ?_⟩
    have e1 := setDig_tup n r s hs a ha' ⟨v, hv⟩
    have e2 := setDig_tup n r t ht a ha' z'
    simp only at e1
    rw [e1, e2]
    exact Zof _ _ hz'
  · rintro s t ⟨hs, ht, h⟩ a w ha har hw
    have ha' : a - 1 < r := by omega
    obtain ⟨z, hz⟩ := hback _ _ h ⟨a - 1, ha'⟩ ⟨w, hw⟩
    refine ⟨z.val, z.isLt, ?_⟩
    have e1 := setDig_tup n r s hs a ha' z
    have e2 := setDig_tup n r t ht a ha' ⟨w, hw⟩
    simp only at e2
    rw [e1, e2]
    exact Zof _ _ hz
  · obtain ⟨f, g, h⟩ := hne
    exact ⟨_, _, Zof f g h⟩

/-- a relation with forth moves that is nonempty is total on the left -/
lemma tot (n r : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)
    (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
    (f0 g0 : Fin r → Fin n) (h0 : R f0 g0) (f : Fin r → Fin n) : ∃ g, R f g := by
  classical
  have upd : ∀ (S : Finset (Fin r)) (k : Fin r),
      (fun i => if i ∈ insert k S then f i else f0 i)
        = Function.update (fun i => if i ∈ S then f i else f0 i) k (f k) := by
    intro S k
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi, hi]
  have : ∀ S : Finset (Fin r), ∃ g, R (fun i => if i ∈ S then f i else f0 i) g := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨g0, by simpa using h0⟩
    | insert k S _ ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨z', hz⟩ := hforth _ _ hg k (f k)
      rw [← upd] at hz
      exact ⟨_, hz⟩
  simpa using this Finset.univ

theorem nowidth : ∀ (r N : ℕ), 1 ≤ r → 12 * (r + 1) ^ 2 ≤ N →
  ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ PEqualNP.UniformTemplate.rightTo N r rules = true := by
  intro r N hr hN
  rintro ⟨rules, hwf, hright⟩
  obtain ⟨m, m', R, hm, hm', hE, hQ, hforth, hback, ⟨f0, g0, h0⟩, col, nocol⟩ := PEqualNP.Outside.L_lib_25496_aux.core r hr
  have hgood : ∀ rl ∈ rules, PEqualNP.Outside.L_lib_25496_aux.good r rl := by
    unfold PEqualNP.UniformTemplate.WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact PEqualNP.Outside.L_lib_25496_aux.wf_good r _ _ rules hwf.2
  have htot := PEqualNP.Outside.L_lib_25496_aux.tot _ r R hforth f0 g0 h0
  have htot' := PEqualNP.Outside.L_lib_25496_aux.tot _ r (fun g f => R f g) (fun g f h => hback f g h) g0 f0 h0
  have same := PEqualNP.Outside.L_lib_25496_aux.answer_eq _ r m m' R hE hQ hforth hback htot htot' rules hgood
  have hn : 1 ≤ 12 * (r + 1) ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos r))
  have right : ∀ x, x < 2 ^ (12 * (r + 1) ^ 2 * (12 * (r + 1) ^ 2 - 1) / 2) →
      PEqualNP.UniformTemplate.answer (12 * (r + 1) ^ 2) r x rules = PEqualNP.UniformTemplate.threeCol (12 * (r + 1) ^ 2) x := by
    intro x hx
    unfold PEqualNP.UniformTemplate.rightTo at hright
    rw [List.all_eq_true] at hright
    have h1 := hright (12 * (r + 1) ^ 2 - 1) (List.mem_range.2 (by omega))
    have e : 12 * (r + 1) ^ 2 - 1 + 1 = 12 * (r + 1) ^ 2 := by omega
    simp only [e] at h1
    rw [List.all_eq_true] at h1
    exact beq_iff_eq.1 (h1 x (List.mem_range.2 hx))
  rw [right m hm, right m' hm', col, nocol] at same
  exact Bool.noConfusion same

end PEqualNP.Outside.L_lib_25496_aux

theorem PEqualNP.Outside.L_lib_25496 : ∀ r : ℕ, 1 ≤ r →
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule,
      PEqualNP.UniformTemplate.WellFormed r false rules = true ∧
      PEqualNP.UniformTemplate.rightTo N r rules = true := by
  intro r hr
  exact ⟨12 * (r + 1) ^ 2, fun N hN => PEqualNP.Outside.L_lib_25496_aux.nowidth r N hr hN⟩
