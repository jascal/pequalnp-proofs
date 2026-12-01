import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120115_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def dom_F : Nat := 0x1ffffff
def goal_F : Nat := 0x118bce1
def roots_F : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]

namespace S_F
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (1, 6), (1, 7), (1, 10), (1, 11), (1, 12), (1, 13), (1, 15), (1, 19), (1, 20), (1, 24), (2, 0), (2, 5), (2, 6), (2, 7), (2, 10), (2, 11), (2, 12), (2, 13), (2, 15), (2, 19), (2, 20), (2, 24), (3, 0), (3, 5), (3, 6), (3, 7), (3, 10), (3, 11), (3, 12), (3, 13), (3, 15), (3, 19), (3, 20), (3, 24), (4, 0), (4, 5), (4, 6), (4, 7), (4, 10), (4, 11), (4, 12), (4, 13), (4, 15), (4, 19), (4, 20), (4, 24), (8, 0), (8, 5), (8, 6), (8, 7), (8, 10), (8, 11), (8, 12), (8, 13), (8, 15), (8, 19), (8, 20), (8, 24), (9, 0), (9, 5), (9, 6), (9, 7), (9, 10), (9, 11), (9, 12), (9, 13), (9, 15), (9, 19), (9, 20), (9, 24), (14, 0), (14, 5), (14, 6), (14, 7), (14, 10), (14, 11), (14, 12), (14, 13), (14, 15), (14, 19), (14, 20), (14, 24), (16, 0), (16, 5), (16, 6), (16, 7), (16, 10), (16, 11), (16, 12), (16, 13), (16, 15), (16, 19), (16, 20), (16, 24), (17, 0), (17, 5), (17, 6), (17, 7), (17, 10), (17, 11), (17, 12), (17, 13), (17, 15), (17, 19), (17, 20), (17, 24), (18, 0), (18, 5), (18, 6), (18, 7), (18, 10), (18, 11), (18, 12), (18, 13), (18, 15), (18, 19), (18, 20), (18, 24), (21, 0), (21, 5), (21, 6), (21, 7), (21, 10), (21, 11), (21, 12), (21, 13), (21, 15), (21, 19), (21, 20), (21, 24), (22, 0), (22, 5), (22, 6), (22, 7), (22, 10), (22, 11), (22, 12), (22, 13), (22, 15), (22, 19), (22, 20), (22, 24), (23, 0), (23, 5), (23, 6), (23, 7), (23, 10), (23, 11), (23, 12), (23, 13), (23, 15), (23, 19), (23, 20), (23, 24)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23]
def r2sG : List Nat := [0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24, 0, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 24]
def mpG : Nat := 0xfffffffffffffffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_F.map (· &&& dom_F)
def goalM : Nat := goal_F &&& dom_F
def NN : Nat → Nat
  | 2 => 8
  | 3 => 137
  | 4 => 1360
  | 5 => 3537
  | 6 => 2800
  | 7 => 688
  | 8 => 39
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdad91335c5395c16ad6eda4e6981f814191ca77510c0435408acd1a205836cc0
  | 3, 0 => 0x6b12017a6a455ce0699b96136764e628665edb4a662bc18061b720225fef6e255e98655e5dd9784f5cc179c75bf623335adb8d585a93e0fd5a903445586e589a57e07ddb56afa5c7552a58aa549d87b5530d2679511a6ddf4f921e1b4f49e8234d6d72ab4d23a5004b5555b24ad2a4d24a2890ff452f6a1944ba4b3a3e3af3753b0a8f3f3a7be82d3a2dcd343997016238a5714b3741b4dd33ea2e732f3bb11d2ea602242d5ba07e2bb683c02a2ad0a4299285802866a5ff1f40381a1dd2836f1bb2551f1b18efa717ee3155172b1ab7164c6ed714dd83c111e44e1e0d30322a0774ba09070898ca062ea01405adb83d058049060311cfeb0223078c00be1ee1
  | 3, 1 => 0xe87e71d8e62923fee5b3b603e3610eebe1f75a1addcd9bffdd8376fddb0ba463d6ddbdb1d4835aa0d2e19822d1920904c97932b9c68ff1a3c65213fac4c52828bd0b92f8bb41acc6b8b54577b7285c57b3bec464b3adfbd1b3ad6b28b16b135ab03d9695b00a341eaef32cdcae74409eae3d1d5cabd0db42ab5173e6aa97e90da8f00a67a3e37670a1af2ce9a0dd0da69fde6d689c9580989a0005d799dcf167977f47c0958c5c2295780a89943a66149257091e9238b4b0921e3ed48ecc204f8e4dd9ea8e3d30e28a922ef187d5c97385f4f1e7831714b77c403ee57a69856874ff11a272f0250d71b5cece708246c2707a5c4c6f2d9f816cfd5c356bd17cb4
  | 3, 2 => 0xfdd09979f947c43ff90501f1f8c2ee73f26f2fb3f134b2eced3de6ece96fa781e9070cd6
  | 4, 0 => 0xca61c750c4692810c0797d50c00c96b0bec5cf70be234e00bd2f3b00b73f1ac0b4257fc0afe3bd50aa910380a9f65940a9bd6510a8a3a320a8883630a2010da09dd2ee509cbb871099487900984d0f60934f3c9091798ba08eb451c08e74a7e08d6bdee084f007b082f100007e73aa607ddfbee07cdb7ae07c88e19079de44706016eba05c04e430576de1205396b000523cfd1051a771d04f1bdd604e3746604d51d3504a33475047bfcc4046b9bf20440d8cf03e65d6203c6cc81032bb2b102f26bd402c0ca3b02919cd1025781a9023ea759023480450210a6cc0203f95b01d1646c01c659b5012345f100d4ecc400809602004a08d70038526600094ac6
  | 4, 1 => 0x1954e168192e5f7a1928d5f71906e93918d3bc73187a8c951871cb80186bff0e18560a1b18509c5017e62970179a97cb175929e8173c3dd6172f49ff172be82816c2bb59169545911694c1ec168c01ad162c9a9c15e62e6b15da6e5a15d6b65f15b71a7e15826a2514e2aee01469146313960854136f4dee1369ae8e1338632b12ea950312b4b30f1288b6ec1268dfdf121c919911cc8dc2116fb613116d06161142aa6510ec04d510d36ace10cd7fd91080df1f0fc068370f3b4f490f0400c60ef4f0b80ec62f5d0e6e37cf0e115ece0de2c08e0dd821450da9a3620d9f43df0d68ce6e0d3bfd730d3146fa0d1a98030d1a71270d0d8dd30d0796a40ce38e98
  | 4, 2 => 0x2432408123d4549c2346d2382306d73122d09c0422a26636229d61792297148422944848227b32d02245744421c1c42821bba2c221b54cf221a3179b219d3b3f219716b6217d6424216d6deb213929aa20ece4c320c5b53d209c55141fe7a2a61fe51e271f9ad7c51f8fe1251eeb3b531e644bbe1e4f18891e4af3661e1a77661e0201d11dcd14b81d9fc3281d76a50c1d48c1b81d0482321cfea43f1cf25fbe1ce29d671cb6d8e71c79bae21c4f7b951c2a55bf1c10012c1bea01861bd7b5041bc850c71b94b5821b7fe6da1b51478b1aec0bc71ae610b11acb883f1ac220101a8030811a5193a61a37f5f11a2d08f719d6594f19c3123b19a593b3197f5bde
  | 4, 3 => 0x2d19c9a12d15ae9a2d0f43332d0148382cef07062caf02872c7de86d2c68e75e2c676eb42c49233f2c483b8e2c03e7be2bdcfa822ba0da742b7b69a42b5331292b38fda12b36f6202aad91f82aa1c69b2a88f46e2a8136902a7e1e5f2977f41f29715357293f2df428ed7c4728e9202e28a9119228942f44289390c42890da912881370e2824d0622817b1ad2814296827f4613c27dff9ce279b40112770ad5527167f1326f9408826f26cc626bcc7ec26a8fa01263aabec263a590426389c5226338c5a262498772616eb7d261169ea25ca798825a1d30525837849256c839d2558517424eba64224df6ef324aa09d424a2637824965f5a248da5b3243fbec3
  | 4, 4 => 0x38b6ab6838ae05fe38a0ed7f387ee4de37f9cced37d69dd8379cdd14378ee52f3782267d3716a42036f557cd36ee42c636c43c863687945b362c0556362bc6003620aa77360d0ca136047cb735bbd338358304d03577faf9355a705c351b0aca3517549b350634a334d60202347338f53445db8933e8809533e330df33b6941f338dc8c03356ebbe32b6f0dc32b21d6932756bb73234eb8c31fe7eeb31fbbc0031ef74c031bc5c64318a6287317a752830f497b73051feab30463ac330426e31303b1f3a3027c56e2fab61bc2f4f8f9d2f34dbd22ee610c02ec0041f2e8be76d2e49fefd2e01b9062df3becc2df137222dcfdd262d8927e12d819e972d58c954
  | 4, 5 => 0x43e9881c43df540443b8fe58439752f94330965b42c8ccea42c86a0b42b1fc1242a78bfa42a2cfe74272ff834216729541a63b17416d22d7414db80941032f2040e01d6940ded19c4067636b403aeea2400dd9bb3fc97f393fac88eb3f6000eb3f53ab593ef7bc4f3ee31a833ed7186c3e821b563e805a593e12df493e0dc9993e06f5a63dd9782a3dd89b8a3dc9f0c93d6f59723d6812b23d55c80e3d35a2513cf872d13ce667d43cc637683cbd0ab03cb65e073c8106043c1874843c130a293bd2b65a3baf74f83bacdb9f3b5a16933aeba8fe3ad666773ac258c33ab9e6a53aa2e8a73a46bde6399605b739806d77394b4e2739441574392fab7038bdae0b
  | 4, 6 => 0x51dc60a451d85b5e519ef560519e294a5121945e5115f7a150af735c50856eb84fea848d4fbe45dd4fa44da44f919e444f7b29de4eb5c1b34e9945454e8c2b524e880c6b4e48e12d4e1b0f0b4dd1fc164d60bc3d4ca795274ca57f5d4c39855e4bda3ea94bb9d7304bb4ba2e4b8399544b5962f24b2ae50f4b2250aa4b1eed054b12f29e4ab65bcc4a7e92fa49838aff495add12493c23b34932669a49085e5b48b9a54a48411fa047fc70cb47dc7eda47773a3c476d0d554715f07f46f4f6ce46cd2b6646b771e74687ca1b459406be457b63f6455684ec4550b684452dbaab452404f24515d8a04506614344eef42744a064d2449a2d0244567adc4435ae79
  | 4, 7 => 0x60646c69600c0267600773385f2f98455f218c645f1f205b5f0e71c05edc1ca55ea6c10d5ea3e05c5e65b0ba5e51832d5e2d5c5a5db108e05d3f37ce5d1db4105cff6f0b5cdb17c65cc7a1f45cb6f92b5c6da38a5c489f8f5bfada3c5bc9177b5b4466fd5b3f687e5ae9fec15abc2ee55a8f84c45a0c43f759dfa026596b4333595a29715959cb4c591ec3f858e7931758e3755358bce5a5586e589a585b3a89581c5f9d5809378057f85daf57cd4cc057b118f45739b9455669c0d255fd374a55a31b635575e778556a75925527d0c05505a4bb54d7dccb54bd7f8354bae54d549f3c275445931a53638bf5530d267952e7991152d81a0852a9b9f1523da774
  | 4, 8 => 0x6e6c181f6dec224d6de2f4136dd340586dc8fe976da9071b6d9dfeed6d2e7b9a6cf9abdd6c9db17f6c70b1e76c68564c6c63d2896c413cd16c1aad016bc8a06f6bc5dc256ba2e9926b4021bd6b3249fd6b1871b069f5596e69d4c319697d046a6955b36068e7945c68236aaf6782a632676c09b2676605916764e62866f9147b66f0a43766ef1adc668dae1b667c63da662bc18065d55f8265c9c25865af9d6465a9c4066533ec7464d5480264b16ce2648d6620645be00563b9ddff63712a9d6346511862f1d9dc62ce93df62bbb1cc6296e53c6271d22f62670b836240a47c61b6350861b4773261ac6ce061a18a7f61a0be01618d9975613cc2b96104d385
  | 4, 9 => 0x7c9ba75b7c777aa37c707d207c4e31a97c41bac87c41a55a7c1eea517be617727bce686a7bcd44f67b8f0b467b66e1927b5d24fe7b54df4f7b4edd287b249eeb7a83682e7a7db04a7a691ae77a4d170a79af3726785834e877bd25d4776abd34775352c9774768f8771cbf5176e6c73376d230d876cc8fd476c3b8dc76c16845769b37f4767dc5f776564e2b762d8c3d7595f2e4751e1ec174e0eb1c74c81a25745bc13774511452744473c773f65ef1739b817473811b2b734c600e731da0927316aba87303f68572ded2f672b9feb97206995071c543657194c7cc706187bf705f1f2b70487ae0702e861d701175e0700c78086f7fc0986f396caf6e9fd167
  | 4, 10 => 0x8996c2c8891444e688f842ec88e59a0188b78c3c889e2411888bbc01886e2d348806546c87c55e7887a742f38792d240878fae0f877b5c6386d70fb886ca36ed8696d96d866ed2e786567c188634b5d4862e591a8600655285bd780885656d4c855dc08785482f778528973e84cbc9e7849403f983ce959983a00f858391243f8384f1c0830e894182be228a82971a4d8285118882111b7f8200130781c8773e81c4b8fc816943338111476280bd6c7780b1d80880af4b6480a81e26809096a1808964c7808947aa8069c8128031bde28011dadd7fb91bc07f956a8e7f8e2ac17f8ccf147f6e98d87f079d0e7e09c0307ddee2af7da35a247d7b75407ce2748e
  | 4, 11 => 0x9445108593f82c9993d9733a9377b8729364616c9341b703930f245992c62c3792851bd79243c144923624fd91fa11cc919b82279163779b9157147b91275a94912041f99084346b9065cc5d9042a5b6902087179017a7a98fdee1be8fd964ff8fc0d7ca8fbee9218fa5dbd38f9220b08f708c368f105d058ef410588e12a15c8df58d6b8dce506b8dc74c858d82e3de8d5e93048d3f878a8d271ba98d2711bf8d145fd88d0858608cf056508cddbd0a8ccf2e748c5e00668c580bcc8c4b7e588c20deca8c1bd5868c1110bb8c0ac6788bab98428b739b7b8b3915b98b080f158a895ae48a798f368a539ec48a4d54608a2cfc0889f00bab89db69e089af6614
  | 4, 12 => 0xa25c7c82a246f35aa232ae8fa226b428a20b6fe5a1eb1468a1ac092fa18a307ca049f2739fd87a3f9f3d90149f384a099eb0129c9e2dcb069e161ed99ddcb9959dc25e9f9d3b6e119cf382399cafed4e9c28813f9bdc36839bca9d619b17d7919b029cbe9acff4f39acd52f09ab4a4619aa5564d9a785b1b9a3c4d689a259ff799eea41d99e9ffb299e1e1c299e00f6699c3bff3993fee4d992389969922c7fd991f4ef198e9aca2989a8aea98833b27984ce19f982640a4981aeb1397ea64ee97e43f5897be7d7997abf7b39756947f96a514069695302d96847e2695e23fba95dfcffc952b80cb951728fa950f378095021c2994afe2589450f9fd944c3b36
  | 4, 13 => 0xaf467a3caf387ca6af360bb1aece9a53aebe9ee4aeaaf872ae93e5e3ae6c4e16ae100e47ad57ada5ad119043ace436c9accf6fb8ac94eee0ac06ba0babaa183fab89bb33ab383e5fab3050fdaaf3eeffaae7414baa34bb60a9e682d3a9b39538a98b3847a96ee8a9a93c9072a9104539a8acd6d3a88abbd6a8828786a835c401a82b4574a8073f1fa7e7eef4a7c9f1c7a7c47c6fa754e99ba74c4689a7306e7ba6fe4617a6d97709a6c9464aa67fb1caa622b9f1a60a40f5a5bccc59a5a37af7a54b2360a503e7dfa4f8702aa4f685aea4d3893fa4881bfea47fff87a41dc8a0a3f0dbc5a3cf431ea384649ea35081aca33458f3a2f6d846a2badd51a28fce2d
  | 4, 14 => 0xba4290baba319e95ba2021b1b9f9fae9b9f4d5e6b9cf7356b9b4d31cb98ecc75b95b8167b92b48eeb8d00ff1b888957eb8531368b83a9fe3b81428c0b7f22446b7ac1a88b757f417b71fc3f1b6c3f90cb6abdb77b69467c7b6764fc1b64c2002b642d417b641a8c3b5928783b58f6dfdb55e4c74b5169e18b51261fcb509af6fb50819d3b4db6445b4cfa562b4b4c001b48f4a8cb44ef906b42c79e0b403ef47b3eabe97b3e542bab37777bbb3649dd3b3491bb4b340c800b2f988eeb2f92e80b2c43624b2a44364b28e1159b2674085b21e235bb1dd02e4b1890eb5b11bb453b1025cd8b03d9695b02c6ec0b029f592b00b3e6cb006e16bafde259baf8f8f34
  | 4, 15 => 0xc7714d58c76c63d7c74d0af8c74a4c2ec6958693c68b4c3cc66b0699c65690cdc63844d7c625b963c6253c5fc5fd4f4bc5f3fc1dc5e41207c5a4c5c0c55209aec54eff20c545e915c50f17cbc4bd0b53c4803d9ac47905ddc42bc63fc386c807c361a788c340a6dcc2d128dac2b62564c272fe53c25a4f09c22d405fc1af8658c19e00d7c19b1b88c161bbc2c1184eecc05a8239c02ce0a3c018269ec006950bc0062c28bfb882ddbf87951fbf784023bf1f0b79bf0e4acebeedf9d7bec837b9beb5d856be3708e9be02dc66bdf005dcbd57d4adbce54275bcc6d8d0bc7bff6cbbffe23bbbfbf050bbc9fb1bbb7bf27bbb50ec09bb3e890cbacc3c13ba839c7e
  | 4, 16 => 0xd254f6a4d24ac0f0d23da680d2336ebdd218e60ed206a4d4d1c0c624d1b4a71dd18e463ed0e91e78d0c2f8b0d0bc15a5d0b7f082d060034dd047cc3ed03f4894d03cd59ed03b685bcfeacd1fcfe9f576cfdfb76acfdc5331cfa78e52cf7ab68fcf68beb7cefe770acef93ea8cef144eacee93ae9ced2693ece8526face2a3859ce239985ce1f9a55ce0707e4cde06ef3cdd6462acdc1164fcc4fcf47cc2669b0cc1c90dacc038f49cbf19a83cbe31a5ecb7ba8f1cb7aad44cb71f5d8cb6b70dbcb677146cafda8f5cab42925ca8a4574ca4adbd4ca1c053eca0bdc41c989581fc96aec17c95801fdc9413792c893b57ac863739ec83f0c96c7a28e24c79c9b7b
  | 4, 17 => 0xdc27a332dc245206dbd01ca0db0ba7aadb0ab071dacf5aa3da66b39eda44740bda2ff5efda180133da0b0cadd95d7830d8f10584d8bc55a4d89f53d7d85443ded838a588d827db42d7dd100fd7d9219ad7c4450cd7c28736d7bd8f15d76fe5cad75de5cfd7595ff3d71536fcd70c9965d6fdf551d6a0909ed681a020d67c818ad67974f0d5e75749d5e35e66d5dbcb34d5b7217ed59c1284d57d9e36d4f7ba92d4a3335dd478e331d4423d14d427c515d3f75161d3d6d155d3d68049d3c168b8d3bbd167d3b2e065d39b134fd3999d9cd376cb28d3717f6ed36d7506d362cd01d2f21c74d2f00787d2c215cfd2a47329d2866c3fd27d8d5ad2760798d26eb8a1
  | 4, 18 => 0xe738ba4be6ef3b53e6ed4986e6cc6de7e6be7d16e6bd1c23e6a5e23ae684c7c3e66858bbe6545128e5ddd68ee5a51eaae57b53fbe5262a27e4f9f123e4d85abde4c43297e496a568e4465509e4279baae3f53ea7e3d7e774e39edb1ee3981c0ce395880fe368dc7ee3546798e319e084e27ee49de26cabede215d2f8e1fc3a03e180f58ee15cce0ce15c73e2e0ef2b6ae0e60b63e07d689fe051a88be04bd30be03e6cffe0396266dfc0b2f8dfbeb4a6dfb73c15dfaabb54df801d13df270283def9d0cfdeb538aadeb49f6bdeb21f0bde60c9ccde4d54b4de1373d5ddfc0496ddf16b8cdde540adddb66494dd85ece5dd7eb40ddd3aff71dd217cf3dced800c
  | 4, 19 => 0xf2479916f20d78d6f1ccfe07f18fbf8ef15b8a4cf15b0e2ef1068756f0f5a7c2f0d043fff0a9fbf9f019cc45efd193eeefcde3b6efb2da8fef8e173fef4b7848eefedcb6eefdcefdee763676ee1f98c7ee17a9cfee02bc87edd1ef7cedccf6dbedc35ac5ed9abddeed8b4fbaed56291bed476ae3ed3e3d18ed3b707ced356b84ed25e3f2ed224c57ecfff4e3ecf531b6eceaac14ecd38d6decd2251ceccb927aecb5ada3ec6ee240ec3d7da2ec098c03eb835af0eb18565aeb0bee23eafff561eafb1294ead0b679eacb1ea7ea7acc5cea585bc1ea497a54ea341cffea2f8deee9f170c4e9bfb592e97ee4f6e9051044e895a9d0e86882f8e8257370e76547a8
  | 4, 20 => 0xfb9bdd88fb97de7ffb7c3607fb3569bbfad9165afad27654fac954e1fa906263fa788b40fa6595cefa48a351fa481a7df9dc491ff9ad13a3f9896b2bf9540578f94ae264f92c35d7f92a848df914002ff8e43e2af8bfcab9f88183f2f87cd86ff84d7dc0f846334bf823b6a0f81da2d7f7f9434bf7c941baf7c3d267f7ae485bf78b3986f78a7531f7761793f74bc7def723f601f6f553eaf6e6a339f6cc6bdef6c3f3d5f6ac934ff65bf55ef651519ef628586ff59a232df56f126ff525d68ff4f907d6f4b3a9dff3f9337bf3f28ab5f3d0855ff38ce508f37f52edf35eb730f332a520f3309451f32571b2f30cbc3af2aaa4f2f29c90ebf26fa678f25770fd
  | 4, 21 => 0xffe6d105ffdb90b6ff8d639eff6126b6ff5e2a31ff0cc754fe891738fd87d6b8fceecca4fceba752fcdadf27fcd6ee33fcd3a74ffc783047fc307177fba7c7ce
  | 5, 0 => 0x4dae49304a9ce3204a11195048646f10480b93d046127be042b8688040e844003f5351803e13baa03dd77a203d5790803d352e303b8bae703a285ca038cec6f0368980e03395736032a4680030ff687030f57ff030bf8e002f26bd402f1e14602db86f202c1ea69027693f002736d5f0263bf63025a11a1025781a90251159e024b55b5022039ce021ea6bb01e68f7501adb98201a23947019af69f019543b7019197a00190bfea017935760166000c015ca2a4014cf42d0114305000f7fc5800f070ae00dd5d3d00dab01a00a5c38400887309007b7f26006374930062c5070059c054003cd3000033d8de0031f8940028edf5001db54b0011353d00063548
  | 5, 1 => 0xa19762e0a12a6560a023d0c09ea5bf109e6639d09cfb43909b3e9dd09b15f8609b13b2c099bb37d0985ab170973ca5309725a62096616a3095a3bc3095817be094f816f0938060f090fa2af08d6bdee08d2c3d508c88c4008b908a608a77332089433af08941675088d8321088958e1086e4dc408665e910855c1850846dff108466d2a083b24f8082f0e51081b43a7080e9d5807c1d9aa07944a5c079344bf0783350c0775c4ec076e391b07681d0d075ed1e1075d356607310157070541fd06fdfe6406fcf49006a0aa62068f95f6066db362066843c406338a49060c6fdf060b3af205f0d6f705d4325d05baf86e058cd2ee055bcc4a05560e06054c8027
  | 5, 2 => 0xea599b00e99257c0e7b8b300e3afecf0e3259790e26935b0e231c3d0e1efebe0e197a8f0df661db0df42cab0de197b40de124d00dd821450db81ea10db69db50db332960da63e100d9969600d3f74b70d103b2c0cf7f94b0cf3651f0cf2fec10cf16d1f0cee80020cd8d90c0cb495d40c9bf2c40c95e29a0c8adf540c89e2320c819ea30c7df3d80c743b090c67e6c40c58d50c0c3d36090bef3f5c0be8eeb60bc4e4850bbb38ac0bba0e480baad1b00b8934f00b7f03830b6e543d0b6531290b51d82d0b49bbf10b3b8ba50b1888540afe8cef0af379380ada197e0aca5a1b0ac5126e0aa142df0a9727340a7af9120a43a75b0a3475330a2d22340a2a5328
  | 5, 3 => 0x145991401458f61e143dbce714359ef714076b4113e5b96f13cfd91e13a452a4139869c31393ab82138cfc1b134733a8133d69d71338632b132e9a341316ead812fdf10112f35bf212ee4cc312c6362c12c1f30312befda312a26e42126a05ce12669f2d1264579c1261ee3d124c342e123b4d871215c79d12123aae1201f87111ffb4e811fced6211f93b2311e655b2117d5814117b757b114df7e51147b73e1138bfa910fa7efe10e70b2f10b45c9d10a87dbc109631a61091e487108d77d9107428b11054cc7810293298101f6d3a10098c011007232d0f7820370f6e45590f401a490f1ee1720f11d3460f0e77d40f0400c60efbb99d0ed8ef3d0eb0c58f
  | 5, 4 => 0x199a65d1198c073e197d381018eda9d318db7be018bcda24189acb711894e0ec1891938a188d52e31888e27a1886840b1881883b186529c8183b3d341839e42a1832c0f1183076ca181ef0a618161bd4180965fe17e3089b17dfab8317da8d1317c21b5117c123ff17809f78176a80f917510a2217505f141745438b172d34ee1703aa831700faf216eeeff516edab9816ac318116a49744168653eb1682d605165f9236161b5c64160cca621604f8771602a3cf15e63f1815b3a0b015b30ca9155d406c155526601548843f152f758c151436b0150f97211508619614fb247514f1a6d214d3c30514cc185014be7a7a14a73a8b1495c51814943a5214694958
  | 5, 5 => 0x1ec37a801ec06bff1ea126b61e5685071e4a3c881e35875e1e3200601e1b18301e0b40e71df2103d1de2f3a01dbef1371da499e01d92ee6f1d41bd681d3f03ae1d3d078b1d0e9a861d0ca7f51d0a5e9a1d03bf0a1cf17cf11cde3de41cbc0d461cb625161cb481501cab58081c96d7ef1c91440b1c8f59e71c866bc41c7eafa71c7a715d1c5a8dc81c577a151c3618811c254fee1c10012c1bfaff8b1bf085731bea01861be4dbe91bddedb11bd052191bcd7f651bc4b7b01bb8e4301baac8ff1b8d6b6d1b7aad361b1b4ffa1ace20f51ac658251ac25bd11ab84a0c1ab7b9ed1a8a98731a75a5231a73fa491a3c0a651a092d061a01896b19e71290199c2590
  | 5, 6 => 0x23156ea0231364d7230dd6ad2300940822ecbba022e56f73227f02a9227e534822775749225be3e122457444223bac292226965222266613221daefc220ec94521e0b82321d8ed0721ca585021c8b72721b889ff21a2b5f721a2510421a003be2168c99f216234b0215a225f2152034c214613022140a23f210f3f7d210004d020eac7e320e07e2220bfc42220bb7e3d20ba78eb20ae6f7220a94684209da3e9208f7db020888694206acc4d2054be69205156a720353e23203311ee2010898e1fee843a1feaee281fdb0e681fcdbc1f1fb98dc81f9ee0951f9d44dd1f8c44401f6208821f593ea51f57a5141f4bc4831f1adb061f0782b61ef33c631ece0ae6
  | 5, 7 => 0x26fe4afb26f8e2f226f4f68c26e527d126d4659326ce351826cd4a7326bafdfe268f4bb12650578a263bfa8426319e2b261d5f31261b19292606bae62604097025f19f1c25dd786825db33a525d429d725cfb5e625c1212f25b79e74258d9e7525840e322583fd53256cf0ff2558fb892552b1f02550b45325307f79252baf22250de5592506966224f737c124e1165c24cf01d424c2cef124a4546224950f6d248f29952488789524751363246948602464f86824476622243a40082438d16b2436e05e243240812407526d24020fcc23f10c9423def57c23c8a8a523a04625239eebfc23917159238a04d8237444cc2342674c2331e99c2331607c23301862
  | 5, 8 => 0x2abe0d522a935fe02a913da92a8efd9b2a8df6d92a82b86a2a7f76262a7e1e5f2a7458cd2a6b3f132a11e20829f30cae29e34c6929ce86ac29ace72829a372d5299a37712992253a2983de5c297378ad29568c9b294a301c293f2df42934bb012931c2532930889829247177291a12eb291152b1290aa01428ffcea628ed7c4728c2868328c00b4b28b63f4328b0b47628b0438428af10b128a674aa289aabd82890742a28697cc9285a8c7d284c9ef3284a9a8d2842e450283686a127c4d95627b2d9b127ad51b127ab6ada278dbc18277d8444276f7fa7276b38d72769445e2764b60927468c3d273d65c127350e1527338c552729b6d827232ced270d7afc
  | 5, 9 => 0x2eeef6ab2ee888842ee4759e2ee307c12e9e1c2f2e8be76d2e6caf142e69fa6d2e5c2a952e57ac7c2e40c5e62e313ba92e1503802dccc6ba2dc5069b2db85b082da81b7a2d8f17412d8927e12d8397d32d7f0a872d17f3592d15ae9a2d129d462cf40d292ce8c7f42ce1ce8e2cdab8fa2cced1652cc837ef2cb914a92cb82ed22cb5e9fe2c9070de2c7990372c71e0902c6e65df2c5244b62c4367d22c30c0192c222e212c0b37d92bfac1162bed87b12be0fc1b2bc9e2832bc7294f2bc3b6902bb1e3522ba434f92ba2718a2b997a1f2b6f71882b561a0d2b41bd6e2b3c1d2e2b38fda12b15eadb2b030a5c2affded72afbe43a2aec219f2ad01e122ac1a830
  | 5, 10 => 0x32fcd33132e1dcdb32dc52b332d6d0ee32d13ad532cfa71a32c56dc632b0408932932d0c328e5d183267e5f532553d05323d1ef2323aa2783228a99f321d3e74320d1f0431ff6cec31f81df531cfa7ec31c2bbd131b101f43191ae90318923463185176c3180b12831738126314c7d2c31131f5530f9148530f0c57630eca48930e2def130e16ad630cb6ac230ba0c2830ab6b3a309e2d82309cd6833098db9f3083c0c9307248f3306c554130652ebe30272c92301c5096300d54f6300a9bc22ff1dead2faec5592f9224b62f86eba62f855dcd2f7cc6e72f71dbc52f63845a2f5bd7082f45e8222f32e60d2f2f217a2f18f3042f12380d2f087d362ef1be33
  | 5, 11 => 0x368a955d3674614f366cdd16365181f7365127b0361db850360cb7cf3602da4435edfe7035e5551b35775bc6356473273561b9f3355cb148354dc7c13543a48a35347fcb3520c2883515c8ea35099f4834f25f7734d759b334cebb4434c1cda034b5b43134b4a77334b10f4234aca48a34a4b62c349e7ebf349621753494f66134855bca345fc3093442b0d3342f1be23423308b3416251733fe63fb33fe46fc33dc12ed33d7ddd833d4f05633b1657b33afaa4633af3e9c33a5c91233a58e3833a22086339b2ddb33946129338a30aa3385a9b333806db9337a70553369b3b73362536d335d2baf3353786f334097483339b546333971af3317ad1f330900ec
  | 5, 12 => 0x3bd100503bcf8ba43ba946223b942ce13b7f97033b672f553b5a16933b539ae03b50c5713b4683963b38a2703b2f75bb3af477043ab40c673a95615c3a9017893a7990cb3a5243ff3a0d8e593a086c453a07a4b239f43ff939db3f1939d511e939d0740e39c74bce39aea46839801a14394283ed3941b70c3940f8b13923915939213003391e59e6391bf4ee38fc5d2738d3887138b6ab6838af492e38a7b7743897f406388ac61e388189f5386b5b913856999b3854a7c9384ddb1f383c3f43382e75da3819aa5037f52cda37efac8837e8b97d37dda93237cea6b737c11a4337bfd4ac37bc21ca378b2a08374f4144374397ba3728778736cf8768369b7257
  | 5, 13 => 0x3fa5ecb83fa5111a3fa494633fa376a63fa2bc553f96c4b33f7c41d53f5145333f4984de3f10c8883edebb0e3ed3facf3ed34c0b3eccc3123ec31f6b3ec0959d3e9f35cf3e8e71083e8336233e81438c3e71b25b3e61d25d3e54f6363e4aecfe3e3e04bf3e28db973e0e1b753e0b62413e05303e3dff35243dee85703de4b6403dd9782a3dbe14ad3db564bd3d9464113d911cbe3d79b2be3d5e0ae73d4dee153d3f6c3c3d2d12913d2ad16e3d1e11403ccd46033cc9d5823cbd0ab03cabcd763c97193f3c76e5603c6af1503c66f8863c53859f3c4f38923c492c9d3c40e2c03c35c4e93c143dd63c03471f3bf811f93bf6f9433bee38313bec99203be5a7f9
  | 5, 14 => 0x445f9976445d7c40445179bd444d97eb443d3bb44432ff484411302343dd155443c53d924394f4c7438c7c9f43858c8b43809724435ccb35434e01be434c59284343593b42fa7e2642f01c7d42d74fb342d0e22e42b730d342a4fd0f429c52724292f4e1428e668a427a8e7e4266df5c4261b814426089884257df2542556dff42289da641df1ed041cf3b2041c9067e41c50a8d41c26ecd41b37364419e09634172b45e416bc1aa41340bdd4133a4b14121521d4116c9d54108d85f41019c9c40e943c840d6670b40c2a43440bec3ce4079769840510c804037cf3c4024bcab401571d33ff882f53fe501103fd9a2d33fd2ea4f3fce470e3fc654833fac763e
  | 5, 15 => 0x493c7a594932669a490fa69248fd4e3f48ea216a48daea7848d8e42f48cafd9e4899ca0148848e3e48845fe64873578a486f5ed7485ac5194846541b483acb3f48342c28482a035f47fc70cb47bdccea47950afc478e860447653bb8474199ed473d16264735365b4700003746ff14bb46fb3cb146f41ca146f050c746d7dfea46b947bc46b903a346a1ace1469693c9467a26e546704e0f46602a4e4654058246271ac44621f5b5461f1cef461f19274600e5bc45ef8f7145d5e7af45cf662645cc39ed45ca8c4d45c5b30d458224c04557c0b14551662a45431b574507e65a44fc6e5544f7069944de771344ce9d0b44ccf5f1449c31b2447107b84461842a
  | 5, 16 => 0x4dc9c3bd4dc4c9364db4cede4db2984a4dadd5a74da8ade94da8a4f44d9cc7584d4ea66e4d4bc5084d2fa23f4d28931a4d1f21d94d0a81c04cfe1bbd4cfbcc814cddc2d54cda29744cd4c3c74cd4356a4cc275d64ca9ea424c9e3faf4c9314f34c5c01fe4c5a62094c0d13204bd099a64bcdcb864bcaa4ad4bb495c94b9abc3c4b92d7404b5962f24b593d304b37df624b35b8444b16b5e54b0badb74aec31494ae5a8f84ae444174ae0c06f4ac7f90c4ac0b6644ab3c0824aa209d74a9b89734a99c46b4a9305c94a9092d34a74406e4a72aecc4a42252e4a3010664a2c46054a2963994a040d9e49e9287149e534cb49bc7bec4994229e4952343f493f3846
  | 5, 17 => 0x51c3a2ff51c0615851bb2e2651ad1d2851a226325162fb1c5151b286514c1b0251356f9851349f15511d63e851153e0f510e034751016dac51011d0550f44dd350dc6fd950dab8f950d6179750d32a1a50c79ac250b3650a50b19d0350afdbe150a3c015506f89cc506b4de250583a09503b147e503980aa50371b9b502f88695021e081501e876750030e2f4ff2ea4f4fe223c64fc77a0d4f9e7b054f86e4654f8589164f83d34a4f6c31ba4f5649234f45e5f24f4042dc4f316e234f12c1964f102d3b4f0d76724f01366b4ecca0664eba01564ea718a24ea0781b4e9b54c94e95fa494e9300ae4e775c9f4e4b0e964e4169024ded5ad14dcfdfa24dcea49a
  | 5, 18 => 0x56afae365696ec9c56904b1d568c26b2567288655670c9a1566eeb80563eff67562772725623d9d5560412a455f0e3ef55eed5d255d5cd1755bb4f4b55b7f40b55979de955975d8155717f2d554265ac5535bfd25521d3a55516f96055106cf354c3025d54b8ce9a54aae7f554983140548efe7c5483b32454760a31546eed45546bbe685445feb15438e91d541de46f540417b253b1356553a5852f537dad44537a88bf53729102536638295364f30a533c2a7253344e56531d7de5531012d952fa6c2e52d79ba052b0b739528c62bd5288985c527b98775230cd44522e9279521706c552114c4a520f9ce551fb8cf451f55d8051f42aa251ce4ce151caf310
  | 5, 19 => 0x5b5dd1875b4cb55f5b42e89f5b2e57875b26a59f5b0102dc5afdd1625afcca325ae9fec15ad3f40f5ac905435aac1fb55a9d20b45a91cfcb5a8d1f9b5a791a165a5b6e655a3339b55a1e745a5a0af94a59fe788959d0bff959cb4bfd59b3d90759b0358e59966bce59918901596cc6fb596b43335965aaeb595b35c65950688a594d8e04592c0aac5916cc3b590ec1b25908f5df58fabccc58f5ac2e58e271c458cc0e4b58cabd0358b4870158b3b0ac589786d5583fdb435838fb9a583800c4581ef1555818dc4157d9aa1a57c34ecc57b3d81e57ad8ab35789492b578784cb577cac325756cb6157413d41570942ec5702b43556eafcaf56e29b7956b44456
  | 5, 20 => 0x5ff1849b5fa7d7ff5f9e840b5f7a201b5f79e75c5f7909c85f6e7c4b5f6650bf5f6602535f5ffbb65f5a2eb45f47cb4f5f39cbac5f29e87d5f2392b15ef75bfc5eebb2725eea629d5eea0b4c5ed452085ec1e3ec5ebfce225ebc89f25eb26a575eb1f71d5e9b51be5e8e907e5e72249e5e5962985e53d4235e48fbdc5e416c8a5e3d14c95e3cbfea5e3c339a5e1a03ad5df6332b5df404075dc3bddf5dbc0c295db00b275d97d76c5d8edb755d8d79e15d8d2b2e5d78c0325d1c8ac05d1711625d1392205cfa94415cf7a10f5cd062205ccbc35a5cb60f345c7d68525c5fd51f5c58a0cc5c42d2955c3cc1cd5c2268635beb25535b8ba8235b7754ed5b61bafd
  | 5, 21 => 0x648fc91a64563256644f76c564449a27643fc5e66404e3d763fc493763dbb8ed63cf11a1639ea0de638168566378cb216374e3646372d39f636b488f635360676350f79363477d45633ac8c56338e02162ee222262e20a4662ca1a5762bc402d62acf0cf628ea5a2627930a56252ad8a6250fc88622f25ec6221b18f622095046216511a620edc8d61ccb73a61c8a7cf61b904dd61abed09619b103f61903d096186e81961835179612b6ca761202b1c6112b3066110d958610df21560f99f6f60ca638c60bc15f0609751156096b04d60775b0860738cbf606dfd4d606cc1036064265860578668604a8adb603193c36008ed735ffc40325ff8dbdf5ff18ce8
  | 5, 22 => 0x6a7054536a6e87946a6a09a16a2648e66a12ac746a11b28b69eab9e6693d5766693127646903f4db68fc987968f81f8968efae1b68e1196468b04931689c234e68880c9a686b6704685679bc6825808b681c9f59681a93f768195fed67fcaeec67df0cef67ceee1267b3247d67936bfb6779a127675a606367474ebb67336d12672b861967274aa2671ff38066d7ce4866d4d6a666c29f7566c1eed466aeca3e669b525f66940a1c66913ad7668be1c166826b146669945c666093ed6647c567663c430265f9806a65ea743f65d71825657fca47657ddaba655fab5865461b036533ec74652e935e64fec5f164f069c064bf75a364becedc64a46e9a649d3789
  | 5, 23 => 0x6e4baad36e47c0656e4647ea6e44a6376e2cace76e1a1d4c6df79d236db274656db0644c6d8ffffe6d8662556d8451866d6b48c66d48e1c26d4300226d18ba016d0975536d044d866cf57de06ce13b166cdd18b56cc363ad6c8820e06c837afb6c8239126c7ca5166c6bb7eb6c6a1b7d6c3773b26c348fc76c2f3d176c2692bc6c2318cd6c0299ed6bfb255d6be49fd76be37cc36bca076b6ba676b86b9e284a6b8924086b8316d76b5a448b6b4f3ae76b4e08676b4dae036b4c769d6b4964f76b4930756b30eab66b2fe2b56b24fed16afe29676afdb92e6af77ec86aef3b5e6aedef1b6ac7ef756abf655a6ab45a216aa1c5e56a87d6a86a754ed66a72d599
  | 5, 24 => 0x71e206c771c9d4c8719f85137177b3367168a214716132c4715740a87149111f713bdb297138f053713220297130ebf37126147271237abb71236233710f2c0f70f66b6a70ecf3ad70eae1c370d105e070bab35c70b860af70b5403770b37bdd70a919f370a541e970a5307b70a50ed37099df927095e9ee707c15a470742219706e4ba4705cd02270527c82702e6c597028124a6ff3cbc16fe822376fbe609f6fb9bc5e6faa8e426fa4622e6f9d3f976f981b986f932a626f8298726f7fece76f7c08f96f4cc50b6f1fb11b6f1bc7b06f1a267f6f1001216f0450d46e9461026e80b6cd6e7bae1e6e7a56326e7207236e6966a96e64209e6e6056286e4d98a6
  | 5, 25 => 0x75eb9bb475eb20a975dce8a375c504be75bdbcb475a6df4a75a56f137574791b7569fb2a75509d32753cdc7875353f3a752cd38f751cc5ad7519b01274f08ac774e8a2ee74e66c2274dd520574d7ce7b74bb78bd74b9530374adde6e74abafbc74a8c4e6749bd7b2749b2a27747cb72c7477357a746dc20e7459a1e97450c9157449d93674153f44740bd70a73b0ed8a73a7c2ad739e9f99736f48d1735cc743731eaae073179085731387ee73102e7072fb4dc572f89d7372eb0df172e5b4d472e2fba072d5412772c2852572bbc47372a841b372a13af5729d64a67299f0807273a1247271600c724d00807225f7d972255d177223733472178f9c72020590
  | 5, 26 => 0x7b15e5c67b15a5be7b15250f7b0590ba7af9d0427af10a087ad025a37ac0ade97abaada57ab3df0d7aab223d7a9dc60c7a5ba23b7a3ecaf27a3470367a320fea7a2f4deb7a16eb907a0a681979ec32fd79ea064579d3b18279bb143979a7d43b799746c0797953a67966e9a679608489794f524179205e0c78e06c6478de9c9a78d2071e78b687327895954478579318782fa0fa77ee28c877db93ed77d8ad6877bf0b4477a47f76779b657e77614068775317e5774e03af774768f87743c04c774289d9773f6487771bb2af77194d0576f5ca4076e0b57576dd1c1376cbed7c76c5866d76a820f57690912d768ad7387688d3197628f92175f8a34775ef9abd
  | 5, 27 => 0x7f778d067f63f6467f60607d7f4f8aa77f39b6d27f30f4bb7f22d5cf7f1c05067f13b6e97f01fd817ee34b707edd1e2d7ec70d317eb908bf7eb800447eb202ef7ea293ca7e8887a87e7e214e7e54ed2d7e51f5807e3d1e557e28d8c97e2650c17e1e78ac7ddd34467db910e97d9d9ea67d96b3807d910fea7d8b67257d7806f37d69d55c7d6419147d5513ad7d39a45c7d272e657d259baf7d1eae1d7d1c2c117d1806607d0b4afe7cff60677cc2a7507cbac9bb7cb738e67cabf5e87c9fbd1e7c92648e7c7f1a027c5ffcbb7c5a5ec77c4481257c2521a17c1a16ea7bf39c897be383ca7be37c657bc045457bb3512f7bb0e7947b6fc71d7b28a9f97b1cee0a
  | 5, 28 => 0x83c276f783879a1f838227698379254d8366d75c835fec3f8357295c832a7b238318caeb8304f94582fd4e6b82e64cb882de188482d3794082bcbf3e82b98ac582b6174f82a41b3d827bd684824fdeb8824d45cc8243b402823af7db8231b9238226c6cd81f00cb981ced99881bfefe0818dadff81810b708165aee381602a8b814b297c8149c2328144d370813feaf981357d1981342e96811f2d59811592048106ce3881038e518103725080de0ce280c991cd80b5a93580b5169680a2218780a0d772809096a1808947aa80552bef80524a338051ee808038728080140b788011dadd7fe37aab7fda45447fd920d27fd4b6c17fca9b477fc0cc5b7f8d2835
  | 5, 29 => 0x8859167a8829e5578821e62c881336aa87fbe68687ef3d0287d7261487ce643a87c366db87c0f157878d793a8785042f8778f0488777fcfd876e2e5c87667678875b53d9874d6db8873699438725f7c98702f48586fb39e186df631986c8587086c079f386be8cc486b73a2586b3881d868a3cdd86806aed866ed2e7866b63178659421d865484d586541e158646a79786401a2c863e81fb861317cf8605a19385f0a084859615318577f697854087e7852b38598524c5f284f921bb84f322c984f2de9c84ef938684e449e584cb2e9d84be57d384b77eae849403f98490a9448473ce0f846099c9843c035e8430ec1a83f9b1fb83e844c583d88e2b83d2331e
  | 5, 30 => 0x8d4080148d36798a8d2079598d1d6a448d145fd88d0870448d0462f78ce439618cdc74218ccf2e748cc7279f8ca8a22f8c916ee88c704ece8c6da23a8c4ef05c8c458c6e8c3ac1908c20deca8c204af78bdfaaae8bc2aaaf8b96679a8b9160f08b87a0708b5a9a968b3cb6238b3c691b8b3bde3c8b30ed518b29e6a18b2728038b080f158aeba23c8ab5fa988a8ff5e78a7d0e2e8a7283ad8a5b6b218a2b2bef8a2244de8a1f815c8a13c68d8a0758c68a06734c89ef6c3d89d7749989c1602e8969fd4189664839894be65a8948aded8941814f893e93d2891b8df5890a00ee88f5dfe488d7227488c3a3c188ae478d88a6a83888a4ea62889cfc5f886ae202
  | 5, 31 => 0x9244440a922c29a2921508ec9213086092066a2691ef944f91d36a8591aa1d6991a87986918f3d719188e79d91830734917fa55d917dcc149157efdb912f5fb4912b7a7f91225ceb9102f08d90dfbee2908057d1906f88ca906c78a79044258190349e22902cbf279017a7a98ff333678fcfa0178fc680178fc47f968fb8a5318f9fdaf08f9b0fa48f79ceb48f63cd108f4e05318f32e4b18eeb23328ed6651b8ed48dfe8ed1055e8ebcd1988eb5f6208eb5ba088eaf458a8e9c42f18e836d768e5c098d8e4ed2078e3ee3798e34a6b78e32deb08e2657928dfcef4a8de9c5898de8b72f8dc30b238db85d488d9620508d8c20608d6a01798d6365738d6126fc
  | 5, 32 => 0x96bd62e796bb46cf96af789096ae52be96a593f9969da5799694a574967bfe79966bc993964df08e963308e296136b0295e872b795b52b54959bfe35959a818e959671f5959314aa95888863955112f49550688d954af198953c9d21951f4574951ba7dd9510be7d950ffe5394d3edb694a8def294a550db949251e39492179f948bb3269483f5e2947de043945c09c9945b10569456650e9429041993f950e893d3191393c8def993a12a83939754969389fce193821caf934a4a2493241c5d932291dc9312636292f5430492f2c0da92d4e31d92c8b6ee92c69a0892c5b53892a4598592a3966f92a3155292a224c19279d000927871ae9263aa9e9254a59c
  | 5, 33 => 0x9bbfdd079b969eaf9b8ea56e9b8ce6df9b837a2c9b7545b49b55054c9b50fd3e9b4e79619b27a24b9b075c019af8c9609af8c74a9ad3d3f09ad019aa9ac4b7539abfab3d9aa60ac69a9dcc6d9a9a456a9a7be2e39a4d81499a3750e19a2c30d99a1e27519a07bbfb99ee94fa99e39e5a99c2d391999dd0f9999b2bf9999b0ce1994c5c88993ef8889927939a99175f45991212f59904915298e485b298e2fcaa98d2b6ae98bd6a3d989eb09b989dcaf0988b06499855bf069820d1ed98165a4c97d7c6cd97bb58a697a8c63397a7f6309784d5929763265e97583f67974ae2a19742e603973ecdfc9727f3aa971855909717ad7b970a961c96f28fe296c55d5b
  | 5, 34 => 0xa011dc15a00562d29fb5143c9fb2b8739f164c5a9f0ec1c09f0b8dff9f0829c69eebb69c9ee97d399eb1fe949ea68d249e937bf89e8479aa9e6bb2fd9e65cd1d9e59cc389e563f159e3370b29e25153d9e02b1539df4ce6c9d9a99629d886abf9d8332d89d7337ff9d7253519d6a2fa99d5a94669d48f9179d3fd1689d3986809d332d369d32de799d2e32599d225dda9d1fc5b89d0597a49d044e739cf401429cf11eae9ced21d19ce8057d9ce309359ce13d639ccef0059cac562b9c9931799c8a35399c6b9c689c5d8d479c4e4af59c3f8cc49c33ac049c33a52f9c27cf4e9c15815d9c0a5a709bfa3d2d9bf3664b9bf0f8749bd121599bcaa5c29bca3d89
  | 5, 35 => 0xa5036200a4f91065a4f583d0a4e9ce45a4d88ac0a4d4f3c5a4d1db94a4b5b8b5a4acc7c6a47fff87a45f47f7a45df593a45c4b72a459ef3aa45363f5a41420bba3ff8233a3f977d7a3c9e62aa3bdc195a3b5af44a3b52248a38a160ca351d973a34ef36ba34654c8a33cdd63a321517aa30b4425a2e74df9a2d4f443a2d41f6ca2a01d89a2970dfaa277fe59a271ab6da26b6ee2a2648887a25951cca2481e71a23dead9a23b7d5ba23ad5dca2000fd9a1e2784da1d8fb74a1c46a8aa1bd9567a16a3c48a16518faa150534ea14cfdbda1473629a14424c6a102aa03a0fcb736a0f6aaf6a092326da0911443a08e6921a06aa8b2a05111f6a02cf021a01e36bd
  | 5, 36 => 0xa8dfb843a8dfa4a2a8dd3453a8ceefb0a8b1a5a6a868e4f8a8643dbfa8604e82a8493122a844f457a840a707a82c21a6a8276712a824705ea80384a1a7fbb323a7d55bcca7a5ea69a79e8751a793f651a792e6caa7728925a76fba8ca76858f1a7683958a7647c1da761d0a0a73deef5a7298645a7255d98a720772aa708ab1ba6e090e8a6d4d061a6d2cddfa6d1a5a2a6be9913a6bca493a6bb2be9a6ae1ed8a69bf8c3a6944c0ca68e8405a6853688a6796136a670efc8a6672c14a61d64fba5f497a9a5e37a29a5d80c4ba5c4bd58a5b7163fa5a6ee5ea5a6c238a59de106a59be8e7a5920737a54d58f9a53dff08a530f14ea52b27fda524a803a5191c0f
  | 5, 37 => 0xad08f045ad04dd38acf2fe9aacea43b8acc2d023acbfa512acb542eeacb06187aca4e33faca44006ac9009efac88a8c1ac86157bac7d8f78ac779041ac7740c2ac761d27ac5e8a9aac4331f5ac12019babd62629abce325dab9cdc25ab84d618ab82b9a1ab64072bab5451cfab4ad0e3ab31a5f9ab0f267fab0ce587aae203e2aad7be7faabfd236aab69507aaaf694daa99f7f8aa9775caaa9292a8aa8edc6faa79f9b3aa768fddaa66b66baa627cc3aa540e63aa50545faa4e5375aa455dbfaa2c6fdfa9ec79f9a9c3fdbaa9b7cf54a9b07ec4a9acd7cda9889907a97cbbfca96e2163a96c156aa967bd9ca9669715a958065aa94f8935a94b250ea9060c66
  | 5, 38 => 0xb2a0d5fab29fe51cb271cc74b2656145b25ccbffb2591028b2556ffdb24f3a0fb24d8a22b24a4defb247eb18b21d25deb1fdf8d9b1f87727b1d07e4bb1c70cc8b16a6155b1456cadb13a760db0d8e2d3b0ca6161b0c79a91b07fc28bb07e782eb07b9d9fb066211bb05d1a79b05ad757b048d9c3b02035c0b019b45cb015b6faafdcad64afc8488baf935016af79a65eaf6b11d0af47ab31af44986faf2f280baf29bf37af20c6c0af1b3dc6aeea8d1faeca3c13aec6f62aaea80621aea27e30ae9ce3d4ae906dbcae66db1fae5d6387ae42d004ae3c8900adda5fb3adbb6886adaaa8f3ad540ca6ad446a69ad441151ad322656ad319f57ad2cd2f5ad17c4fe
  | 5, 39 => 0xb7a98543b7895f86b7657225b745554db719f49db710c7e5b70b3d34b70a1b3cb6fd4c06b6fa4f3ab697be5cb68ccb52b652a767b63ed608b637c8dfb6237593b610aa8db5ff73fcb5f22a96b5e715a3b5e4c6c8b5cbb8e2b5add3c8b59e6e19b583154ab5404cf1b53f6633b52a23acb51e02f6b51ca72bb51c6a37b50da3dab5047496b4fdfa9eb4e06a7bb4df421bb4a64cbeb48a6c1bb47a27b5b475410db46ae387b461421fb411da63b3ec37efb3e9c2ecb3e72cf1b3d42aacb3c657f4b397d2a9b386f208b3814f7eb36c6256b36c5910b34bd4f8b336db3fb30a689db2f92421b2f5bac8b2ee7b82b2ecf149b2d2a213b2c3f2a1b2ae5092b2aaa5cc
  | 5, 40 => 0xbd5b86f1bd2b869fbd1c2740bd0e3dc4bcf43373bcefb467bcc6bcb8bcc6b283bcc56959bc71413dbc3fe0adbbea0569bbd3372dbb9fc69ebb9fba59bb970cadbb328ed1bb0fd67dbb0d8dcabb05ca57bb020613bae2a09ebabd5ecaba97506aba949736ba939403ba8c8cabba66661bba65f636ba459439ba20ba54ba085d12ba023db9ba005bafba004620b9f4d5e6b9f0fa39b9cfe737b9a91d56b9a6634eb998b268b978dcf2b96f3860b964c577b964be12b9516b79b94406d0b936d7b8b8f3d46ab8d884feb8c76bacb8a460d8b8827ee3b8669c7eb8531368b82dcecab82d7655b82d355fb8288645b8249ae2b8048cb7b7bdc9bcb7bbcfe7b7b5b1e3
  | 5, 41 => 0xc17af3a8c16c9168c169adb4c152cb6bc148b403c13912adc11eff67c11eecffc10b2f1cc108dbccc0f16548c0ec3be4c0a19c79c09ab1afc08d4fe4c0869cdbc0852bb0c078780bc067503ec0665b75c064393ec05a7e3ec046c369c03758fcbfe45a00bfcf212bbfaa4221bf8b826cbf8b7c9dbf87951fbf8177e0bf729261bf658569bf5a1e78bf50f661bf153590bf093386bf075a5bbef42207beedf9d7bee9be7dbee0e2debed30346becbf337beb9399fbe95a782be8dd1e2be89cb16be8057ecbe7e5721be710b4bbe5c0a3cbe3ea3e5be331139be30add6be0cbb8dbe089e65bdeb102ebddf8238bdc90f0abdbe7cf0bdb85bfabda409f8bd8bf7b4
  | 5, 42 => 0xc5c17670c5b1312ec5b12fffc5ad2027c5947857c58be311c5865e20c57ea244c56aee1dc55867c1c54fa5e7c53246fbc52aa2b8c50a1901c4d93e9ac4c56765c4bbea7ec4b29d55c4ae6810c4a8601ec4a779dec4a73976c49d8165c4818f4ac47f45cec4653a8dc401ac9ac3f85a07c3b87444c3ae9a47c38fe0e8c34a4153c3451219c31e614ac30d627fc2fa67d1c2fa3d79c2e84200c2d99a5cc2c1c994c2aca961c29c06cac29a9922c2958d35c2934a2bc2742049c270d533c2695549c25eafd0c25d23e2c2502e00c23e1978c238c05bc233af1ec21bdd5ec2136c06c211eaf1c1fbf1efc1f0702dc1d64b17c1ca624ac1c5c2bbc1a8f6bec180ac43
  | 5, 43 => 0xca98e87dca7207bcca657b0eca38fbb7ca024beec9e55b79c9e4572ec9dd9034c9d38052c9cee713c9c87de3c9bc033dc9b4d016c9669fccc9440d66c90dcbbec90da5afc8e90755c8ddb16ac8b5535fc8b4c4f2c8af8f39c8a530efc89c9e62c87b444fc878d568c867f9f4c8373c45c80b44a8c7cb3e7ac7ab68b9c7a3868bc77ff12dc74ff304c743f89dc742a1dbc7288c85c6fbe3c1c6fb525cc6f5b30ac6f2fe4fc6e71ab2c6d8ffa8c6c2c2fcc6aa44dbc69fadedc69e067ac68d4293c6772191c663f6a1c65ff9fdc654ff51c650cc6cc63f1f25c6319e27c62f893ac62dfbdec61e3e0cc61e2855c6087763c6057a28c5e65db0c5e3f4dcc5d07f0a
  | 5, 44 => 0xcef83aeaceefc8ccceef3cf2cedddd92ced930f5cec8bd2aceb95a46cea3159dce99504fce8e22a6ce7fe276ce7fd920ce4fd5c4ce4b295dce38cc9bce2ae14bce160714ce07f343cdff5514cde449e0cddf7d4ccddb6ce5cdd90d80cdd09680cdbc7caccdba49f8cdb4edcdcdabb541cd7ed777cd72378bcd70c8c7cd6acaffcd67096bcd58d7d1cd1861fecd121196cd0e5f5eccfd7726ccf0aa2dccbce49dcca7f404cc80fb5fcc6c64dfcc52470bcc4e728ccc3a8847cc308737cc1c90dacbf1e67fcbce3fc2cbcaa1f1cb837c87cb755193cb6b5f73cb69b4d6cb5ef74bcb4ee0d4cb373852cb1e4e13cb0c4174cb081734cafac694cac40d91caad9140
  | 5, 45 => 0xd276a1ffd2643e8dd256f967d24faa70d221aa2ad21f72b8d212ea30d2067699d1fbd755d1e948d8d1d83da3d1a6d1d5d169225bd146caf3d145d174d1385f0cd12d5ba9d124c260d1245803d11b2402d10b3e8ed108489cd0f62d02d0e7730cd0d1d730d0c29013d0bd7e07d0b7f082d0b51b70d0b2b053d074e6c8d0647d7fd062be64d060fea6d060034dd050f47fd030e090d0264177d0197c0bcff6d898cfdc5331cfb988e9cfa05c8dcf9acf8acf7b8df5cf7a1732cf735a2ecf722372cf6724e5cf5f2348cf5961f0cf3803f8cf335427cf2e28cacf2b5f16cf2a3034cf1e6259cf14a0edcf13216ecf113cb8cf09a24bcf005cf6cefb6d17cef8676f
  | 5, 46 => 0xd6de5cd1d6dd5d27d6d84f93d6d7b471d6c9badcd6beb8a3d6adad60d69354a2d68d4fe0d67c818ad65a951ad65a66bfd63ea2f5d5ca85a6d5be6650d5b7217ed5a38029d5a116ccd5979bf9d59325b3d5918d82d57bf64dd571015cd5709a5ed56d0b16d566e010d55554abd5538044d53dbbf6d52502b9d5242488d50fec1ad4e55d80d4e341f9d4da410ed4d9c627d4d3a321d4a4d174d47f517fd477e810d460012cd426d5a6d3eb39afd3bf0068d3b59bc4d3b44a8fd3ade6a6d3ad8881d39d4fa9d34ea228d33b504cd3273c0fd31bfd29d30b3544d3093625d3020b92d2d38acbd2c215cfd2bcb0fdd2bb0f93d2b2f7c6d292002ad285e180d2774cc9
  | 5, 47 => 0xdc898511dc87eb59dc8047bedc6cf849dc3d0866dc0f951fdbf547b4dbf53f62dbecf4aadbd5c416dbc32860dbb615f0dba3a6e4db92723fdb90224adb7f6b82db76addddb6b01cbdb69768fdb5890badb4a17dddb47bb62db3d360ddb28663cdaf394fedaf011dcdae3e81bdaae043fda8258e4da5f16dcda4cc8ebda082a83d9d16b67d9c2248dd9aaa147d98b9c1dd986b29cd983557ad97e6389d97b7edad96c1598d9622ef5d94be76fd93abed7d905123ed904bbd9d900c100d8eddaced8d646f9d8bc55a4d8889daed83535add825dc88d81507acd8071c7fd7fe7683d7e6deabd7dd100fd7bb759fd7717145d7452935d72cb638d725f8ded71c6da6
  | 5, 48 => 0xe1813c01e16eee10e15a6fe7e13a5968e12de3dae1265ddae11ab450e0d0210fe0c8fadbe0858ccce0804df0e070318fe05bb9d2e033e01fe0291cb7e0184fa7e00ebb96e0035a99dffd813bdffabdb8dff094efdfdfc0ecdfdb32f3dfd7654bdfbf2c86dfbeb4a6dfbc7352df892224df87a9a9df79354adf75be1adf4a3f4ddf333fa3df290537df10025edefd6dfadef7fe2cdedc72e5dedac29ede95913ade8484e5de750c92de60c9ccde36df9fde0d9b34de094b75ddff783bdde74190dddce2f1ddd24e4eddc4e7d2ddba4e0fddac273fdd9a0e4ddd98e300dd86a47fdd8467a2dd45ea0bdd37085fdd33fa20dcce71dbdcc58f64dcbac8b8dca7d3ec
  | 5, 49 => 0xe5e9c936e5d6b0d3e5a8a8bfe57620aae56c2ee5e569d04de5667689e55e26c3e54416f7e53a5cb6e51dc24fe4ff5020e4ecc498e4e62031e4da76a7e4c7a07ae4c43297e4bb72bfe4b79302e4ae27e5e4ab5874e49c945ce4890766e4465509e44155a2e43e9c6ee43334d3e4312bcee4279baae3e6b15fe3e52326e3db14e9e3d44092e3cf7a8ce3c16409e3b64d0de3a97095e39d0fb1e34e8072e33b5191e33857ece32020dbe31d2a94e2f3e328e2efb178e2d2172ce2b38a44e2b232fbe29e665de28290dae27a5212e27727e4e258a68be256c6e2e243c8d1e22273c2e1f6a1f6e1e089a4e1de0a6fe1cbf484e1c1dd17e1bfc6e7e1a6b432e19a220a
  | 5, 50 => 0xea744047ea60353dea5bf031ea40e809ea365366ea2624ecea2581b3ea11b6d6ea0bed91e9f8d1eee9f75ed4e9ec3c35e9d37dcde9c736e2e9a8752be9a06a4de99f57dde94c08c6e90e0a04e8f38e9ce8eac64ee8e38d77e8d9a4e0e8d13f86e8ceb77ee8cc3417e893c3b5e8765265e8705d6fe85df73de852e82ae8479acde83f032ce837d6b4e826fd8de80c4177e7fcc450e7f1bc22e7e954b1e7dbec05e7d17043e7cf9522e7b0e895e7aaa29ee7a21964e77d1eeae77383e6e76d76d4e7699a5be74080b1e7232024e715899fe6cc66bbe6aa5323e69c18fee691d983e68a0208e6539c41e61868e2e5f6a6c7e5f4e518e5edbb70e5eb1b4fe5ea26a5
  | 5, 51 => 0xefd6b1aaefc3debfefa1b748ef7cb43bef71dbf6ef6200a8ef554e36ef510ac5ef484e75ef07ced1eeeaf017eec6ae5aeebbb7baeeb0c368eea4d187ee6c4604ee6addb4ee4a1c26ee41f1f7ee3a3e14edcab589edc07bc1edba791aedafb552eda6c995ed994718ed57b3baed32902bed1491c3ed11b20decec537decdb3385ecc8ecdeecb9c4d8ecb069b8eca27ba1ec9b2caaec7c801dec79c6e9ec79bf83ec3614bcec2c8b7cebe88501ebbd7f77ebb37954ebb080a6eb93716beb5c0344eb5ba160eb4df68aeb4dec92eb474bebeb3cc5a3eb34fd96eb12e88eeaf7c366ead94ad0ead0b679eab827a5eab560beeab2a78aeab0ce5feaa5a995ea824352
  | 5, 52 => 0xf49cdf7df486fab2f44b5d04f43cd9ccf436d19af4241dd8f3ff6f7bf3ec6a6df3eaed24f3dfe145f3dea3fcf3c7bc34f3c017b5f3b43782f39f29dbf3947d38f39237faf36a96ccf35ded76f323683ef312080ef310cd1cf3027f1cf2f7f663f2b7a159f2aaa4f2f2a0c884f2a0a869f28c1349f280b7e7f2806114f26bf750f25e923cf226f37df21b682df216b21bf1eeb191f1e242adf1be7a69f1a70ffef1a3a09ef19b262df190f660f16e8c0ef16d799cf146388df122bb23f1204d09f11b87f5f1177611f115257af0ed9abdf0e965a8f0ceee30f0cd16a5f0c31e7ff0aff9fcf0ac9d45f0a5e8f9f07b1891f07a65cef079613ef02be779f00dd594
  | 5, 53 => 0xf962dbb9f95ccfb7f950fbebf92644d8f907b992f8c33ebaf8ba5479f88ecf77f877e74af871c78cf86ac163f85d7d65f858dde4f8537b87f8480136f84503bdf833a2abf832c3caf8329fe4f7e2d89df7d2de9af795a2c0f7953942f7794ad2f776b6fff7761793f75149d9f72b62ddf728935cf719f415f714d377f7099a32f6de815cf6c5487df6c43a55f6b7c1f3f6b0ec4bf6adda35f6ab52e7f694ec5ff672a786f66b2fcef648ad59f646624df639d4a7f626247cf622259ff5e2c87bf5e03d25f5ba9ec7f5aa813bf5966b72f587bf3ff57b9184f549262bf52efedcf51e0f2ff51d0360f516501ef516172ff511eb5ff4fced25f4cddb1ef4ab4a65
  | 5, 54 => 0xfde891ebfde73eb7fde5eda8fde07385fddb3448fdb8bf6efdae340efda70da4fd960c70fd884e4ffd6f0158fd6f00c5fd266512fd25b566fd183909fcead782fce1b2b4fcd92425fcd80c1bfcc27252fcb09663fcad1b60fc611a83fc53d03cfc460a21fc3f1bdcfc314e5afc298ca9fc125e8dfbfed867fbf0cf8ffbeb2e38fbc2ebc7fbbdd513fb9f9ed7fb8b247cfb7e4db2fb78466afb684156fb3569bbfb1129acfb0d3961fb05953dfb030899faf19e13faea19e4fadd04dffada1aeeface5d3bfabd8547faba8b57fab20dbefaad342dfaa13ce5fa70f614fa659812fa5d15e9f9e927c3f9e1e7f6f9e1241af9a735daf9a52a10f98e4c48f96b4716
  | 5, 55 => 0xffb17dbcff9becacff7c5473ff674d79ff3c9b1cff16da54ff13eeafff0cc754fef0a6a0feedd315fee7c12efee6b08bfec04813feb4833cfeaaeb99fe2576d7fe0668b9
  | 6, 0 => 0x60436d105d26aa405c6e32b05aecbfd05acbd1a057da3d6055bcc4a05531940053f5c97052b1be10520c3ea04e49bae04d31a9f04d0cb6304cbcc1504bb174904baf72e049be801047ee924047e22ca04733e91046d0893046738c0046127be045a308104432972043100e003e2120203dd4a6e03bcf66903b4ad6e039fa38f0367d6220312de4d0303b46d02f5da8902e7656a02d5cd5102c037be0293b00302814c23027da28c027204ea026ec34d0242fa37021ea6bb0217241001ccad7d01c391d801ba33ad01a12aed018eab51016b598a0133204e0114372800fd7ead00bf204c009a64cc00923f3000852c790061b90b00595ec800548cd900445db9
  | 6, 1 => 0xbfc36bb0bc1849f0babad100b761a200ac5cdda0abdbb890aab6d980aaa02ac0aa877700a8c16510a5f52820a56ffb00a4e610d0a48dec30a344a370a235d4c0a15dd1709fa66ce09f3982509f316da09d092e909b376f6099dba3a094e704309362576093442da08e3022908d72aab08d61be708c5a1ac08af3b2408a26030089e4a38088863ec08869be508812412087a14c7083c746408312885081d8ba107e9dd8507d80d1107b722a807b4e43107b0ba3707add5b207a834b9079920880774f09e0774368e07681d0d0758202c073def5c07309ee3071ae4d406fc5f6406e52c1d06e3411b06c5ecff0698f8ff0655161b064a0f0c063e6c9d061667e4
  | 6, 2 => 0x122b840211e6315311a5bedb11a47cd81196a33811819c3e116b6ab011464d1711191a90110af565110821da11020ff310cfbbae10ced20110bc116810ad181e10a1adc310874549106b4df3105a0a18100cffa60ff6276c0ff5830d0fe6d1df0f920e0c0f905a560f894f8a0f759a340f72e1000f6f65120f6cfb480f5c83ad0f5147530f4d197f0f4455c90f294aa90ed7b3170ea0b1ca0e7a956a0e37a4030db9ed9c0d9e84a60d8cf2ed0d88f5da0d7d48690d723bd80d467e0f0d2850940d055b520cf753a40cf6d2870cd4da1c0cd3f0900cc782f20ca862d10c98013f0c8b44d90c7fe6d70c66c5950c5dc5260c432a990c15a7250c10bab30c00a616
  | 6, 3 => 0x17580ba81747be771744ad121734fa98173150e3172873bb171cca3116e9b1d516de6daf16b4268816b14a7c168769391687626416824d44164723801628d30515e262a315c902e915b63f0b15a4ba73157b5f8015449545152cbc51152ac27915187488150374ce14f189a214e8910214a56102148b0e1614882c5a147e0e28146b6463143a830f1438f580141690c61411daca140d982313fa73a013d8fc2f13c8084713b72c8913b5456413b32d9413af927c13ab0eaf139869c3138a97f213801869135c2c831336b9df132e7f15130abf7312f5be6412f1882512ee034e12cf3e9212befda312ab33c112740f19126a05ce126367d01257392f125119df
  | 6, 4 => 0x1f0bbbe41f0782b61f0084fb1ece0ae61e8445b51e7868461e533f681dce7f4c1dbef1371d9952481d5beb521cde3de41cc568a21c8f3a901c7eafa71c7070cd1c5df6201c2532c11befc5371be2cc301bc349621ba410831b97e1fb1b5667381b3c93fe1b0eb5491b0724231a80ad561a65994a1a35926c1a28ec1d1a08d17119f6e2e5199013b1198887e0196e34ec19627ef5195be6fb1928a8ac1902424618ea84d018dbd42c18d836df18d42d0d18a9832c189f626e189a81831896f92918829289185abc6c18488ba1183d84571826bf6a1816a396180b25bc17ee812217bdecde17a8ca1317a605c217955441178d43b517869bae17761b0f177382ed
  | 6, 5 => 0x24cdb6e824b639f824a4119424991af42484549324559c4c244ab6b72440cb882440372e2431ebba242aeeda241e962e24043bf92400a4772400950223ddaf3523d5f70523abc38f23a3466a2359c99b232e13522322ace523093e5b230562db230159f422c0397d22b7faf422a7c69e229cee572294643c228772da2284b42e225741d62241bb012239bbff2226661321b839522191ac2a215c6850215a690e214a220e211256482107707b20f33e0220d8f3bd20cd1e6b20c4acfd2095d9f52085481320712230206978632040e220202a7dd6201c2a5b1ffa7f6d1ff19e3b1fd4c20e1fd429181fd0ec7a1fc7bcdf1f7f1f2f1f59c37c1f4309731f2c47f5
  | 6, 6 => 0x2a61027f2a4d72e52a46844a2a306a9929db72c429bdd69f297dd36b2977f87029702d54296efafb2961989d295ed1442948cafd2939f644291f8c20291df948291b49b728fb135428e6de2f28e42af128a61b7f289d24ca285f91a7284c9ef3284920fb2835ab29282719272804e8d727f4292627e0b35427d80b2f27d4781427d1dc0127c8caa327a7c9db2799edc22780a9982773d2ce276efb6b276829442762ed97275cad7a271f72ca271309e127041ebc26ef256126dd4be826cafdf726b2966f26b247cf266759f9264c28502629e35e260f66a025b7c4602585632e2561c5512560a2bc255320a62552b1f02535c11724e725e024e1165c24d94c68
  | 6, 7 => 0x32096f1831b92f5a317cd31d314e0c6f313529cb30eb239a30e0888730c3d0c030b8104830af4a0e309d8c9a308b8614306ccd3b30648b4d305ed5db30533131303ad2d8301f7617300d54f6300a9bc22ffd42652ff75df32fd6d27f2fca7e422fc327aa2f940a262f82b2512f7064602f5e1d2a2f2816c72f1f81812ecde4ea2ec3c7592e6597982e17641b2dff2aae2de7ce2a2dc01f8b2db512e72da49e212d8a98742d732e9c2d6d7b2b2d4977fd2cf8011a2cf4932f2cc589a92caccd5d2cac1f9e2ca2eaf52c9ba84d2c51b60e2c4c345c2c4367d22c243b802c237bcb2bfcb2c32bced40e2bc1fd0c2b41bd6e2b1b57c62ac3c4bf2aa4cb952a73d603
  | 6, 8 => 0x373ba549373033133728abb8372489893720e527371a6fb83719268e36c577e336c4fe7236af5e3236aa896236a9785a368f6228368701d13661b4e7365320303626f462361fcb2c3602bc8335f3778e35bd106235bd090835b23328359e7fb935839138357b30333536dfa8352825723515c8ea35098afd34eb0d9f34e8546b34e7513834e049e034b1ecda349ea9733499516e349615ca3480f4ca345fc3093455faee345418e43440b4d83423a46c33ff0f6b33cc2e5c33bd04bc33b882ac33b87b4733a528ae3392574a338b4eda3347919f333435f93330961a32f7bbc832da12e732b02d6832851b123281e1ee32818bff32486364321a65633213c9d4
  | 6, 9 => 0x3c2f65123c125e1b3c03471f3bd469783bceb0dd3ba398603b95a4483b72aa343b6144413b5c99013b45227d3b430d6e3b3ec03c3b33f4c83b2ba1763b27cc713b0159673aedc9cd3ae400ff3ada5a103ada2d053ad8e8e53ad24d4d3ab4fa9d3a98d1f83a9657b43a8b16313a7b117c3a50d5663a3817353a195c503a18a15939fa15093997d3093968f2c53941b70c393d7bb239380d45392b13373926c07b391fb06c39188076390cf6d4390a7bfb38e883dd38dbec6538d8713238d2145638c4c88038afc77138962ee2388aa81738846b0b38627bc43856494938123a2537f7c72d37c87fd937b0896b37af442637a9b5a3379d1399376b0318374605a6
  | 6, 10 => 0x42417b57423bfca1420284d141f743c041df1ed041ba302141ac737b419fac92419bf41c41965f10418285a8416036e7415e8c1b414fa0f64149703f411680314109457040faa92140cadec6409c923d4083466f4071fb41403fe0e44004ed343fe8358c3fdfa0463fb329923fac24f63fa376a63fa3631c3f8848763f86de873f8604303f7e5fed3f4d67393f19249a3f065a8a3f0316b93efc1d533efaf6ab3ed303033ed038c33ec756fd3e9958fc3e80279e3e5569cf3e4c173c3dde05553d721e7f3d5005663d3d3c5a3d1586c93d114aa93ce707603cd2a2783cc7dd7e3cb0e1173c91d6ad3c8c7d903c876c533c6f9a933c65a8263c4d7bba3c442d62
  | 6, 11 => 0x47f5d45b47f051d847afa6a0479b7ef94791aa8b4786c3134765cecb4744676246ff14bb46fbb13946e7d7e646db297646c2db4846c0221446a60440468e457c4684446c46704e0f466b2a3f465cff98461e5f2645d5e7af45bc6f4b45b2b48045b0f900458af58745777a7445720b48455adffe45570d31453f005b4531fbe44517cac6450b786c4508bf3844eca5b244c5c4f144b93843447da11144770fb54452760f444d97eb444b6d9f4428a93c441a3aac440fc07244088d4b43e9f6b143cb50b943ba5d014397ca9b4385787e4366cbf1436188f343468f3e4310e0244308822742d45aed42cf018442a9a937428af97a4281b01c425f01dd42503d57
  | 6, 12 => 0x4ca367a54c732fed4c6c92c44c6716814c65dd584c645d4d4c5b16214c561dab4c2bfad84c26e8394c21f3774bea8ee84bbcdf904ba936b94b9ddddb4b998ea94b5efbc34b5c05d14b3b30414b3aa84a4b164d484b0f52fa4b0badb74ac8a3fd4ab8ff9c4ab3c0824a849dc54a55323d4a48c49f4a418cf94a3e7c2b4a36f47a4a3320ca4a3010664a1127c849e3b7b649db690849da237149b2e07d498bc12d497f1c4b49765f1d49721f8e495de67f495d5f804952caf6494f2a4c494c24a4494386014942fa274942c64c490d177b48d39fab48b5c11c48aeacfc48a4e42248a392f948a0c5ae48889e9e48872bdb48531c63484177894838071548333a81
  | 6, 13 => 0x51e895d351d0b8c151b7bb3551ad0797517fcfb85171764351702adb515045fe51311a5c512e1fd2511275d850fd4a2d50e711d750dd6e3050dae46250c6262450b9849450b7096650b19d0350a13591508cae54508c012050770011506f44fb5060052b502c756e501f7f03500cf88b4feb592e4fe54ab74fcfb3824f9057884f7dc5154f7d94a54f550d374f36d84c4f289cd04ef88ea94ecba5454e9ce1524e7a92db4e7637594e6dd4644e6987574e5013ae4e3d53154e1d95e44e0886f64e0807c44dddd9844da25f5d4d99e5c84d77d0f24d6fba5e4d5cf35a4d52f1354d3756f34d2733014cf396124cee3cf54ce5bd5f4cce5b2c4caa664e4ca5ecc7
  | 6, 14 => 0x5846e1d85830a02658260b8357da61b457a626c757a568c8579e065d5787b7555756cb6157222f10571e24b25711555e56c0b57e569fb9ca566b5a75566352545659170a5641190b5640b1df563eff6756341d3b562ecb1a56278a845616e59555f7641955c3422b55bebf0055a26c445566a7ed554752335527476f54fd661354f553c254c9002454aae7f55485f946544597435407deb753fe5e7c53e989e553e5098153e3554353df595253d6ad5053cf3c0f539fa4a4539492105358790e5357da625341cee1533f15ad532a042e531012d952fd39e552dc5ae352926e85528e6dc6528d3b285268c4e15230cd44522fc098520f32d451ff4fd551f3f198
  | 6, 15 => 0x5f5ffbb65f39dd665f067e535ee840655edda9fd5edcc49b5ec8a5bb5e9df8495e88b2285e84e9035e2c6f0c5e2337c15e020b405dfa37955df0cce65de740645dad136b5d8c15215d70e7c95d6874605d522e275d05f0305d0060dc5cdb05295cce0f475cac63c05caa84175c8cfd915c4a5f2b5c4694ca5c41a60d5c3446d95c1e5c635b8e169d5b7a1b0f5b4cb55f5b3e053a5ae2e8095a9c897d5a91cfcb5a89ad9c5a879d545a6c0cdc5a6278cb5a4e7aed5a4452245a2b22805a18d9615a12e9bb5a1030875a0b426159d260c159d1e4ce59b64a8c59a8d4c9596a896e59643bb5595764eb5930301a592e7fd35908226258ba8b1058b48701588a9cd4
  | 6, 16 => 0x65091df3650664bf65048b9464c7fd7c64afad666494a53e648a109b648560696479e22164793ee8644c8f23644b1c09643213496430689464245c61641af4176415dbb9640fac4563e89ba663e43f9563c408aa62f0665c62bf6e9a628b93e9623d11e66238d62c6235a0486223525761cbf86461c93f3061bd5790619fd7db61943de66186e81961667d0c614e811061434cdd61371ed6612d053c612023f061118537610b7ca660efd63360ad4f7360775b08606da953606c26176048a24d60470a1c603ed884603de3da603d866b601b9ff05ffc65f45fc9dddf5fc8f3b85fc2fcae5fbd8d825fa52f625f97d42c5f8adc825f7c2d7e5f68f5335f61b769
  | 6, 17 => 0x6c6da4dc6bc249436bc136d16bbc2bd36b8654356b7678586b5b060f6b564e606b53a5e36b48cc676b4157f26b2de1b56b20d3da6b005a7a6af470496aced5c66ace23036acd1e736a7fa4ae6a792b2e6a7500c86a56a1746a3d26436a2a6edf69fbbb8869e9088869e83cd569b5bddd699c0baa6980867e695b8c0669393936691a6b8f690f74ef68be9ae9689d4ffc688dfb4968880c9a68594e2c67d59e1067b1ac4667936bfb67684ef8675cb471673f184c673f01ab673c226a6721d3ea671caa13670426ed670137d066f16f0166eee9df66eb18dd66d46c5866cd7cb8665337e2661e667765e72ea065af5e95659082d865862a84655ecc89650e8ae8
  | 6, 18 => 0x721c9fe07217577772149e43720bdbad71c9d4c871946ee0718d7e8171805118716db14a716890ac71621a147160f6c37147561d714437427138f053711905b27106013770fdcaf470cde57c70b800b170b106e2709c6a8e70946dac707451b470577dc57046fed9703c6a367028124a701bf323701b9c176fc69d186f9ea4296f9e78826f9b9ccb6f8553fd6f1ac8666ef09cb26ef003426eeecc436eb167136ea4a0aa6e9f1a396e9a9fc06e7645606e5eed2f6e4d6a536e45126d6e3261316e13d4ea6de017886dc1ea8d6dbe54016da8bfbc6da0b7c46d9b23ee6d7c09c26d65c5436d4bbfef6d4bb3986d2ca47e6d044d866ccbec276cac1e906c7b1518
  | 6, 19 => 0x799ac19d797df5a07974af28796a97897941904a78ec987578de9c9a78d1a9f478bdb82978ba86b578988f4b78625459783c4f20783afbec782f7d20782ef17d77facad977e9c9a577948b1d7774c3407760e07677356fe9771fcb6b771914b67704539876f272fe76eb915676d9c46876d48a7376bebd5f76b4d7b876a779227669c58a765a14ab764814e57616a8fc761697fc760c3b5975dee1b175d20ae775c865287560f69674f106e774dd520574c4b34974a2cd8b7454ccf3743c005474309fdf73e2f69473bf044b73b698ee739dc23e737a020d7320645572e28cac72d1f53d72c5f25e72ac9b1972a738bc72870fc8726c4f4c7269961872269bcf
  | 6, 20 => 0x7faa4ec37fa03d5c7f60607d7f54f00f7f4447d67f3d92ec7efd8b677ef256667e8887a87e8606b07e7f43bd7e706f047e6dcb917e51c2777e34f8df7e29363d7e0d49a07e09ca987dda790a7dc649b67dbc55437d9f3f017d9d659c7d8630107d63b3bc7d4ab2be7d1aea477d098a237d0820347ccea8e67cca51257c9f12ea7c9c91b97c8d245e7c8aa3187c8458667c73f7037c7263f07c4982a17c4672fa7bf5f67c7beeb3d47bccf2ab7ba9660d7b6da11b7b4bb98d7b2e6d4f7b29b7677acf3c5b7ac520127aad7d897a928c567a85b5c97a7cab2a7a3fcf507a36ee1e7a33aeb27a1e2c117a1301b979e86ae879daee8b79bb0aae79ba4e52799fd795
  | 6, 21 => 0x862625cf860dcb7d85dcf22585c2117285b8ee5e85a95e2385a5956285a56446858f48da858b41c28577160885509d8d8547366d854087e7852dd6b3851e17508517aea085159c8a8512ec3884f2de9c84e74c6584e449e584e1ce2584ceb64784a3ecf584976490847f17fe8455fa418445ea8e843e19268423716e8404f86183ef70b283e9215183b9d3d883b44ade83a33ea483879a1f837abcb283635fe48362ab708357295c833db0f8832a7b2382e8406482e1405682dd161682b42e57829a9d2682704071820270fc81d3b7bc81d0fe8881ced99881b28f1681ad79278170c179814b927e813fc9b581105d0b80e3532b80dbbadc805ef4fc7fcd4579
  | 6, 22 => 0x8b7d1fa88b3f7c598b1967b68b0819d28b0333998afc3af18af1fcc48af07a038ae1350e8aa889ad8a9881148a732a6f8a71e1dd8a67755d8a635f788a5ae0628a53ff8b8a3299e589e71f0589db757b89d0d63789b942fb89b5b44389649762895e0f11894c90e98932cf4c892cac7289156ecf8909173c88f76ad888f5dfe488ece2b188d0f135887a50908872bbf3883884a18834e2058806efcb87fda2d587ee76a587dfea3087bfbdd88763f861874722548723d1f68715ba22870ad98c8708530986fb86bb86f7a0ca86efaff986e99fcf86dc2bb086d55bd886c82d3386ac92418694a7fa8673f0ae86698b6386579a6c8649433c863cabeb863713c9
  | 6, 23 => 0x92a3966f928efa69928da15f92867e26925d2333923dca799235fe76922c29a29210516892091b3891ef058691c7d6e99180f2239169d96c9157eefd91371390911e9f2490f8547990da1120906c444590608797905661049042b1fe9038c77190349e22901899b58fb102458f9422ec8f38fce28f27803a8efaf7c08ee7f7878ed187ab8ead4e758eacb3538e9d020b8e92f43c8e5b28768e3976a48e32deb08defb5128ddcc0108dc9a9e58d92b1de8d8c20608d4209f88d3bdef28d15b0388d1174988d0b58cd8cf62b778cbdc3038cba5c628cb814d18c6984d28c5450618c5073398c4ebefb8c3ac1908c3a12e78c1151c28bcd77718bbc86858b92d857
  | 6, 24 => 0x9836b0d59811cbf0980aef49979c4a759792c0e3976f6d9c97577c3f97453a269736afcb9718afed971855909709e24b9709620197083e8596ea952496e57d6296e5014096e1b7f696d8a69896d26cdc96ccfd0e96b4ea7696ae52be968d2e69967d3ba9965d16b8964ebcc0964442a89628fbc096213c9a961874e59615e6cf9613fab195cb848295812621955d80f395385e25951f480a951a155a950c074194f8674994de55a894c5e6eb949fd88b946d6a3e945e83f3945cea3b945546a0943acfc59407f26693da3ea593b1a57793a5819693a2c58f93816513936ee703936410f793458b879310975992fc5c8b92e528a092c8b6ee92bb9f8492b8e6fd
  | 6, 25 => 0x9d140c299d0c1e2f9cf0ca219ce13d639cd2107d9cb531829cafa1169caa44ac9c9c9f5c9c9bd24c9c9931799c9071a19c7a23489c21a78b9c1bf4279c1316859c046f249bf6732c9bd9867b9bd2ea6b9bce4adc9bba22089bb5f1e59bb098c89baddf949b8b4bef9b62fcb29b5bd0149b3e9c799b3e85189b35dcba9ae33ae59abe89829aa87b9e9a73653f9a63065f9a46b0089a18c7b39a0cafae99f174d999cb541399a0f366996e0d8a9960cde2995b3feb99520f699921c81b991d434a991737b598f9504f98e2a73598d8db8998d47b5898d2b6ae98d188ea98c5778198aa423c989df9bd9889449398845fea98554cd2984901e898472c0698453071
  | 6, 26 => 0xa2f793c1a2f26565a2e4315fa2b14eb9a2ae49b2a298f060a294da68a2815d89a2788a64a277ffc9a25dabc1a22a0ed2a20696e6a1e6b5b8a1e1794da1dece5ba1dc6587a1bef60ca17d740da17456bfa169fe37a1520830a127adeaa12107a8a11f5eeaa10ebb33a1067a29a0e308e6a0d3955fa090af43a071210aa059323ea0455c51a02ef0daa027e70c9ff804639fb0eae79facb8be9fa66f259f5a53979f41c9739f37b9099f22bf099f0829c69ee97d399ee2e6ca9ec2f0f49ea609869e8a9d939e6551d49e289b239e0392909deeeb009de91f6b9dc802019dc2ba529db8b4cd9dabafb59d83d5979d74e95b9d6193e29d56b7e09d26710f9d225dda
  | 6, 27 => 0xa82f8c61a805622da7fbb323a7e2d476a7d75508a7d2c7bca7b50a41a7b4d053a792d394a751b31da72a4d18a7228e9aa70cd1dea6e1af18a6b07c25a6a601eba69bf573a68ba347a6714abba64144e6a634b950a61d9fb8a61ae684a6022f73a5df66cfa5c8a1e2a5957aa3a55ff74ea5539c0ca52c324ba511ca87a5035383a4f91065a4e86502a4e67ed0a4e003fda4d6759fa4d421b6a4d3335ba4d1db94a4befc48a4bd6417a4ad0700a450719aa44183d8a409e314a3f83060a3f7300aa3f72d2da3e5e26fa3917487a390ea9aa388d5e4a3887836a3857f88a3782eaca36df558a36dd020a363f4d9a3538bdba3310226a3162dd0a309fc78a2f85f4b
  | 6, 28 => 0xadb0e8e4ada735a4ad6b6a54ad5cbe21ad509066ad47dec5ad131825ad03fdbeacf30e11ace6ea41acdc12ecacb4942facad0db5ac8e69a1ac7fd4eaac67d00eac60dc39ac4bdb2aac04bf29abe56bc5abe46482abd46e5dabb55ba6ab766a3fab31ae0aab2de577ab23ac23ab1ee017ab0dc95daafd4b6faae706f0aad7be7faad7b902aad77dfeaac60628aa920f1baa8ca03baa869351aa7ae9c7aa700dcbaa61122baa5e58f7aa46d923aa22042ca9e6ca4da9daa8dba9d91b02a9d0841ca9c598faa9b7418fa99d6e7ca98aed71a97d7523a9789f80a965f542a9591cc1a93c45b9a91d2e27a8e4e3a3a8dfa4a2a8de7676a884f8dea866ea7ba843f649
  | 6, 29 => 0xb396c3b5b3964122b38d7d06b386ebaab3749db9b34d4adfb342f2d4b310f9bbb30a689db2ebb13bb2d5472ab2d4e835b2bf18c6b2ab6308b2a7a690b2a0d5fab282330fb275f009b26b5b66b23214cbb220bc19b1e7ccafb1df60d9b1da7c07b1a8885ab1a2fe79b17c34bcb167589bb1613441b14db156b1273ce7b1265e7cb120b988b11f03ebb11d66fbb0d9f7e3b0983d9cb05f7cebb04dbf77b04ce62cb0472b16b01d0018b01a4b65afc8488bafb06e7daf847e6eaf6f6831af6347dcaf5b76a8af0e5007af097166af0061bfaefd57faaeeb5f21aeb3803eae85eb2dae82d917ae707ba3ae2fd022ae28ad8badf3c1d0adf103d0add42aeeadb610a2
  | 6, 30 => 0xb852d61cb84661bfb840882bb8387375b82d355fb815b87bb811d1e2b7cd6ff3b7c110fdb7b82fcbb771ce75b76d6481b74dc2a5b73c4c5bb7210338b71d92b7b710c7e5b6ff8aabb6ff2b55b6e75486b6caa295b6bab5bbb6b1820ab6a2ed53b6949ff5b689821eb65abc3fb6544357b64acf65b64ab678b641f566b619d0f8b5ec5110b5e997dcb5d8105ab5cffe09b5bdb018b5baec8ab5add3c8b58332f0b57b95f7b577f295b57389ecb571feb0b5694230b560a38db5463d8db52e3b1bb5200d9cb515cccab507c99cb4e91e91b4924d1eb45c297ab45b61e7b455cc20b4536618b43fee39b41b0903b4189b2db4064d3cb3d7e42cb3d3d749b397eaa9
  | 6, 31 => 0xbf060039bef5cbf9bed7e786beccd42bbecab04cbec3fae0beb3e095bea536f2be918f87be5cfc89be49ddc3bdf964febde039d4bd9f24ddbd971670bd8b41ffbd7e55f0bd4e3b5bbd43d9b2bd2b0ce8bd27344cbcf8ba44bcc38203bcb57549bcb446bdbca92b34bc9a7507bc71413dbc68a23abbd47ca5bbc67193bb7784acbb743942bb61eb51bb51268abb3d96f0bb0d8dcabae89f1bbacbf46bbab48352ba6441f3ba4b0c36ba3ebf23ba3c6840ba38be45ba1dd366b9efc813b9c7b4a7b9a50268b98cd7eab982a7b6b97c1f65b959cec1b93afeeeb9270940b916dca0b8d6f358b8ca38e6b8c56f90b8c2bc72b8a8b36bb861d8aab85f1f76b852f259
  | 6, 32 => 0xc46239ddc43ce5a6c42dd3eec3eacd10c3e7dfd3c3d8dc19c3bded98c390378ec368b061c34b599ec33901eac32ea7adc3242810c31ebad3c2ff5319c2ed8736c2d34b2cc2c1c994c29a1150c2742049c2502e00c25022eec243683fc23ca3b1c23c3fefc2215306c2087fdbc1f34190c1ee7510c1e29750c1c0e26bc1bf5ad3c1b32abfc19f0135c16a62fec15ee734c15b8c9cc14ef9e6c1440dfcc13b1585c1358c8bc13439c2c11f0ec9c10d04f1c10cc0d8c108dbccc0fbfe5fc0ea50fec0c8f13ac0bcccf5c0a7c2b7c0928a29c072d65cc056d7c5c0434ca6c015b74ebff64391bff1821ebfab7de6bf96d88cbf4ac3cebf49db77bf323448bf309a68
  | 6, 33 => 0xc9d7907fc9d000a8c9977949c992936fc9852b58c95e6514c954f3a0c9200c7cc90dbe8bc8d6f8fec89b4b79c86cf62cc82d8346c819c2c1c80192dcc7fc6b1ec79f823dc75e3ef5c751d8f2c74a8a68c736f5f0c727f29fc6fce11dc6ee4c66c6e6d228c6d8ffa8c6bfb260c6a3b4cbc685083ec6772191c63bb4bcc63a311ec635139dc629a159c6045e3cc5ee7971c5ee2a1fc5e69475c5b69696c5b623b2c5ad2027c5919ca0c58b9c97c56e6842c56aee1dc56623bdc5612bddc5526be3c53ef611c5347da4c526c18ac51bb641c5147399c5126e56c4d93e9ac4d2158bc4c7fda3c4c66c01c4bfba19c4bde8dfc4bbea7ec48c1b39c4875a5cc47cc868
  | 6, 34 => 0xd0c0b68ad0b66256d0a820a7d0a419dbd091d906d07b2fa7d0765901d060034dd03ce131d027a88ccfe35dcfcfbf0c26cf9622e1cf897d07cf8419a5cf51ae4ccf0a032ccee10148cec7d2dbcec2aa7acea3159dce9fe0d1ce99bbe6ce8ca652ce655ea7ce57d4e7ce44c411ce0760b4cdf94264cded85f2cdd04455cdc4232ecdba091ecd98cd19cd880b8bcd667597cd323f4ecd2a2542cd04746eccfa3371cce49603ccc9edabccc5c3b1cc949b6acc894008cc6ac3facc23f04ecc220a16cc0b48fecbb3012dcb795186cb71e0b6cb54da3acb3c8f61cb1e4e13cb0e5ca8cb039916caffe265caafe6d8caa4ff60ca915a1cca72449cca1b3742c9d9464b
  | 6, 35 => 0xd77243bfd74c95c0d72e3d87d706eaadd6e0943cd6b94162d6b7b3d3d6aaacabd6907f02d6762598d606ff42d58ec3cdd55f60ded54dfce5d53dbbf6d527b144d51d8c22d50290c5d4f2cd6cd4f0dde9d4e58d00d4e1a6d7d4d5f782d4d2b96fd4ad98f0d4a563d0d48b23f8d48aa3aed487ea7ad4362c23d41f0932d41640b4d403f2c3d3fdddf7d3f920afd3d5203dd3bf0068d3b96820d3adb231d3aa3d6dd3a550fbd3953c5ed3940c6dd386e02dd37fc7e1d33ea5f9d33516aad326c78fd31041b3d2e23ba8d2cbc6dbd2c89ea0d2a894f2d28cb8cfd2734984d26c9976d23ea0a3d1dd0660d16f64b3d126c343d121a920d0ce0fdcd0c6cd34d0c2a8b5
  | 6, 36 => 0xdd00ae04dce40f13dcbd1faddcba5b26dc9661eddc82e321dc795344dc75a138dc745239dc6a0e4fdc6299c2dc1c9ab3dc1c6504dbffaa3edbfea5f3dbfb7fe5dbd70eaedbac7eaedb754507db66703bdb28417fdb1cb871daea6d82dae45240dadcb92fdac1ba82dabc42aada9e4810da49503bda3c60ffd9fb9534d9ba5691d9b9bf88d9adebe9d99a3ff2d99317a2d98d88e1d9774fe6d94b1931d93dc881d929a69bd9225811d9163286d915a121d90d4d14d8dd11c1d8cb02c8d8b8553fd8a79158d8907d1fd884ffa8d87e4566d86fca0dd81fc8edd7f714b5d7f5209dd7edf949d7e298aad7e0e863d7cd094bd7bfed0ad7be621ed7bb82fad772b686
  | 6, 37 => 0xe1baab52e1a3858ee186ebf9e18173aae179720de1789a66e173b0b5e167241ce148778fe12b8b7de112b634e1122c47e10a1791e1057cb1e0f37fbae0e7c751e0df9ef6e085b358e08095d7e070cbe5e04d3d9fe03e3174e018c0dbdff9cc11dff94176dfa5bb28df99d838df87a9a9df825093df815830df528326df515b24df4037b9df380d88df2c605bdf1b8b1fdf128c11df1264a3defd6dfadeeb3fe4decde1d4dec9f56edea333fade9d915ade98575cde54d70cde3a4e69de36df9fde11c140de012456ddfdbd39ddf25e13ddc8a099ddc14308ddbf05c4dda4b4c8dd8c9d56dd85e276dd794610dd629d57dd41df57dd2e2bc0dd2ca7e3dd17ed5f
  | 6, 38 => 0xe874b584e86dda81e7d17043e78ae923e7780f9ee76c7736e7580abbe756c47be7493b15e73f517ee7313d16e715899fe70312e6e6edf1e6e6dbde15e69c18fee67a4ff1e676d602e65c6d88e64ee292e61dc4a0e5f6437fe5ea26a5e5d6d40ce5d6b0d3e5a89a34e5a1c59ce569d04de55e26c3e542f893e5364beee52f4bd3e52684f1e5081756e4f5831ae4db93dde4c90c0be4c692cee4bdc6d6e48f19b4e4741436e469f935e4656fc0e45f7968e43d55b7e420c55ee403979de3f28c68e3b9a0bde384e499e3837120e2f50467e2e138fbe2dbc9cfe2d0e31ce27a5212e2685ec2e222ab47e201647de1fb00e8e1f6a1f6e1d3d465e1cbf484e1bc770e
  | 6, 39 => 0xece1c100eccc3138ecc75e59ecb9c4d8ec79b50eec737da1ec6717b0ebebba2cebd345deebc3b7a8eb8cad88eb86645deb85dd5eeb84a928eb7c6373eb79d1a7eb771f68eb40b0e2eb0e7091eb0c1de4eb08fd6ceb073912eb03a44feb01e490eaf8edb0eaed9cc7eae9a723ead7c910eac208d9eab94202eab08d57eaa66e97eaa639b7eaa5d77aea9a6ca8ea8e86b7ea7cb0d2ea5d5499ea533667ea4788f6ea121dd4ea121422ea0fab4eea05b5a4e9fc5fabe9ebd8cde9d655a7e9cfc62ee9bd25ffe9ab9b7ce93154c2e912f540e8f7abece8e81e37e8deb856e8cf6b53e8ce1367e8cae6a3e8c7fc25e8c5c458e8b7ddd3e8a75559e8806a1ce87a737e
  | 6, 40 => 0xf1f581b8f1d24b0cf1d01e3bf1b86896f1a1c0e4f19b262df1898900f16f6fe4f16d0a3af1526ce7f14dcbacf130d948f10c8eb8f104c39cf0dc904ef0ce8c8cf0afdffff08ddf57f07cb656f07b1891f06da86cf0668c7df0239a3af01179e9eff92c48eff731b6efec9d13efda4607efbdb85fef997f1fef88fc6fef6d6d47ef5db01fef3c6023ef310f3aeefa6d2eeeeee75ceee8c0a0eead5f1eeea7a029eea4864aeea23a1eee9d3776ee6708b4ee5f943fee52c7feee496031ee2fe4abee01977eedd064b5edc07bc1edb08478edadec8eed9b8d12ed76315fed721d6aed58f299ed4c5aa8ed3ecb26ed397209ed36b8d5ed067922ecf121dbeceac7cc
  | 6, 41 => 0xf7787588f7726b52f76fe946f76f3e04f76bc395f7381114f729918bf717ec6df70af61bf6f4c56cf6e6c605f6de815cf6bf732bf6b992adf6b3b9f0f6ae1bfcf6983e5af697e208f67a8decf66315e9f64b7a93f63ea0a2f61207c3f604a4c9f5e3138ef5d8da3af5c38452f5bd0feef57610fcf570ab3ff546efbef52eebbbf523e2d8f5146b1ef50e31edf507c4e4f5021173f4ffd050f4ec65f1f4b93a18f4aad87bf4806d02f47c826af44c202ff43ff032f432c3b7f40ed16ef3cd10dbf3baa6dbf3947d38f3893cd5f3350315f33259cff325c453f2e349a0f2c77f3af2ab504df2a35392f28c1349f267249af24b0064f2357669f22c6a9df22742e1
  | 6, 42 => 0xfbb3e7c0fbb2b077fb9ee6b1fb9a3c74fb7960c7fb72ea8efb6abcd1fb694f39fb5a8b6dfb31ca17fb088cf1fafa9778faeb8e4bfae90643fae13a17fadd04dffabc4e1ffaa60768fa90a12afa67f3c3fa659812fa59dec8fa3737e0fa2cde07fa2873f6fa148990f9f11103f9e9e3e7f9d9a5a7f9d64440f9d62282f9c215e9f9b5ac6ef9b41db2f9976daff98d7407f9680323f967741ef955bab6f94dcd81f92fd864f92836adf91aca66f8fbc484f8f650fff8ac2848f897a316f88ecf77f87606b1f84ca690f842ab41f835c4fff7fcbea6f7f15bdbf7ea70b5f7e80d04f7df245af7c94681f7bd9291f7b7d649f7a6e3c5f78d6191f78297e8f77aeb9a
  | 6, 43 => 0xffca0417ffa294b3ff788327ff4cdef0ff1eebd2ff121508fef0a6a0feda9beefed4139dfed03b93febd98b4feb57b6ffeacdc83fe7b43befe6fc7f4fe5993d7fe506381fe46da41fe375c2ffe365024fe16342cfdd5e49efdbd7e8ffdaae691fd6c8820fd6b046bfd58b67afd519f50fd4086a1fd31d5b9fd273675fd17904bfcf69e9cfcf37661fcdcf181fccb1d24fca39bedfca28dd3fc9e2145fc977137fc7a8402fc468322fc43c9eefc2296cdfc1f569ffbe6f4e5fbd41a19fbb6cb98
  | 7, 0 => 0x1ae46c78196e34ec195be6fb1916ae2918c1b6541842a835177a2e4417761b0f175fdb641734fa9816ef8f8116db7d351509e188149a6d3d1438f580141bc73a13a8fa16134d0d841328388d1313041c125eac7e11d57fcc11393a97112c63cd110af56510e442c2108f89f2100b44a40f73053f0f4c247e0ef395c00e9e9deb0d5019c00cf753a40cd69ce40c7fe6d70c42c2bb0babac320b56b45d0a15dd170a04bf7a098cba17092544e008869be506d9d75c06ab731606a4306e05aecbfd056d24eb04c59f1204698aa004654f29044191a6043adc3a03ec99d1034b280d0324ae6a026819c802137b0d01da6422016b75b8014b5dff00c7ade30079e304
  | 7, 1 => 0x306d8e2d3049a12c303dbf363037533b2fcbafca2fc747212f6f4b7c2f6989ff2f14922a2f05ee342ef4ca4d2ea989552e3f81862e1066d82de13a3b2d96b0092d8c42662d7153e52d4a57022d28a56a2c96f5e72b72c1202b1dc94b2aee7bd22ab31dd029d83ba329620d3c293718f628e2212128a56973287e169927f09af927e661a5279b9bfa266f9ea2255108a424fc10cf24e5cc5024d94c6824845493246b68a423becb9d235b531722959e912249ffaa2174774a216b9618210d4ecd2104395a20efb2a820cb63691f27deeb1f14008d1f11214c1ea96b3a1ea42ecf1e9ed5b21e5473651e29b81a1d4b50f61d46229a1c8a383d1c632d881b68bf08
  | 7, 2 => 0x439158cf42c998d3426d7ff64215c6cd419bf41c418ab3254109bff140f7720040de161e40cadec63fb4e9123f11a6143edfd86e3ed0859d3eb5f7123eb12a923e60ff3d3e58ecec3e469efb3e3e8a453e2c994e3e1e421e3df231133de992703d9f16d33d77e5453d53104e3d1586c93cc7dd7e3c60d30f3bd480853bbe20333b8949c03b5c99013b4fbb943b39dae53b3451eb3a453f5339f0477e3982780939209160391e6d8138f0c88638e54cbc38c975ac38b0b9be38a6806a37d21325377af181376d6f6b36c4fe72353c5c50351fb1a0349025753471909b3440b4d8341b71dc329a1ef43214ce32320bed0031e20ba431a17fda313b11bb3092b70b
  | 7, 3 => 0x5a9c897d5a4d89465a4cfeab59aa980359a0036059801d90593efd1958a89441588a9cd458539c6c57cd034557752ec35710dce256a46fbe5697efd65642f80155c3422b53f0f30953a349be5369efbb5330cef65314f7e65238054151c673bb51a052f5509a76634f7149574f0156254ede60e34edba7af4e89e9584e1d95e44dfdfaa24de8f9934d79133d4c74d76d4c1fdf984c1463ce4bc1f0cd4b7a80784b2cd85a4b21cd114b1a8a694af63b2a4aca16364ab3c0824a909e664a12c95b49c4046849765f1d4951706e493ed84e4934be7d48f39e0648dfc6a8489ea63148414327480dc65347b8ce7e45c4b3f445720b4844f8bc954423bddd43e650a4
  | 7, 4 => 0x71c4c6f57177f5bd713f37ec710d4fe270ea4017709f37c86f9e78826f6609146ed42a376e8680ec6e7f32626e3189176d5094d96d1b3c6f6cc6449a6cbae1cf6cac1e906c23db706b3497b26b2249c16aced5c66a4aeeeb6a405a486a3d264369bfb78d693c7dd56936332368fb5d5e6883a1e068594e2c67ef4a4767c9ee94674467136726803d66e34ee9667e8371665fe60865ff584665b596c664f9022464b111ce646368836458c262634b692162d1582b61b2957e60efd633604751015fbd8d825f8a09235ebdb66a5e46499d5dd72e555d34f6305cce0f475c820f925c4a5f2b5bfac30a5bcd2f425bcc579b5b78376d5b6673695b65e97c5b5dd4c6
  | 7, 5 => 0x8af1fcc48aa0c5bd8a49404289f4486d8905e01b888b613887dcb30f877c0dc98759188786f7a0ca86df020e86bd1c508669645a8654634b84e04123849ac29384699a4c843c66f483a5f69d8388000f8361a4e282d4e1478284e5ba826f729c8238148281b8c7478135172b802627d9801aa0607fdc39527f34ba6c7f1f894a7ed1dfff7e87f3a17e10b39e7d7554d47d669b827d3b229f7ce76d387c7263f07b35028b7ad8e9ae7aa84a0e79f651e8790938a478cf00f377e69f0277cb42737730aeb6771eda59771c944a769faf2e7698f9c2764ab759763eab2675be7a0675b920e9743da11c73a97b87735a978a7325cb6b72e28cac7289823472348a5f
  | 7, 6 => 0xa166c716a10653a4a09fe585a02fff2f9fe3f8aa9fa66f259f2bc35d9ed811c89e6ac1fe9e5461ac9e316c6a9dad271c9cfb83d39ca68bfe9c8d79349c7a23489c38815f9bfbc9b19bf5c4409b46fb379b3cc1e39a949f559a27e64d9a17f19a99a0f366995b3feb9921c81b97cd44ac97afa88796d26cdc96b1b355955ae1589559aeab944aa01a932f916192fd406192ae79a19291418c926a60cb917c30f0916f3ed491681684902798659009fc408ff4d9318ff4c7cf8fe0987b8fb98dc68edbe98f8e8e40448e8cb2b58e37bae08e0902998db40ac48d44062c8d22fbc78cc7cc4e8cbdc3038caaf6648c5b2ceb8bd559738b80619e8b5bdf0f8b06e73a
  | 7, 7 => 0xbc0ded56bbf369c7bbd47ca5bbb24950bb89a808baf04f72ba1fb0f2b9d2452cb94095a9b91b1432b8d27d8fb8b64438b81a4961b681db65b5927d71b588441db4ec8f2db4cb9d7eb38bca7ab2e9ec17b2b638f9b28d87c9b183f048b174a25cb0fd358faf7be2a7af449770af0b18e6aeb62111aeb3803eae94720dae10c1f1adadd91cad03ea9dacd8d847ac62ec43ac4728c4aab84882aa8da461aa6350adaa61122baa5e58f7aa50ff9aaa3030adaa2c1ab5a9b1da5fa83b8b5fa789a4f1a6773900a622412ba5957aa3a4f91065a4d421b6a4a1301aa44c3845a3a0016aa38db379a3516255a2f9d8b4a27ad65ca2283549a21176c3a1d466cda1c79003
  | 7, 8 => 0xcfc5980fcf7b04a4cf512348cf4bca2bcf4910f7ced9b67bceb4f8e5ceb4c3ccce38c6b6cc949b6acc6facbbcc530d0acc3dfe8acc2475f6cb5f96d4cb312b65cb19e359cb0a9effcae06b89cadfbe55cacabd46cac30230ca8032a3ca5ad6f0c9569b20c901a34bc8a3d0e3c891104ac85c442bc8089ba1c7475347c741fa2ac7221861c6f9a9fcc675b0acc620b8d7c58eec7ec58e657fc50cbcd1c4bbe3cfc4a8ef72c49c81d4c4970ed8c3968381c3418bacc1e29750c1da8048c164db48c139c537c12de341c004b635bfcb37a9bf85b919bf18510bbedaadbcbe8bab66be7c6671be6df7e1be1f0deebdeb83a4bdd935b3bd281822bc95388cbc70e6e3
  | 7, 9 => 0xeceac7ccec6b14acec685b78ebd40e4deb8cad88eb67562ceb21a2b1eae82ae1ea9abc0eea90276be9ef5a00e97e2255e943c077e898cfa2e833d4bde79f7d24e7580abbe7331c0ce70312e6e6ffdbc5e5482d7ee4ce55fbe3105625e2dbc9cfe27a5212e1b071a6e192d581e1452c36e0a6f517e07223acdfd9e7b9de8425c9de3c58dbddbd358fdcde5572dcb85f8adc8c9361dc1fb599dc1cfc65dbf39510dbcabdc4dbaaf5e7db65426cdb33b765da9ac751da7ce07bda16b9e3d9cfeab3d963d345d8dc6f5dd8be0390d84f6262d7a5eb5cd7541e11d72ec25ed6ff263cd6e0bac6d6b7b3d3d64f0b43d4e58d00d1f9e3fcd1651293d1101abed01a8fe4
  | 7, 10 => 0xffcad33dff66a96dff19d835fed7c0c4fed4139dfe533ed8fe3376fbfdde7f26fdb668a5fdaae691fd916e2dfd07eb8cfc8ffafbfc2774f1fc24bbbdfc2296cdfbb2b077fa5ae3c3fa4090e3f9d04500f9b41db2f92fd864f7f122d1f7787588f76ea77cf75d4758f75bdd69f722661bf703e1c4f6e6c605f6e0e193f6d8159bf6bf732bf69a847cf5eb5451f4e6498bf3a13abef33259cff30aca67f29ae49cf28b1aaaf16cd1ebf0bd82bfef310f3aee845d14ee36b3c9ed932013ed370736
  | 8, 0 => 0xf832403bf09e748ee6ffdbc5e053157bdffe1da6d37f2a0dd096b536c6739ccdc3a52da3b6283dbab5d345e5b5b37e08ae94720da959ab69a954524ca5681ef5a51327209ed811c8989433878e8cb2b58e37bae084699a4c81b8c74773a97b8770ee41b15cce0f475311c0c546c369f04355608036034b2b330a016d32b509982909de46263615ff1f27deeb18be7f331869875e0bea93c5014b5dff
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa00000480000220000100000040000010000004000001
  | 0, 1 => 0x1f800008000003e00001e00000e800006c000030000017
  | 0, 2 => 0x8080004000001be0000c000004f80002000000be000040
  | 0, 3 => 0x10f800084000040000013f000090000047c000220000108
  | 0, 4 => 0x18f8000c600006000002ff00017b8000bc00005c00002c0
  | 0, 5 => 0x1f88000fc00007d00003e40001f10000f840007c00003c0
  | 0, 6 => 0x40f8002000000fc000050000020f80010000007fe0003f8
  | 0, 7 => 0x1080000807c0040020020000009f0000407c002000000be0
  | 0, 8 => 0x21f80010f8000803e0040100020000008f840047c000211f
  | 0, 9 => 0x3e04001f01000f804007c01003e00001e00000bdee005ee0
  | 0, 10 => 0x3e80001f30000f900007c40003e10001f07c00f822007c10
  | 0, 11 => 0x3f70001fb0000fc20007e00003e90001f47c00fa20007d08
  | 0, 12 => 0x4000001fffc00ffe0007fe0003f80001fbfc00fdee007ef0
  | 0, 13 => 0x20000008007c04000001001f008000003f0000107c000801f
  | 0, 14 => 0x5ef7b820000008423e0421080201f0010047c08020004001f
  | 0, 15 => 0x7c1f003e04801f023e0f810807c08003e007c1f00000bfef7
  | 1, 0 => 0x84010841f0002007c010001f08000003ffffc1ffdfe0ffc00
  | 1, 1 => 0x8421f84210e421086210842908421084210042107c21082e1
  | 1, 2 => 0x8437084218c4210c4210853f0842908421384210942108461
  | 1, 3 => 0x843ff8421fe4210fe21087e90843f08421bfc210dee1086f1
  | 1, 4 => 0x862188431084214fc210a421084bf08425084211fc2108c21
  | 1, 5 => 0x87e1f843f0c421f85210fc21087e008437b84218fe210c7e1
  | 1, 6 => 0x87f70843f8c421fc4210fd3f087e90843f38421f94210fc61
  | 1, 7 => 0xc42108521f8429084210ffff087ff8843ff8421fdfe10fef1
  | 1, 8 => 0x108429084210840003e2000000ffe1087e1f843f0a421f8421
  | 1, 9 => 0x17c421085f17c42f884210bff1085f1084237c42118421085f
  | 1, 10 => 0x20000f900000063f8fe31fc6318c7ff8c63f8c6318fe318c63
  | 1, 11 => 0x213e421084ffc8427c84210df210862108427c842128421084
  | 1, 12 => 0x297e5f94bf294a52ffe5297e5294a5f94a52949f2108427c9f
  | 1, 13 => 0x39ce701be6318c6f9be637cc6318df318c637cc631ac6318c6
  | 1, 14 => 0x40008fa00040100003e80000039fe7f9cff39ce739fe739ce7
  | 1, 15 => 0x421080210047d08023c840108420080200847d0042108003e0
  | 2, 0 => 0x42108da1084690842328421184210862108429084212842108
  | 2, 1 => 0x42118c2108c2108427e84212842108fa10847908423a84211c
  | 2, 2 => 0x42148fa10a421084a3e8425084211ffa108fe10847d084231f
  | 2, 3 => 0x423e8fa11f46108fa1084611f42308c211842108623e843108
  | 2, 4 => 0x43108fa1884210a423e85210842508fa12842108fffe847fe8
  | 2, 5 => 0x484210a3ff4211f47d08fa11f47d08423e04211f02008c2108
  | 2, 6 => 0x4a53fca529fa5294a7e94a5394a5294a50847d2842109087e1
  | 2, 7 => 0x4ffe94a7e94a529fffe94ffe94a7e9fa53f4e529fa5294a7ff
  | 2, 8 => 0x6318cfb18c63188423ec421085294afa94a52948423ea42108
  | 2, 9 => 0x7bdeffbdef7bdef7bc0f7bcff7bde77bdef381ce73bee739ce
  | 2, 10 => 0x84210c42108521084250842118421084210802100001000000
  | 2, 11 => 0x8421984210c7e1086310843118421884210c0210846108421f
  | 2, 12 => 0x843f08421884610c4210847108423084210ffe1087e108433f
  | 2, 13 => 0x8c4210c6108422108430fc21087c0004310842118421087e1f
  | 2, 14 => 0x8c7f18c631fc6318e7f18c7318c631fc6318c6318c4318c620
  | 2, 15 => 0xb5ad605ad605ad605ad6b02c0a5294fd294a525294bf294a52
  | 3, 0 => 0xbdee0bdef7002f705ef7b82e0b83f7bdc17bded6b5bf6b5ad6
  | 3, 1 => 0xbdff705ef7bfef7bdef7bdee7bdef725ef7b8af7bdc37bdee0
  | 3, 2 => 0xc631806308423108421842108bfef7bdff7b82f7fdef7bfee1
  | 3, 3 => 0xce739ce739c831fc6318fa108c63f8c6318c7f18c6318c6308
  | 3, 4 => 0xf7808f7bc007bbdef7bdef7a0def7bdef7bd8339fe739ce73f
  | 3, 5 => 0xf7bc0f7bde03bdef001ef211ef781ff7bc0f7bde079def03c0
  | 3, 6 => 0xf7be0f7bdeffbdef7bdef7bcef7bde07bde47bdef21def7908
  | 3, 7 => 0xf800907c0047fe00211f00100f8000ffc00003deffbdef7d1e
  | 3, 8 => 0xf87e10fc21f87e10a43f08421f83ffffc1fbffe0f801f003e0
  | 3, 9 => 0xfa11f47d0847fe84211f40108fa00807cc631be42109f10842
  | 3, 10 => 0xfe10847ef7bdff7bdc1f84210fc00007d3f4a7e94a53f47d08
  | 3, 11 => 0xffc17fffe0483ff023fff8108ffc0807fe007fff0001fc6318
  | 3, 12 => 0xffc4217fe1fffff0fc3ff8521ffc210ffe0fffff07dfff83e0
  | 3, 13 => 0xfffe07ffff003ff4a53ffa3e8ffd08fffe8423ff318dff9084
  | 3, 14 => 0xfffe9fffff4a7fffa3ffffd0ffffe847fff0fffff843fffc1f
  | 3, 15 => 0xfffff7fffffa3ffffc9ffffe2fffff0fffff83fffdfffffee0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xf1dd4aa4b72adaecab4ba2a7adcaa6b82f25cca98ba2
  | 3, 0, 0 => 0x78ee41a3006666e4b3005492e4b30054d5c213005612e523006ab351330056db4ba300766c08b300579583130056d745230054d6e08300569166430056e16ba30056d74313005616e0d30054d64313
  | 3, 0, 1 => 0x66a70ac30068270ac3b7c45d04b40053d582130044ddeac30052d740d30054d72b730054d7426300792e40d300571740d30066b0cac30056d74663006caa6503006ca9e4b300569364b3007d6a4ac3
  | 3, 0, 2 => 0x792b08b30056d3a4b30078ee80d30054d5822300766bc8b30054d6e5230054e16b73007d6a6ae30056d749f30054d6e3130054d166030054d304b30056d740430054d6e243007eab6ba30054974163
  | 3, 0, 3 => 0x59a16ba30056d1a6430056d74af30076eb08b300766e69330056d740d30069ea60d3005396e0d3007676b5e30069ab60d300569582930054db4b730054dfaba300579365230076ee68b30066a26ac3
  | 3, 0, 4 => 0x78ebc8b3006666c50300712ea7930078ea69430056d36503006eae6c130056d90ba300575743130066622ae30076f6b583007d69eac30054d761630056d741a3006eaeac030054d2e5030053d2e4b3
  | 3, 0, 5 => 0x716e6793006626c4b3005311664300712b0c130056d5c293006c6a64b300561741a30076e9a8b30054d6e9f300549165f30054de6ba30054d6e0430056d78ba300766948b30053d74163007eaa6b73
  | 3, 0, 6 => 0x622a6b7300531364b300561166230054d6e62300766b6ba30056d582e30054d6eaf300766a6b230054d6e0d30056d166530056d748f30078eb09330066222ac3005615824300716b0c030066624ac3
  | 3, 0, 7 => 0x54d1a5f30078eb68f3005495821300579740d300766ea8b300712e67b300575740d300792a68f30078ee6163006caa44b3006cab0523006f2e6c0300579166630054d741930054d90b7300575749f3
  | 3, 0, 8 => 0x766a6b73007d2a6ac30054d6e8f300531582930054d6e9a300712bcc0300642a6ba30053d165f30077ab08b3
  | 4, 0, 0 => 0x54d2e4b06a003f5999b12d00153459781a800ada2cc80d40055616ac14a003b3534589d001618022cba800dd54d6e0d40054e3eac4da003331385ab100199b914052800e7702a6ac40054e00de5d2002a70b560a9001f6a9ab052800a9acc521a4
  | 4, 0, 1 => 0x53e23005620029f1d560a500152802b0c8800f554e58ac40056db4ac14a0033333258b900198a9a6c96800e25d0f20d400666a69e25a002a7044e92d001d9af40116800d554dd4294006eab08b3f2003595325835001c4b91ec1a800ada7d364b4
  | 4, 0, 2 => 0x66a2700562003b35345959001d9adab01a800a9c295829400666a6ae14a003b35f45835001e3b9c0052800c6d4d5c294007d6a6ac06a00365534792d001999b12c08800a7c2d582940054e00ac182003f5535d059001aaa7c0052800ac22cae314
  | 4, 0, 3 => 0x56d16640d2003eb5357ab10015d4594862800d554e1628400766a6ac0a2003b758459e5001367812c1a800cccd93e4b40065ea6ac14a003b7bcac22d0015b5d1e41a800c254d582940053a16ac4da00355537e8a5001535d27c30800cd56158314
  | 4, 0, 4 => 0x7c3330b562003b35385a910015885ae896800b9c015e9b4006d6b66406a0029f004d92d0017ba3a6c96800adae9580d40054e3cae14a002a6ba0b01100153882b052800ececaa64b4007eb3311562002a73b561910015374ab052800a9ce5582e4
  | 4, 0, 5 => 0x666228b282003330b560c50019988ab008800af22ca4294007caa70b562002a6fa560a50015385ad452800d9560960d4006668eac14a002a6fc5d0350015889c2d58800ccc451a4b40054d749f0b200311534b92d001bab9a2cf6800a9c0136504
  | 4, 0, 6 => 0x54d741a06a002ba8b320c50019985ae936800fc54d5829400445e0ac06a002a7005d92d001aaad8a41a800a9a6d1e5740056116823da002a68b2f891001999994052800a9c9d582940073f9d53562002f0ea560a5001539e42d58800ccc2d58294
  | 4, 0, 7 => 0x66600ba4fa002a712802b100177a9cec52800a9b212e4b40076eb10045a003815395ae90015380274a0800adb211664400766b69306a0031953560a5001d9ac3b116800adc01740d4006aaa70b4da0029b0b4d92d001efa9c0158800a9bf958294
  | 4, 0, 8 => 0x5623e9b2920033335560a50014f9cab052800f554d480d40056d166606a002b10057a6d0019a802b062800f556116524007bab100562002a725560a50015385ab13e800b94cc962f40054d749f1fa002a69d25859001527fab052800a9ab11e214
  | 4, 0, 9 => 0x7c2b10b562002e735560a5001c4a9b041a800a9a2cbe314007669a8b0b20033353560b9001daa9c2d36800b922cbe0d400585d48b3220031b53560b9001539eced58800a9adc520d4006eaa6c04a20037558459ed0015b4d92c1a800ecd75160d4
  | 4, 0, 10 => 0x766b10b4da0031152560a5001534597ca4800ccc2d586440069aa61606a00379586022d00153802e93a800cc5c4962940054e168b2fa002b11d560c500199b0ab062800fad4d90ac4006f2e68b3ca003bbd9a9a2d001d9a9ab042800adacc520d4
  | 4, 0, 11 => 0x6666c4b06a002a6ac55035001535d0601a800a9ab0400d400766e48b0d2003755e6022d00158560841a800ccc013a4b40054e6aac4fa002a6ac148990015885ab052800ac42d583140054e00d55d2003b35e45835001aaac40062800a9b7158294
  | 4, 0, 12 => 0x54e16b114a002b08b2589100198a92b052800f1d611616400445d0ac47a002b10b5d26d001678022c8e800b94da6a4b4006c2a69b25a00333124592d00153822e896800f854e00ae400766b10049a003895360069001538027896800cb54d58294
  | 4, 0, 13 => 0x66686ac14a0033334258a5001d9e754d58800e2d4d800d4007abb553562002a69b4c92d001badad60f6800ecd4e3eac40066a26ac06a0029d1f560a5001afac400a4800af22d047940054d5821042003e1eaa9ab1001f1a9c2d58800ada6c961a4
  | 4, 0, 14 => 0x6f2b08b3ca003c75349835001e1a9c0136800ac4d55829400662664b14a00296ac14835001eaa9ab052800a9c2d58424005caa65f06a002a6ba0b03500153802b852800bcba9582940054d166106a0035f528012d00153560901a800cc445164b4
  | 4, 0, 15 => 0x54e00bb4da003755e459e5001cda9ab852800e2561167b40076ea68f45a002a6ba57859001eaddd4d58800f554e16ac400622a713562002a6da4597d001ebecd4d58800ecd79161a40054e56ae14a003334f560a5001538fae958800c6d3d58294
  | 4, 1, 0 => 0x7669d0b562002ba9b258c5001d9c7d4d16800ecdcaa61a40054d584014a003db7225835001f9ecd6116800ccc45580d40053d16640b2002b68b258b900199bb27c96800f554d58524006eab12945a002a70b4d99100153560a42a800a9a34c8164
  | 4, 1, 1 => 0x54d741a0b2002a719560a5001c2dd56116800a9c01c0ba400766bc8b25a002a70f560a50015b6426c96800ccc455eac40054e3f11562003b3bea9a2d001534599038800a92b052164b7c01d04b14a8032f004d92d0015885ab0c8800a722cbe0d4
  | 4, 1, 2 => 0x7669c8b0d2003b75845835001535d2bc7e800a9a6d344b40066600ba57a002a68b31035001589cab062800c8d4d740d400401d4ac4da003350b4d9910015385ab076800f854e08ac40053a16ba562002a7044d941001c7a9cad5e800d554e3e294
  | 4, 1, 3 => 0x54e08ac14a002a7005d141001badad78f2800f554d58644007eab6ac14a00335135612d001729aa6c96800e254d287940053e00ba25a003e15356069001aba9c2c52800a9c015c644006f36b583ca002a7005da750019585ab052800ac22cc81a4
  | 4, 1, 4 => 0x53a00ba18a0038f5385ae90015b4692c52800a9ab0521a40054d587214a002a6ac188690019988a3896800a744616ac4006bea70a25a00333366412d001f0c454d58800b2c2d582940054de29b25a003d561a9ab1001b2a992c18800ecd4d268f4
  | 4, 1, 5 => 0x712bc8b3ca0031153560a500176a9c2cc8800ada2ca029400579165a14a002b6ac1481100188a9ab062800a9ab0c840400767555385a003b358459c5001eaa72b01a800a9c01582e40054e82ac14a003554e858a5001b8a992c1a800a9c11749b4
  | 4, 1, 6 => 0x69aa70b14a0039b53560b9001bab9a4cf2800a9ccd74af40054d365818a0029d005d1490015395ab05c800ed766b68b40054d90ba0b272acf2b458a5401f7a9ab01a800b8ccc962940054d668f14a003b35e45859001538941158800ccc11364b4
  | 4, 1, 7 => 0x767775b45a002a6ac4a0a5001f0a9ba958800a9c823eac400667109b25a00375586024d00153561d452800a9ce95829400712b6c006a003b3587b22d00198a9ab052800a9cf276ac400636a6b706a003dd53802e93d3618022c96a00d554e16ba4
  | 4, 1, 8 => 0x76eb08b25a002a70456191001538eae862800adae8960d400666b0ac18a0033588560a5001d9ccd6136800c6d61583140054d349725a002a71b4d92d0015299ab052800f854e16ba40066622c8562003d577a98a5001afccc2c96800a9a5cbe0d4
  | 4, 1, 9 => 0x54dee8b3220033300560c1001538eae8a4800f56aaa60d40054d58640d2003b753560350015385ae852800a9a6ca01640054e6d0b562002c30b4597100153752b052800a7a6c96164006aaa71185a002c3104592d001f0a7c0158800f9d4d58294
  | 4, 1, 10 => 0x6ea9a8b3da0029f2b560a5001537eab052800a9c115c29400766e55b06a002af0b560a50015385ae8a480085ba1589b400622a6ac322002a6974792d00192a9ab052800ddd4d167d40053e00ac14a002f747560a5001a8a9c0174800ada3d16644
  | 4, 1, 11 => 0x666009b282002a700570b90015b5d0581a800fad4d588f40078eb100562002a7369aab10019a85ae852800ecd4d2e4b400766b68b322002b09b25869001b2a99481a800a9c2d58284007369eac14a0029f005d26d00153802eca0800edd61167b4
  | 4, 1, 12 => 0x7a6a6ac14a003755360a3d001535e2e82c800f856d580d40054e16f8562002b097258350014d85ab052800a9adcf20d40054a009b322002b113802b1001afac42c9680000766bc8b30054dccc85d2003b75845859001cea9cb158800c4561364b4
  | 4, 1, 13 => 0x53e00ac322003b353962b1001534595862800adab0620d40054d2e4b042003b35b4d83500000cd44d58600b2c01740d40054d26640d20033372290c500161a9c2d74800a9ce95c2940054d6eac06a002a70069ae9001f5ecd4d58800a9ba958644
  | 4, 1, 14 => 0x7abc15845a002b6af560a50015b5d26c1a800b0a2c96264006caa64b18a003b37445835001e2a940136800a9aa8960d40056116660c2002a6ac188510015385ab136800fad61580d4007b6a6ac06a002b30b560a5001538039d74800adab0520d4
  | 4, 1, 15 => 0x6caa65225a002a68b3209d001524592c42800f5562a6ac40054e16bc562003f5534597d001535608c1a800d954e164b400766b0930b2002e533258b9001584594842800b342d5829400712b0933ca003794d459e50019aac26ca4800f554e5aac4
  | 4, 2, 0 => 0x54e6aac4da002a6ae14859001f6a9ab01a800a9a2cc819400666e46418a0033313560350019a85ab136800ecd4dfc8b4006faa68b3ea003b753459f500153802dc1a800a9c11582e4007e3b35345a003c5b2a983500158459982c800f554d587f4
  | 4, 2, 1 => 0xf4d9e008b14a802be8b3203500199b9190a4800e754e26ac400002b6ba069802a71f89ab1001dea9a2c1a800a9c863eac40054d582410a002b100560c50018ba9ab052800ada6d1e4b40054d165f022002a68b290910015b560a434800ecd6266ac4
  | 4, 2, 2 => 0x66600ae14a003f5eaa9ab1001b2a9b6896800dd5cd801640054e46ac14a002a69b2b8c5001afa9c1096800ecd6d364b400736b0ac18a003b39aa9ab10015895ab062800cc401364b40056d586406a00333004f12d00000edd6116600ecd4d244b4
  | 4, 2, 3 => 0x5ca665014a002a69b2b949001bcac22cf6800cbc0158294b7c45b0c625a802baac188a500153560c442800fcd4d740d4006666c8f25a002a70b521910016187a2c96800ccd4d743140054e169b2ba003754a459e50018da9ae862800ccccca4314
  | 4, 2, 4 => 0x531164b14a003e1538fab10015385ab0e6800ac475365240054d748f0b2003b3999b12d001535614842800ccc2d3664400666a6ba292002a5005d0a5001eaf054d58800c6d4d745240054e16ac10a002b6c8560a5001b2a712c1a800a744e16ac4
  | 4, 2, 5 => 0x766b75845a002a733570a5001999999062800ada4cc80d400766968b06a002e535560a50015885a6ca4800f166a268b40054a3a9b25a002ad0b560a500153802d852800b0ba958294007d2a68b25a00313534d92d001538033174800a9a2cca164
  | 4, 2, 6 => 0x5753e9b25a003755b6023d0015380274c8800cccccc852400575166406a003e15385aad001e2ccc2d36800e754d583140066622ac47a002a71f560a5001eaed54d36800a9bc9740d400766a6ba0b2002a6f1560a5001538fab062800a9ab05c164
  | 4, 2, 7 => 0x54e16ab14a0035f4f8012d001536d2b042800a9a6c961940069aa70b562003c7738012d001d9ccc4558800cf54d58294007c29d0b562003b39ab122d00199822b052800bd51d58294006aaa71385a002a6ba38835001c5a9a3cf2800ac2e82c0d4
  | 4, 2, 8 => 0x76ee48b06a003b35385ab10014e560841a800b226c960d40053a16ac14a002a70b5d1fd00199802b05c800a742d5831400579166406a002b10b4d991001dbed54d16800f5d4e16ac4005fea6ac14a0035f5380141001535d05c1a800ecd6116254
  | 4, 2, 9 => 0x767337606a003f5d9ada2d39b677722c52a00a9c6d5829400666e45114a0038f5395ae900152802b136800af22c963140078aa7004ea002a6e85d2bd001537b2e81a800a9c35582940066710ac14a003d553561e9001724599034800a9a2cbe0d4
  | 4, 2, 10 => 0x712e6790b2003b35345869001ddedd4d16800a93a1582940053a00ba4fa003b353459c90015385ab058800a9c01524b40053d58290b2002a71f56191001eea9c2d58800ecd79b08b40054e16ba5620034d53800c5001dbecd6116800edeeea68b4
  | 4, 2, 11 => 0x54e76ac4da002f3434d92d001c4ac3002c800ecd4e6aac40054de6ac14a002a6ac14871001f0d554e16800a74d55829400767350b5620034d5380149001eaa9a6cc8800d954d580d400666ecba06a002a68b3117d0017ca9ab052800f1562169b4
  | 4, 2, 12 => 0x54e00ba18a0036b532f8350019a85ae958800ccc2d74294005623e9b25a0037553591e500153992b052800a9c4616ac4006beb64b06a002a6ba45869001538026cba800a9ccd582e40066a26d8562002a90b4d92d0015e4599034800a9cde004b4
  | 4, 2, 13 => 0x54d36520d2002a73b5e2b1001baadae8f2800c7d4d1664400622a68b2fa002b0ac14869001aaa98841a800b954cc81a4007aaa6ac06a003b772a9835001539aae958800e6d4d86af4006aaa70b14a002a69b32101001d9b924c1a800d554e16314
  | 4, 2, 14 => 0x7aaca8b06a003d55357ab1001538026ca2800e6d4d743140078ee50b25a002a7005d149001e9b0a2c96800a9ab0922940054d68ac14a0031158560a5001535b92c1a800edd4d166440053a009d25a002a72b5d0c5001d9a9a5116800a742d58644
  | 4, 2, 15 => 0x767337625a0029c8b32069001dba722c1a800a9c2d86ba40054e6b11562002ba9b25835001534b9481a800ccce26c4b40066a230b562002ba8b3303500186a9c2d58800eced6a61a4006670eac06a002ef538f8a500180752b052800ecdd2b60d4
  | 4, 3, 0 => 0x54d2e4b122002a72c89ab10014d802b062800a9a2cb43140054d908b2fa002a69347991001f5ac22ca4800e256d1e7940054e089b32200355539a8a5001d9af31916800a9c2d6629400796a7004fa002b68b290c5001f1a9c015e800d566a16294
  | 4, 3, 1 => 0x636a49b25a0033f365603500158752b052800a922cae2940076f7d5345a002b0ac18861001dbac36116800f559ec28b400579364b06a0029f33560a500199ac26ca4800a9a6cc81a400636b09b292003eb524592d001d9ada2cf4800adb61740d4
  | 4, 3, 2 => 0x66616ac4da003c5538226d00153642c452800a9c8216ac4006bea70b32200200f14d92d001d9ac3ed16800ac42d7429400622a69b3220035553859910019a89ab1168009b3a1580d400766ef5385a0033513632b100199a926c96800a9c753a4b4
  | 4, 3, 3 => 0x53a00ba57a002a70b4b92d0015b5623c52800a9bdd582940054db0d55d2003b35ea9a2d0015b85a2cc8800a9ce216ac40078eb1004da002a697258c50015b4599062800ac2b062164005dea70b5d2002a70056195001fad954c96800a9c7d58664
  | 4, 3, 4 => 0x54e16ac1aa0033100560a5001e2a9a5c1a800ccce1364b400767755e45a002a6ed45991001d9ada2c1a800ecd6200a44006f2a6c047a002a6972912d001b2a992c08800f554d742940056d1664292003b3bcac22d00173802b13e800a9c0176294
  | 4, 3, 5 => 0x7d6a70b562002a6ba200a50015385ab05a800a9c01589d40054a6d0025a002a70b4d9310019aa9c4d58800f55dea60d400766b6ac14a002a6b74d835001b2a9a7c96800e5d6116794005626d0029200335864592d001f5a9ab062800a9c2dbaba4
  | 4, 3, 6 => 0x54e16ac42a002e55b32035001bba9cb158800a9c2da8ba40053a089b25a003759a89ab1001539c4d558800fad4d58524007cea6ac06a003b7586322d001e3a9a3c2c800dd5c9820d40054e58ac18a002b6ba458350014f8026cc8800adb19740d4
  | 4, 3, 7 => 0x7eaa6ac10a002a70b5d2bd001d9a9ced58800ecd6d161a40053a76ac14a002a6da4b92d001539bc1096800a9c2d583840056db48b322002a734560a5001538eae95e800ccdc8962f40056216ac4da0036553250350015b4d9481a800a940174ac4
  | 4, 3, 8 => 0x56266ac18a0029c97258350015385ab056800a9c2d96ba40054a2300562002a51d560a500153822e852800bc50d5829400626a6ac14a00001535b834c01c4a9a3cf6800cccda264b4007676b5b06a003757260069001e2a7c0136800ac401589f4
  | 4, 3, 9 => 0x7aaa6ac4da002a70b56119001a09c22c96800a9ab042044007d6a6da562003333629035001535d0a434800a942d582940053d164b10a0035552800a500153802b936800f5702a6ac40054e00ae32a002a73b5d2b1001534692c4280089bbd164b4
  | 4, 3, 10 => 0x54dd0ae14a002a6da6a2e900153560a44e800ccd4d749f400622a6ba14a002b69b320350018da9ae93e800a9a48963140076eb15345a002a6b74b835001d9ac24d16800a9c01742e40066a708b25a002a68b28085001f5a9aac1a800add4d740d4
  | 4, 3, 11 => 0x54e0c9b25a002a6ca560a500174459901a800a9a2cb22940054a009b25a002a6ac14865001539dc4558800ecd61161b40054e8aac14a003b7baac22d0015b4d92c62800fad39580d400562009b2920033553560c50010b77ab052800dd56d740d4
  | 4, 3, 12 => 0x53a009b282003ab53560a50015f560a41a800f156d360d40042de09b25a002a700572750015b4d94896800ccdc896304006eaea8b3ca002a6b710835001e3a9c2d58800d554e762940054d742506a002b70b4d92d001538f26c96800ccc4e22ac4
  | 4, 3, 13 => 0x54d665a14a0035d538012d001117422ca0800cccd896314006666c4b04a002a6ba18861001537f22cc8800a9c21364b400666a69d25a0031b534e92d001b2a992c1a800fc54d1664400766bc8b14a003d567ac22d0015389c2d58800a9c8616ac4
  | 4, 3, 14 => 0x54e2eac14a003ebaaa9835001999b14896800bdba9582940066a26ac14a002d50b560a50014f802e852800cccda164b400767330b562002a7045626d001539cae95e800fd76ea68b40054e68ae14a00333134d92d001535d19034800f1d4d161a4
  | 4, 3, 15 => 0x55216ac14a003330b5d2b1001cda9ae8fe800a9cd626ac4005e686ac14a002b08b409e50019a89c2d58800ada2ccc6440078b333606a003d5cfa9ab1001535d0c42c800a9ab052244006aaa70a14a002a6ac4d86900153802b08e800b94cca4314
  | 4, 4, 0 => 0x54d1664132002a6ac4b8350019988ab0129eab3ba11629500766bd5b45a002a6ba2905900135742b052800d7d4e16ac40054e3a9b282002a68f4597d0019f9aab052800a9c2d7416400622a6ac4da0029f1d4d92d0015b6d26c96800a94e558294
  | 4, 4, 1 => 0x766a68b2fa0039d53561e900161742b062800ccc4616ac40076aa70b5620032f534d92d001edb912c52800c0ba958294007c2a70b562002a70a4d92d001aca9ab01a800cccda6a4b40054dd0ac172002a7005d8b90019988ab062800e25c8f21a4
  | 4, 4, 2 => 0x76733615620033333258c1001999b36896800a9ac8520d4005ca666418a002a70b560c5001aaccc2c52800a9ae87e3140066622ac292002a715560a500199802e862800a9a2c9622400716e47906a002a700672e90018aa9ab052800d354e009f4
  | 4, 4, 3 => 0x782a7005d2003755860a2d0015b5d0a41a800d044d164b400702a70b5d2002a71c560a5001c7a9c2d86800dfd611679400666e24b14a002a6b72f8350015d560a41a800eed4d160d40054d582106a002a70b560a5001d9ac47558800aeab0620d4
  | 4, 4, 4 => 0x76aa68b0d2003b35345871001aaa9bf852800f866a16ac40076eb08b14a002a6ba290fd0014b459901a800893a1164b400666a6ba57a00333005d1490019a89a2c96800c6d4d74af40054dd4ac4da003b3587e22d001584597c1a800ecd6216ac4
  | 4, 4, 5 => 0x56216ba5620033547560a50014f802b136800f554d588f400666169b25a00365536412d001538039574800a9b697416400792a68b06a003e1539aab10015382ab052800a9abd58214007ab9d53562003b953458350017299990a4800ccd1d364b4
  | 4, 4, 6 => 0x54e6aac18a003d7eaa9ab10019a85ab052800dd54d6e794006faa68b3d2003b753459e900199a92b052800c6d49582940054d36570d2003350b560c50015a4592c52800a9a20960d4007b3d553562002bcac14835001534597c10800a9c01749f4
  | 4, 4, 7 => 0x54e16e65d2002a4ff4d92d0015396cb158800e6d4d86ba400776a68b0d200319534d92d00152459902c800ccc45b4ac4007aa9cac14a0029ee8560a52a3117422c96a00803c55829400539741606a002a735560a50014e802b852800ecd61161a4
  | 4, 4, 8 => 0x7aab0ac06a003d75356035001aaac42c52800f554d74ac40054e16ac3220036b9a8992d001999aa6c96800ecdcd161640054e00bb562002a73b5d2bd001584596062800c454d58214006a6a70014a0029d0b4d99100153802e95c800ac44616ac4
  | 4, 4, 9 => 0x7eaa69725a00387baaf22d00199bb1901a800af2b0521a4007eab68b3220032153560a50015385ac052800b9cd5364b40056d746406a0033535560a5001e3ada2c1a800a9c013a4b40054e58ac3fa0034135560a5001c3de56116800a9a2cae2e4
  | 4, 4, 10 => 0x562169b25a0031f53560a5001534599034800edd4d160d40056d589b06a002a68b3919100152802e896800ccdd8963140054e2300572002a6ba56101001538eab852800ae26c960d4007c6a7005d2002cb0b459910015385ae87a800a9b616e0d4
  | 4, 4, 11 => 0x6eac08b3ca002a69725811001ead554c52800a9b21582140065aa69b25a002a73556191001dba9ab052800ecd61167b40054e0eac14a002b68b320110019a85ab0c8800a9ab0be0d40054e16ae14a003d55388ab1001534d92c4c800ecd6116184
  | 4, 4, 12 => 0x6ab331106a003b358458590014d8026ca4800a9b9d8cba40069aa70057a002a709560a5001534fa5c96800b924cc80d4006eeb68b3d2002b08b2d0a5001baba3001a800a9cda084b400662a49b25a0029d04560a500199a9ab060800fd7d6a6ac4
  | 4, 4, 13 => 0x66a86ac14a002a70b499910014b4d92c1a800ccdf8960d40054e08ba562003eb5356011001534695c52800a9a51166440054db4b014a0029d00560b9001999b2b01a800fad3d164b400766a6ac0d2003eb534692d0014e560a434800ccd0d364b4
  | 4, 4, 14 => 0x5d2b66406a0031b534d941001dba9a2c34800ccd3d364b40061ea70b562003b388a9ab10018da7a6c96800a9cf616ac40053d165714a002a73b89ab100188a72b052800a9c013665400766b68f45a002a6ba33059001d9a9bdd16800fad4d16504
  | 4, 4, 15 => 0x54d8cb706a00311535d2b1001daada2c1a800ebd4d5829400585164b13a0033372258b90019ca9ab052800a9c2d58694006b6a7005d2002a6ac24035001538fae852800dad4cc81a4005ca665114a003b7b5a9835001535d2b034800ccd4d36504
  | 4, 5, 0 => 0x5e9d4ac14a002a70f4d92d001524d92c2c800ac3a15831400766bd5845a002a71f5d149001538f26ca0800a9c4608ac4007c2a5005620033511560350011174a2c96800a9c0176ae40054e00ba57a002a6b74583500153561241a800ac26ca4164
  | 4, 5, 1 => 0x6f2e4c006a003b35e459e500152802b052800b942d589b40054e3aac172002a70b5619900153802e87c800e6d4d74af40054e009d32a003b391ac22d001d9dad602c800adab062294007673358562002a72b5d2bd0015b4d95c1a800d554e08294
  | 4, 5, 2 => 0x54e16ac1720035553800b90015359abc52800a9ce55c2940053a16ba14a002b70b560a500188a9c4558800bbd4e166440054e3cac14a002a700560bd001c5ac22cf280099ba958294007b6a6ac14a00355531486900153832b052800a73a958294
  | 4, 5, 3 => 0x54ddaac14a0039b52560a500199b0ae81a800a9c11364b40042de0ac14a002a5005d26d001f0a9ced58800f0562009b4007eab69b25a002a52b560a5001aac454c52800adab0a429400585166306a003b353459f500153802e834800a9c2d58414
  | 4, 5, 4 => 0x56d364b0220033313560a50014f802e958800ccc2d744b400796a7005d2002a73b560a5001539dab062800a9c21582940054d585a14a0033513561e5001534599834800f1dc82c0d40054e6d00282002a6ac1488d00153752e958800a7cda004b4
  | 5, 0, 0 => 0x6eea70b4d92d40153459405216500712b100561e5401afa9c00940d500549d08b258a540153560a42c0450053a00da4d92d401dbecd4d160d50054e16c4560a5401538ea6ca44b500766a739560a540187a9c01580d50054e8ed8560a5401f0b94cc960d50054e168b258b140177a9c015e295
  | 5, 0, 1 => 0x6eb055356035401cedd54d587950054e16d8560a5401b2a9a2c960d50056216ac258a5401616c319583150054e16d8560c540172a9c2cc84b5006caa6c625835401f0a9c2d144b5006eaa71f561e5401e2a9c75360d50054e71368012d4015389c2d588b500767835385a2d4015389c2d8cac5
  | 5, 0, 2 => 0x54db0c85626d401d9a9cd5164b50054e230b7412d40153802b0d20d500445d0da4592d40167a9c01740d500002a69725835001534592c521c500766ed538012d4014e9aa2c962950054db0ac10835401daecd4d161650054e169b2912d401d9cd42d164b500002b68b320350010b7134096295
  | 5, 0, 3 => 0x635d48b258a5401537fab0520d50054e668b258b9401589cab0520d50066a26d84592d401729992c520d50054df8ac148354010b742b11629500766e48b0b035401faccc0158295005ca664b18835401d0a9ab0520d5006eae53e258a5401d9a9c01d80d50054e009b33191401e2a9c2d360d5
  | 5, 0, 4 => 0x449b0c64592d401d9ddd4d1616500562008b3312d4015380321586450066a169b258a5401d9dad4e164b50054e00ba320c5401baaf22cf21a50054db4d04d92d401b5a742c962950054e168a258a5401c4a9b002c0d50054e648b258a54015388c2d164b5005aea7004d92d40199c6ab0520d5
  | 5, 0, 5 => 0x636a68b320c54015380361749f5006eaa68b3e8694016185a2c961d50054e16a2258a54010071b19364b500666008d258a5401584592c521a5006eab08b3d8594019985b61364b500712e50b258a5401eaa9a2c960d50054e08ac148354015b4d92c2c0d500562a7004d949401538036974295
  | 5, 0, 6 => 0x66600ac14811401eaecd4d364b50054e00ac3303540000fad4d580d40054ea5004d92d401f9dd56116795e459e56d8458a5801535d12c2c0d5dd59e56e8458a580199a9a2cc83150054e00ac1481540153802b0520f50054e3e9b258354014e85a2cc84b50054e00ae258a5401c0a9c0158315
  | 5, 0, 7 => 0x6eab1004d94940188ac22c962950054d58290d03540153802b136315007aaa6ac258a5401538034558295006eb1f53459e5401998022ca02950056200ac3c8c54019a85b61582950054d9091258a5401cab0a2cf24b5006eaa700612e940172802b1360d5007e6a68b32035401bab954cf21a5
  | 5, 0, 8 => 0x54e8cda560a540153a3b69364b500636a6ac478a5401538eb69364b50053a00ba148354017b80369582950056e00ac14835401c0ddd4e00ac500656009b25835401bcac22cf24b5005dea70032035401539ab6158295006ea9d0b561e5401539cb98520d50054d164b248a540153802e8c8525
  | 5, 0, 9 => 0x622a6ac14835401baaf22cf24b50054a008b320a54014fa7401364b50054e17005626d4018da9a2cc8525006670e8b25835401006d319589b5006fb7553459e5401baa9401364b500702a72b560a5401807522c9629500666a6ac478a54017285b40962950054e00ac2083540153802b05c0d5
  | 5, 0, 10 => 0x53db0c6560a56a3116c319164b60073777534d9e54015385b69364b5006f2a6ac3c835401538034d364b500401e0ac148354015880321364b50054e169b3212d4019db912c520d50066a230b4592d401a4a9c01582950054e00ac3f9e94017aa32b0520d500666a68b3214940186a9c2d164b5
  | 5, 0, 11 => 0x54e00bc560a5401faa9ccd58295007c2a70b5622d401538028c960d50054d1e8b32059401f0a9c2d8cac5005e9c4c8258a540153742b06229500596009b25835401538ebb0520d50066622ac25835401baa9cad367a50054e00ac4d94940000a7c01364b40054e6b114592d40161a9c2d364b5
  | 5, 0, 12 => 0x766e5530b035401d9ccd4d58295006ea9c8b3c8694015385b615864500766e700458a5401d9c6d4d582950054e00cc45991401534da2cae0d5005daa70b258a5793618033d164b60053a3a9b25835401007422ca431500002a7004d941001728022c962f50070f755385ab1401534b92c420d5
  | 5, 0, 13 => 0x536008b258c5401535d12c7e0d500636a68b2f8354015385b19583150054e00d84e92d40199802e8960d5006eb6553258354013371320962950053a169b25835401e7b0b61164b5006d6a7118592d401baa9c4e16ac50054e1cac14835401bab9c01804b500766b68b148354015385ba158295
  | 5, 0, 14 => 0x766a68b32059401eadad4c960d5007eab100560a5401baa9a4d1e7950054d8cac108354015385ab11629500736a6ac3d1e54015385b19582950054df2ac1483540153802b0540d5005ca6664258354015399a34962950054e16ac458c540153742b0a42950054e59134592d40153802f1749b5
  | 5, 0, 15 => 0x636b0ac1483540155802b0520d50067e6c8b25835401587522c962950054e66ac14811401baa9cad588f50078aa500458a5401faa9c0136525006bea70025835401584592c621850054e71004d92d401f5a9a2ca40d50053e668b258a540000ccc2d582940054e009b25879401535622c420d5
  | 5, 1, 0 => 0x666a69b29035401638026c960d5007bbc1538022d401538026c960a50066ab08b290a54018da9a6ca40d5004d9d08b25835401538035558295006eaa7005d1fd401536c31d582950066a26c64592d401c3dd54d161a500666b0ac14835401538038d364b500736a6c0560354015399a2ca0295
  | 5, 1, 1 => 0x54e410b4592d401bad554e16795006eab08b3c9c5401538026ce04b5006f2b08b3c85940153752b0520d50054d58290c0354015885b61364b5006eaa68b3e9ed4015385ae9368b50054e16ac14805401536c22cc81a50054d58310c035401dba9b61160d50054e3aba14835401e8a9c01364b5
  | 5, 1, 2 => 0x54d587b14835401538fa2ccc4b50054e08ac258a54019985a6d164b50054e5b2b56035401726d340962950054e791d258354015385ae8520d50076aa700458c54019985b19364b50054d16713203540153802e91e4b5005eae4c8258a540158459902c0d5007669c8b0b035401539642d58295
  | 5, 1, 3 => 0x736a69b3c991401584592c6216500736a6bf258a5401e7a9c01364b50054e00ba4fa2d4015380369589b5007c3b3588022d40153803acc80d5006aaa70014831401d9a9bed160d5006eabc8b3c8594015380319749f50054e008b3292d4018da9ab052085007c2a6ac0b035401baa74ad58295
  | 5, 1, 4 => 0x54e00e8290c540172a9c00962f50054e6aac458a5401999b26c960d50054e6ac6560a5401535612c521a50054e00ac420a5401d3a9c01364b5007c2a6da632b14017299b209629500766b1006fa2d4019a85ab1162950042db0d0560a54014f802b0520d50066a16c6560a5401007422cc8315
  | 5, 1, 5 => 0x54dee8b258a5401d9ac401163150054e009f4d949401d9a9c01744b50054e00ac258b940000dd561167b40054d58310b0354015395ab0fe0d500002b69b258350015385a2cfe6450054e710b4592d401d9a9a6c2c0d50054e16ac410a5401538fab0f22950076aa70045949401538026c96135
  | 5, 1, 6 => 0x54dec8b32035401738027d164b50078ea7004d835401c6a9c0174795006eab12b5603540153743695829500766b100458a5401baa9cad74ac50053a00ac4d83540153802b052115006eab0f6459e540182a9ab0520d500401d0ac478a5401d9ac361161650056d1e8b258a540153560a42c0d5
  | 5, 1, 7 => 0x54d90ac14849401539b44e004b50054e009b25831401cea9c2d58795006d6a70b560a54017a742b0520d5007eaa7004d991401aaa9c00500d5007a2c2c64592d401bbdd56d16795007c3755385ab1401538022ca431500445c4d025835401007422cc852500622a6ac258a540153a84ad58295
  | 5, 1, 8 => 0x54d5eac1485940199a9a6cc80d50054d749b0b035401d9ac4ad16295007677953458354015385a2c9635500636a69b32035401f5b922c960d500445d0ac45835401baccd613679500662008b258a540153802e8cc2950054e168b401fd401cda9ab0f20d500766b0e84592d401536d31958295
  | 5, 1, 9 => 0x539d0ac14835401d9a9c01480d50054e16ac45991401538a26c960d50054e00a1258354015395a2ca43150054e009b43035401f0803a9164b50067e66ac1483540158802e8960d50054e16c656191401d1a9ab0f20d500766b10045949401cca9a2cf20d500707815395a2d401f5a9a2c96315
  | 5, 1, 10 => 0x736a68b290c54018da9a6c963150054d1657188a540153803193a4b50054e009b25819401baa9c2d5831500666e49b258354019aa9c4d164b500666a69b25825401d9a9ba1580d5004cdd0ac14835401d9ada2c96295005c9165714835401578026c960d5007c3330056035401d9e6d6116295
  | 5, 1, 11 => 0x7f6a7004d92d401cdb2a2cf20d50054e16cf560a5401539622c96315007e6a69b25835401539b400a40d5007d6a70b4592d401baa9ab0420d500736a6af561e54015364ab0520d500002b10b560a50015385a2c962d500666a69b258c5401baa9c2d582950054e009d4592d4015380391740d5
  | 5, 1, 12 => 0x7caa7005603540000cccd8960d4007d6a68b2912d401d6a9a6c960d50051e848b258a5401f3a9a2c960d5005c6a500258a5401538026cc80450071ea7005d1e5401538026c961f50054e00b514835401c9a9b3d582950072ea68b3c835401bba9cad16525006666d3325835401baa9cae22ac5
  | 5, 1, 13 => 0x54d16792f835401d9a9c2d58795006eb5553958a5401007522c962950066600ac18835401b2d7d4c960d50076733004d83540199a9c2d364b50053a16ac3c8a5401bacd44d164b5006eae50b6012d401538036174af500562009b290a54018da9c2d364b50054e71354592d4015385a2cae295
  | 5, 1, 14 => 0x54e00e0560a54015385a2d0a4b5005e9b0c8560a540153560fc520d500636a69b2912d401534595ca42950054e009b258cd401faf154e009b5006eea72c4592d401539e401580d50054dd0ba5603540153561e4ee2950066600ac148354014885a2c96295007d7c55345835401534d9d0960d5
  | 5, 1, 15 => 0x7c2a7005623d401e2c6d4d360d500766cf538026d401538027d366450059e008b230354015885b19364b50054d58290d0594019aa9c2d58295005e284ac14835401536322cc81a50054e1695258a5401dba9b19160d500666a69b2912d40153803a0c83150054a009b258a540167a9c7d16295
  | 5, 2, 0 => 0x54e86c6560a540153a8c01364b50054e688b258a5401586c31958315006eb330b4d92d4015380270960d50054e3aac4d835401bab956cf20d50054dd4ac258a5401e2ccd4d360d5006eea7004d9e940199b9148520d500526008b258a540153803d55829500562169b4592d7936795b1916296
  | 5, 2, 1 => 0x66600af560a54015385a2c963850054e3f00560a5401538026cf4525006eaa70061ae940199802e9360d50044dd08b258a54015385ae89629500539b0c8560a5401d9dad620029500646a6ac14835401538022cc83150054d165614835401baa9c01749f500666168b320a5401534da3c96165
  | 5, 2, 2 => 0x7eaa68b258854015385ab1360d50054d264b14869401aaa9c01360d500536009b25835401b5a9c00a431500002a6ba0b0350015280361582950054dc4c8560a5401535d26c7e0d50070ea70b560a54015389c4600ac50054e16ba561e54015380331364b5004cdb0c8560a540000a9c015c294
  | 5, 2, 3 => 0x54e00ac478c5401d9a9c01368f50044e16e84592d401588ea2ca4295006eaa6973c92d401baa9cd5582950054d58640b03540000f554d58294005ca664b1481540153560a4280d50054e00e832149401baada2cf264500562009f4592d401538026c9c0d5006bea7006412d401bacd42d58295
  | 5, 2, 4 => 0x601e04b14835401d9b0d62008b5004cdb4d0258a5401b2a992c520d5005e2868b258a540189a9a2c962950054e00ac478a54015395a2cc8315000037958459e5001cdb3d8516795004d9b0d0258354015389c2d582950078aa7004d811401d9a9a2cf21a5005622300459494014f802b096295
  | 5, 2, 5 => 0x562168b290a5401d9a9a6c9616500736b12b4592d4015288c01164b500736a68b320c540153802b13e0d50054e008b32149401528ea2c9629500702b100459fd401f5b954c960d500712e7003c92d40153802b0a02950054e22e856035401f0ecd4e00ac5007c2a733560354016da9c2c96295
  | 5, 2, 6 => 0x6aaa6e81483540153a02b0520d500002a70b4d991001daecd4e00ac50073b9b53560a54015899a2c9631500003755e459e5001536c32174ac50054e08d84d92d4015385b01364b50054e168b258ad401d9ac319161650054db4c6561914015899c00a42950054dd4c8560a540153803093e4b5
  | 5, 2, 7 => 0x71ea70b560a5401cda9cad580d50078ee50014835401f5a9b69164b50054e00ba4da3d40000ccc45580d40074aa6ac3c8a54015299c009629500712b1006012d4015285a2c962950078aa7004fa6d4015395ab11e29500766b10045a01401e3a9c01364b5005caa65714835401eae054d164b5
  | 5, 2, 8 => 0x766b100458f1401539b400963150078b330b458a54015399ab0620d50054e230b561e5401baa9cf9582950054db4cf560a5401cda9ab11e295007aaa69b4592d401d9b3d4e168b50054e568b321494015385a2c964650076aa7004d8354014e802b0622950054d164b10811401eaed54d16295
  | 5, 2, 9 => 0x561364b0b035401cda9b0d580d50054e76d8560a5401c8a9c2d5829500636a6da4d92d40153802e8f23150054db48b2b8a5401998026d1e4b50068aa700560a5401f5dd54d58795006d600ea258a5401cda9a2cc8525006eaa70b56191401f0ac401580d500766a700560a54015399ab0520d5
  | 5, 2, 10 => 0x7677753802b1401538022cbe0d500766a70b802b140153a442c9629500666e464148354015385ab0520e5007aaa6ac3c835401998023896295006eaa7004e92d4014e85c01582950054d164b1489d401aaa9c2cf22950054d36712583540199a9b69364b50054e27004d92d401bac1d4d160d5
  | 5, 2, 11 => 0x766a72b560a5401007522cc84b5007d69c8b25835401534d92c680d5005ce009b4792d401c3dd56d160d5006eab69b3c83540193a9ab0520d50054d90ac148594019aa9a2c963150042dde8b258a5401d9a9a4d160d500666f49b25835401e2ecd62008b5007378158459e5401539b42e004b5
  | 5, 2, 12 => 0x562a70b4d92d401cda9a2d005250054e00ba560c5401eaecd61162950078aa6fe458a5401d9a9c01585250054e66af560a5401d9a9c01749b5006eaa72c561e5401baa9c2d588050066600ac3203540199b912c520950054d364b0b835401faa7401364b500712a70b560a54014e802b0a4295
  | 5, 2, 13 => 0x54d948b258a540158802b0520d5006aaa70b560a5401d9e6d4d582950054d164b148654015b6c22cc80d500666e44b188a5401eeecd4e009b50056200ac18835401b5a9c00c83150054d58641f835401d9ac401360d50054e84c84d92d40153a2a2c96295005c6008b258a5401539b400a44b5
  | 5, 2, 14 => 0x6eae48b3d835401d9cd561164b50054e009b2903540153802e95e8b5006669c9b258354019989c45164b50078aa73680035793678033d16296006eaa72e56035401538031974af50054db09725835401eea9c0158295006369c9b25835401baac401809b50053916571483540153802e8f2525
  | 5, 2, 15 => 0x6eab10b4d92d401538026d007a500666e50b258a5401d9a9a2c360d5006eae88b3c835401e3a9c2d164b5006eaa68b320694015385c0174ac50076f755345835401fa88ba1164b50054e169b3f92d401d9ccc01364b500666669b25835401116c341580d5006aaa6d8640a5401cda9ae8f2295
  | 5, 3, 0 => 0x7c2a70b560a54015359a2c520d500666e452258a54015380349740d50054e009b258dd401d9a9c01161a5006d6a700321494015385a2c94295007c216e84592d40158802e9360d50054e00ba561494015895ab0520d500562168b320a54015385b41582950054dec9b258354015385ae8c84b5
  | 5, 3, 1 => 0x54d365714835401e2ccdc8520d50054e430b4592d4019988a2ca40d50056d584b1483540000a9c1158294006eab0933c8594014e8026c9604500676a6ac14835401d5a9a2c9629500736b0ac1483540153802b0520850057d164b14835401f1a9c01580d50054e00b114835401bbdd54d167b5
  | 5, 3, 2 => 0x54e6d358012d4015385ab1364b50051dd08b258a54015388c01583150054e16df560a5401534598c520d5007eaa7005d0a540152802b11629500767336145835401538eab06229500766b153458594015280319582950054e00ac479914015389c2d164b50054d26640b035401cdbbd4cf20d5
  | 5, 3, 3 => 0x7aacf5345835401aaa9c0062295007e37553459e540199a9ae8520d50042dd08b258c540199803215829500002a6ac14869001117422c960450054e669b4792d4018da9ae8520d50067e168b258a54017a8036958295006666652148354015385ab086295007d6a6d8560354017885b4096295
  | 5, 3, 4 => 0x7677558458594015388c2e00ac50054e309b2583540153a3c2d582950078aa70b438a5401eeecd4e168b5006eaa6fe459e5401d0a9ab0f20d50054e3b0b560a5401eaac401164b50042dd08b258a5401c4a9cad364b50054ddcac148354015385ab0622950053a009f4d92d401baa9ca1364b5
  | 5, 3, 5 => 0x31153560a5001538eab0a429500767330b4592d401538226d164b5006eaa6c047859401baac4cd587950054db0d45d03540199bb26c960d50054e08c64d92d401baac401367f50054e72ac4d835401c8a9b695829500736a6ac3d03540153560a4420d500002a700560b900178742b0520d5
  | 5, 3, 6 => 0x78ab10b458a5401d9ac3619a8b5007aaa70056035401539b401b44b5006eea70b560a5401a8a9c01582950054e16ac338a5401f5a9a28960d5006aaa70b800a5401cda9a2d0064500766a700561914015399ab0c80d50054e16a4258a54015388c0158525007eaa71d4d92d4014e8036958295
  | 5, 3, 7 => 0x562009b4792d4016fa9c00962950078ee500258a5401538026cc80d50054e2e8b258a54014f80361364b5007aaa68b320a5401c0a9c01587f50054e00ba148114017b7522c96295006cea7004d92d4019a89a2c9629500766c353802b14016a85a2c9629500726a70b560a54017285b0096295
  | 5, 3, 8 => 0x5e6868b258a54014671320962950054e00d84d9414019a89c2d164b5007ab9f534592d401534592c522450054d368b2586940171a9c0096295007eaa70b4d92d401538022c964750054e16ac290a5401c4b942cf24b5006dea700258354015385ae936295006aaa700290a540146a1a2c96295
  | 5, 3, 9 => 0x54e008b2e8a5401538026c963150054e16dd459914019985a6c9629500552168b258a5401538026caa0d5006eae5533d835401539ac4d164b5007aaa72b56035401539dab11629500766e53314835401eab922c962950054e009b25825401539db19582950054e00ae280a5401baa9a48f24b5
  | 5, 3, 10 => 0x6eaa72c95ab14017aa9b2158295006eb3553561e54016ba9c015829500666e4da258a540188a9a6d164b5007ab9b5356035401489992c520d50054e569b3203540153802e93e2950053a6d0025835401538036974ac50054db0ce560a540158802b0c80d50054e8f004d92d401d9a7401580d5
  | 5, 3, 11 => 0x4d5d08b258a5401bcb922cf20d5005e1b0c8560a54015385c01364b5006eaa68b3d99140153459908029500667004b14835401afa9c2d164b500736a69b320354019f9aa2c962950054db4d0560a5401baada6cf24b5005623e8b258a5401538ea6c960450054d16813c835401b5a9c2c94295
  | 5, 3, 12 => 0x76735004592d4015345948521a500666228b258c54019999990520d5007378153561e5401534ba2c960d500401c6c6560a54019988a2c960950054d8c97258354019985b61582950056d58290b0354015395a6c96315006d6a7138592d40158802b096315006eaa7005d2bd4015b6322cc80d5
  | 5, 3, 13 => 0x7abb353560a5401539ac2d582950054e3a9f4d92d401cea9ab0520d500605d48b258a5401f0a9c2d164b50053a00ba5603540153a9401582950054dccc8560a5401faecd4d1616500585d08b320354015399b215829500736a69b258c5401538fab0520d50054e009b2912d401537422c962e5
  | 5, 3, 14 => 0x666230b4592d401daa9c2d164b500002a6ea560a5001999992c622950056d264b14835401b585ba096295006f37753459e5401d9ccdc8960d50054e570b4d92d401c6a9c01740d500666664b14825401e2a9c01360d500736a6ac4d9e5401786d340962950054e00ac1d835401eaf154d16295
  | 5, 3, 15 => 0x6eaa500560a540000a9c2d74294006aea70014835401d9ada2cf20d50055a009b258354015388c01b4ac50062aa68b258a540153a3b69582950054e3ada560a5401baa722cf60d50073777534d92d401cea9a2cf44b500736a70b4d92d401617422c963150065600ac14835401538022ca2295
  | 5, 4, 0 => 0x70777538026d4015d4592c620d50076733614592d4015880321582950054e16ac320a5401538026c964550054e168b258c54019999c2c9629500766ef53800a54010b7422cc84b50053e9d00560a54019aa9a6c960d500666228b2912d40153762b0520d50054e2a8b258a5401538026cd84b5
  | 5, 4, 1 => 0x7eaa7005626d40000a7c015829400766d1588022d40161a9c2d58295007d6a6ac458354015d4592c520d50054d164b10835401999b444960d50078b331145835401618722c960d5007d6a6c656035401616d319582950054e16da560a54015385a2c96295006aaa7006d0a5401d9ac475164b5
  | 5, 4, 2 => 0x78b333314835401537526d164b500766b1338012d4014e88c01580d500766b10b4592d401539ac01364b50054db0d14d92d4014e8eab0520d50079aa7004d835401538e22c9629500706a7004d949401538027496295006eb33363c92d4019a85c01364b5006666652258a540165802b0520d5
  | 5, 4, 3 => 0x71ea7005d035401616c321166450054e088b320a5401eab954c962950054e58ac3c8a54015385ab1002950056db09b25835401afa992c2c0d50054e168b298a540199a9ab1360d50054e6d1d258354017299a3c962950054e00e7560a5401d9a9c75580d500636a6ac4d835401baa9c11364b5
  | 5, 4, 4 => 0x66ea69b25835401baa9b05160d50054e5cac14835401f0a9cd5164b50053a16ac14835401a1a9ab0520d50078ea7004792d401aaa7400520d50054e0a8b258a54015385b2d16645006fea68b3c835401eae754d164b500401c4c84d92d401f0cd42d164b500712e52b258a5401baac361167b5
  | 5, 4, 5 => 0x636b08b290a5401baa9c2d80ac500712b1004d9e540176a9c00c80d50053e00c64d92d401faa9ba158295006ea968b3c835401539cab0622950054e16ac1e0a540153561dc520d5005ca088b258a5401d9a6c01162950054e009b4692d401d9a9bf1160d500766a70b56035401d9d554e000d5
  | 5, 4, 6 => 0x6f2e5533c835401baa9ae8f216500562169b258a5401baa9ced582950054d165a2b8a540199bc26c960d50054e00da4d92d40153802b0521e5006eab758459e540199ac22ca4295007675f53800354015345990521a50066a8e8b258a5401dba9a2c520d50053e009b4592d401eaa9a3d164b5
  | 5, 4, 7 => 0x636a48b258a540199b9444960d50054e008b320b94019a85a2c9631500682168b258a5401538026d16505007b3d5534592d401437422c962950056ea68b32035401538022cca5050054e008925835401538eae9580d50054e00c64d941401cdb3d61167950054e00ac4d8114015e4592c520d5
  | 5, 4, 8 => 0x69aa7001483540188a9a2cc82950054e00ac14829401539aa2c96315006666b33258a5401ebf554d164b50066a168b258a540176a9c00963150054e00e3560a540199a922c96295005c9164b14869401f0dad4e164b50054e730b560a5401d9b94cc962950078aa70b560a5401534594862185
  | 5, 4, 9 => 0x53dd08b258a540153802b13e9b50054e16ac411e5401baada2cc80d50056216d8560a54010078a2c962950054e870b560a5401539cab0a42950054dd08d258a5401728022c962e5006f2a68b3c991401d9ac401167f50054e16ba56035401e8a9c0158295006aaa7005d035401539aa2c96295
  | 5, 4, 10 => 0x54dd08b280a54019985ab1162950054e009b2582d4019985b19582950054dd0ac148114015385a6cf44b500766a68b0d035401e2a9c1116295007eea7004d92d401baa9a5c960d50053a009b258354019988b69164b500622e48b258a5401eaa722c96295006bea7005d03540153802b0e0295
  | 5, 4, 11 => 0x54e3eac258a5401b5a992c420d50066666da258a54019f88a2c960d50054dccd414835401afccc00960d50079ea700560a5401b5a9c2c96295006eb3311561e54015396cb1164b5006eaa6c045869401999b360960d500766b70045835401bacd58916795006d6a70b258c5401538032136645
  | 5, 4, 12 => 0x78eb100458a5401cfe6d4d5879500622a68b258854015345948621650078aa68b14869401bca722cf20d50054e3b1156035401538026c9a0d50054d166412835401117422c960d500562230b4592d401f0a9c01740d50054e00c74d92d401baac22cf225500766b08b14859401426d34096295
  | 5, 4, 13 => 0x7aab08b2583540153802b0521350078aa700458b9401eaa9a6c96295007aea68b25835401538126c960d500712a68f3c859401538037d740d5006eab12b459494019e8022c962950054e168b3212d40153802751a4b50074aa6ac14835401d9ac401588b50074ea700560a5401538026ccc0d5
  | 5, 4, 14 => 0x586008b2e035401e2c454d162950054d16823c869401539622cfe4b5006826a8b258a5401c1a9c0136805005e5b0c8560a5401536fb21166450054e230b5603540153a1c01364b5006aaa711800357955395a2c9629600002b6ac14835001116c319588f5006eaa72b52035401aaa9c74520d5
  | 5, 4, 15 => 0x525d48b258a540153802e8520d500579164b14869401d9a9a2cf4165e458600e14592d801d9ccccc960d50054db0ba0b0354015345960520d500002a70b5626d001539b401580d50054e00ba1883540153803615c295007d7755356035401baa9c2d587950066a6a8b258a54015345960620d5
  | 5, 5, 0 => 0x78aa7006426d401537522cc8295006f2b0d8459e5401588026cf252500712a72b4792d40153a7c01364b5e6d9dd08b3c8a5801afa9c011e4b50054d166418861401c3de54d160d5007aaa6d8560a540153802b0520c5005caa704258a54017ea9c00960d5006aaa70b148354015385b75364b5
  | 5, 5, 1 => 0x54d908b2a8a5401538a2b0520d50054e56ba14835401baac319167b500783b5538022d4015b6326c960d50051a66c8258a5401b5cd42c9629500726c2cf4592d401bede54d167950054e592b560a5401baccdd8f20d5006eaa72c56035401539e400960d500666229b25835401fadd56d16795
  | 5, 5, 2 => 0x706a70b459914018fa9a2c9629500666a6ac14825401baaf361167950055e00ac1483540153802e8a40d50054e00ba578a5401538026c96445005c9d48b258a5401b5a9cd496295005caa64b14869401528026cf24b50054e72da560a540100742b1360d50056d368b25835401539a23496295
  | 5, 5, 3 => 0x5caa700258b940199a9ab062295006ea9f004d92d4014e85ab096295007aaa7114592d40153703191664500736a6ba148354015380234c829500696a70b560a5401538ea6c960d500636a6ac188a54015385b61366450054e00ac148194015385a2c9829500666e4ac14835401c1a9cad580d5
  | 5, 5, 4 => 0x6eaa7004d9414015383a2c9629500666008b290c5401fda9c0158295006eaa68b3c86940199a126c960d5007e6a6ac148354010b7434096295006eaa73f560a54014f8022cc82950066622d8560354019a85a2cc84b5006eaa68b3c9c9401e0a9c01163150054d165f25835401d9a9c2d584b5
  | 5, 5, 5 => 0x666a70b560a5401bacd42d58795005c916640b0354018da9c2d58295007ebeb534592d40153802b0500d500766a68b0c03540153803b0c80d50054e169b25835401d6a9ab0520d5007675f538012d401536422c962150054e00ac1487d401539aa2cc84b500622e553258a5401dba9a2c96295
  | 5, 5, 6 => 0x636a6ac290a5401d9a9a2cf60d5005ca008b280a540153802b066295006eaa735561e5401b588ba0960d500766a739560354014e8222c962950054d587414835401e0ecd62008b500666a68b258c14014e9cab0520d50054d1664188594015395ab10429500706a70b45a014018da9ab0420d5
  | 5, 5, 7 => 0xb7c01b0c6258a5801e2a9ba9162950056216c6560a5401f0dd54e56ac5006d6a70b3212d401b2a99e4960d50054e16ba5612d4015b45948520d5007eb33534d92d40199a9ab0a4295007eb1b534d92d401cda9a2cfe6450054e44ac14835401faa9a2cae2950054e270b561e5401738022ca4295
  | 5, 5, 8 => 0x6666cc625835401006c321589b50073b9b53561e5401d9a9a2c961a500666671125835401afac400960d500539164b14869401535623c5216500002b100560c500153a8c0158295006eb330b560a540199a326c960d50054e168b32059401d9ac54e00ac50056216ac458a54015384a2c96295
  | 5, 5, 9 => 0x7eaa5004d92d401f5a9a2c960450054e00f8560354014d802b0520d50054e72ba560354014e8022c962e50078aa700468a5401cda9a2d007f5e6d9dc2c6458a5801d9a9c01587f5006666c8b258354015380331582950054d165a14835401bab94f8960d5006eae4933c8354015345990a4165
  | 5, 5, 10 => 0x6eaa72b560a540187a9c2d164b50076711534592d4015385b2d364b50042dc4c64d92d401538027d165250054e168b350a54015349a3c96295006229c8b258a5401cda9ab11e7950078a9f00458a5401d9a9a2c2c0d50066a868b258a5401c7a9c2d587950054e089b258a5401116cb19164b5
  | 5, 5, 11 => 0x54e230b5612d401d9ac4cd162950054e16c0560a540153792b0520d500586a7005d035401d9a9ab0521650054d364b1486940199a9a6c960450054e411d560354019a85a6c960d5006eaa694459e5401538026ccc4b500636a69b25811401534595c520450078aa6fc4d835401006d341364b5
  | 5, 5, 12 => 0x54d8cba0b03540172a9ba896295006eae95b3c835401998022cc83150054e00ce45991401534592c900d50054e00c6570a54015385ab106295006eab153459ed4015ba9a6c960d50053a00c84d92d4015385ab05203500736a6cf560a5401bbdd54e56ac50054e08d8560a5401baa9cae16ac5
  | 5, 5, 13 => 0x7369cac3c8a5401badad4cf21a5006eaa72b56149401f0ac401165250075ea68b258a5401a5a9b69582950054d16641f8c5401535d22c2c0d50054e00ba258c5401c4a9c2d5879500672a68b258a54015399a2ca43150078ea700560a5401538026c962e50054e00ae458a54015385a2cd24b5
  | 5, 5, 14 => 0x54e770b560a540153802b1360d5007c2a6e856035401537826c960d5007aaa6ac458a5401534592c920d5007aaa6c6560a540153802e9000d500666a69f4d92d401eaa9ab0960d5006eaa70b61ab140188a9a6c96295006aaa70b258a54018da9a7d364b50054e349b2583540159802b0520d5
  | 5, 5, 15 => 0x5caa6640b03540111753a1164b500561d08b258c5401c0a9c2d1664500636a6da560a540199802b11e2950054e17005d12d4015388c11164b5006eab69b25835401afa9c2c96295007c2a5004592d4019a88a2c960d500445d0c84592d401539cc45580d5006f2b0c6459e5401536c2b0521a5
  | 5, 6, 0 => 0x722a6e1560a54017a7522c96295006eabcc6459e5401998022cc85250054d36520b035401aaa9ce4520d50054d2e4b1483540153561c4520d500782a700459914015380361582e500666a6da560a54015389c01582950056d16641483540158560a42c0d50054e00ba1e035401baccdd8f24b5
  | 5, 6, 1 => 0x67ea6ac148354015389c2e00ac5005ce00ac478a5401d9c6d61164b500562008b290a54015395ab1360d50054e169b4599140199bd2b0520d5005caa700280a54015399c109629500562008b290c54015345990a43f500622a6d8560a54015385b19366450073781535603540153802e8a44b5
  | 5, 6, 2 => 0x6caa70025835401cdac2b0f20d50066622ac458354015345968521a5007ea9d00560a5401cde1d4d582950054dd0ac18835401586d319582950078aa7005d035401cda9ae958795007d7e153560354015b4592c62295007c2a70b561e54019988b19580d50076733584592d40153802bd589b5
  | 5, 6, 3 => 0x766a68b0d059401528022c96295005ca169b4592d401538ea2c962e500712a68b3c869401538032174295007eaa7368012d4015385a2ccc4b50054e00bc5603540153742b0520d5007ebb353802b140153a13215829500736a6ac4d835401536d22cc816500562a70b560a5401534d92c4a0d5
  | 5, 6, 4 => 0x66666ac1483540188a9c45164b500636a73625835401536c2c0520d50054e009f45991401538f22c96295007671b5356035401538022c962f5006669cac14835401337522c96295007b6a68b258a54018da72b0520d5005b6a72b258a5401baada2cf47950054e0c8b258a54014e7522c96295
  | 5, 6, 5 => 0x736b08b290a5401baadb01160d5006eab10b560a54015399c00962e50054e168b259054015385a2c962e5007672353458354015385ab052105007676b530b0354015895a2ca42950056e168b258a540199a9cd8960d50042de0e8258a54015385ab0fe29500767335356035401d9ccc0158295
  | 5, 6, 6 => 0x7d6a6ac14835401c5a9a2cf20d50054e16ac3c8a5401539226c960d50054e009d258b94015295a2c96295006eaef53859e540153802f15eac50054dd0af560a54015b4594896295007c2a6d8642b1401cda9b01364b50054e889b258354014e80234962950054e16ac3c8c5401537b2b0520d5
  | 5, 6, 7 => 0x736a48b258a5401534d92c621850054e668b320c5401e2ada2c520d500783b353802b1401faccdc8962950054e16ac1c8a5401538eb21364b50054e00ac1b8a5401c7a9cad58295007eaa7005d2b140153561e4420d50042de08b258a54014e459902c0d50054e00ac4fa3d4015385b89364b5
  | 5, 6, 8 => 0x54d165a258a54019a89a2cf24b500722a72b560a5401cda9c455879500666a6ba56035401708022c96295006eea70b561e5401534592c522350054e6d00258114018da9ae9580d50054e00a8258354014e8022ca0295006eaa72b561914014e802b052045006eb3336258354015376a2c96295
  | 5, 6, 9 => 0x54e66ac478a540185a9a6c960d500736a68b3d149401baa9c2d587a50056d16823c835401998026ca40d50054e108b258a540153962b0520d50063aa69b25835401d9b1562008b50054e16c84d92d401fadd54d167b500782a7004d835401bab0d4e56ac500002a71f560a5001e2a9c2d368b5
  | 5, 6, 10 => 0x666268b258a5401bcac54d167950054e6d004f92d401538c2b0520d50053e009b258a54015399a2cc85250054dd4d8560a5401534d9902c0d5006eaa68b3e035401c4a9cad58295006eaa728560a5401539da2c9629500766b1006ea2d401c3dd561161650073755533c8a5401536c32158295
  | 5, 6, 11 => 0x54e009b280a540153822b11629500666e44b14811401baa9ae82c0d50054e00ba4f9e54015385b6174295006ea9d2b560354015382319582950060200ea258a5401baa9c015c2950054e00ba560114015385a2c962a50054e00da5d12d40167a9c013652500666169b3c92d401588022cc8315
  | 5, 6, 12 => 0x556168b258a5401537426d1e4b5006cea700560a54019a85ab0f2295007ab7553560a5401538fa6d164b500666270b4592d401baaf54d167950054e00d74d92d401534d92c6216500445d0d025835401b5ac400a4295007eaa711802b1401faa9c75582950073b81534592d401f0a9c0158315
  | 5, 6, 13 => 0x666a7115603540153632b0521a5006d6a500258a5401539aab0f22950056200ac478a540147a1a2c962950054e16e1560a54018da9c45580d50053e00d8560a5401cda9a6cfe4b5006f37558459e5401bba9a2cf21a5005ca6d33258354015385ab0da2950076bb3538026d40172ad92c520d5
  | 5, 6, 14 => 0x54e00ac14825401baada2cf20d50054e009b2b8354014e802e8960d50054e169b25859401baa9a2cf41a500562008b32149401baac40148795005caa70b4d92d401538026d1e5250054d588b14869401d9a9ccd58295007eaa70b560a5401bca9a2cc80d5007c2a70b802b1401fad554e00295
  | 5, 6, 15 => 0x56db48b258a54015388c011a4b50054e00ac188a5401baa9c2d366450054dd0ac32035401aaccd4c520d50054e3a8d258a540153802b1162e5007c2a70056149401cea9ab0f20d5006ab1b53148354015373319740d50054e00c6560b9401727812c520d50054e00a432035401d9a9c0136315
  | 5, 7, 0 => 0x7c2a68b2b83540000a9a2cbe0d400003b35385ab10014f88c01164b5006eb33115603540153802bd1631500622a6ac458a54014f8ea2c96295000029d0b560a500188a9b19582950054d36522585940153a3c01582950042db0c65626d401528022cc84b50054db4ac14841401eaa9cb1164b5
  | 5, 7, 1 => 0x54e1700560c54015385a34962950071ea700618a5401538ea2ca02950076777538026d401538fa2ca43150054e230056011401536cb1958295006eab6ac3c8a5401baa9a2cfc0d50078aa69b0b035401538eab052045e459e00e1458a5801538026c9e0d5005ca7c4b14835401539dce558295
  | 5, 7, 2 => 0x54e009b3712d401babbd4e5629500666009b320354015395ab0622950053e6700258a5401cfe6d4d580d50053e168b258a5401538022c963050054e00ac108354015899ab0520d50054e1700560a54017285a2cc82950078ab100458c54015388c0116505f4d4e008b258a5801bba9c0158315
  | 5, 7, 3 => 0x706b100561e5401faa9c01364b500736a6ac188a54015399c00a02950054e168b280a5401d9b9c01164b50054e00ac290a5401f5a9a2c960d50054e00c85626d4015385ab0520450054d36641f835401aaa9c00520450054e16ac3c99140153802b0a43150054e00ba4d8c5401538029c96295
  | 5, 7, 4 => 0x636a69b258354014e85a6d164b50054d165714835401a3a9c2d582950054e570b560a5401998026c9631500002a70b5d2b10015380339364b50066ab08b258c5401534595c620d50054e009d3c92d4019a89c01164b500666009b25825401d9ada2c960d50054e148b258a5401e3803a0520d5
  | 5, 7, 5 => 0x736a68b401e9401cdb9300962950054e00c25d0354015395ab0a429500766a68b25851401d9a9c01587a500766b10065a2d401cdddd4d5829500736a70b560a540197a9a2c962950054d244b1483540199a9a6c960d50054e17005d26d401c9a9cad582950054e00ac3983540184a9a2c96295
  | 5, 7, 6 => 0x54dd28b258a54015374321582950054d16793c0354019985c01364b500766a70b458c5401588026ca40d50054db0c8561914017285b88962950054e00ac360a54015385b35166450054e16c3560a540153802e936525007eb7953459e54017880321364b500003b3534586900156802b0520d5
  | 5, 7, 7 => 0x54e168b2e0a540153753a158295006eab08b3d8a5401e0a9c01364b50056d364b1483540153561e4ee0d500702a70b4d92d401ffa9c01364b50054e00ac228a5401dbde54d160d5006eb555395835401538822c9629500736a6ac290a540153802f174295007eb33114592d4019aa9ab0520d5
  | 5, 7, 8 => 0x54d166632059401faccccc962950066a1700560a5401f0ccc2d164b500562169b3c92d401baa9ced587950078ae50b458a5401538eae8960d50054e009b25811401baada2cf21a50054d167932069401998026ca44b5006faa68b3c835401dba9a2cf20d50054a009b25835401538026d1e645
  | 5, 7, 9 => 0x2a71185ab1001618022c961e50054db49b258594019fccc2c96295006eaa704560a5401f0a9c01560d50054dd4ac458a5401539ac0158295005ca009b4792d401536c34558295006eb6b5b3c8354015385a98962950054dd4c6560a5401f0a9c01b4ac50078b33004d83540194a9a6cf24b5
  | 5, 7, 10 => 0x54e3e8b320a5401538027d364b500002a7005d0c5001537d22c96295006eab12b459fd401007132158295006668e8b258a54015385ae916295005d1164b148354019985ba0962950044dd08b258354015385b19742950054e00e54d92d4015385ae8960d50056db0ac148354015889c2d164b5
  | 5, 7, 11 => 0x6bea70025831401d9a9c0136645006eaa6ac1486940167a9c2d1664500003d553560350019985a2c9631500692a6d8560a540153a1b21364b500666228b2581140000d554e162940054e00ac468a54015385b61589b50066ea6ac14835401f2a9c2d164b5006eaa68b3d9e9401534597c420d5
  | 5, 7, 12 => 0x69aa7005603540111783a0960d5005caa70b320a540199bc2b0520d50054e00da560a540161a9c0158315005ca3e8b258a5401cfe754d164b5007c29d0056035401787522c962950053e00ac458a54015389c2d580d500666168b258a5401538eb35360d50053e00c6560a540153802b0c8315
  | 5, 7, 13 => 0x6eb1153560a5401baac24d1679500712b68b3c835401b5a9c289629500766b08b3c859401534595c521a5005ca669b2583540153802bd1664500666664b14811401cda9cad364b50054e4e8b258a540153802ac520d5007d76b53258354014e4d92c2c0d50054e610025835401baa9c01582e5
  | 5, 7, 14 => 0x6eae4c00b0354015395b69582950074aa6ac3c835401f8a9a2c9629500445e08b25835401b5a995c520d500766a7004da01401999b12c520d500766b1004592d4015349a2cc80d500002a7005d149001d9ada2c2c0d50054e170056191401e2a9c01368f5005ce168b258a5401538fa2cc8525
  | 5, 7, 15 => 0x7eea700560a54014e802b0520d500746e479258a5401baa9cf9580d50054e009b2503540177a9c2d582950054e00ba3f835401539326c960d50053a00ac188354015380369749b500562009b32035401efa9c01164b50054dfc8b258a5401d9a7401360d50054e00ac32149401faa9ce558295
  | 5, 8, 0 => 0x54db4cd45991401538022cc83e5006faa68b3c86940153802b0520b5007c3337225835401539b400960d500562008b330c54015385a449629500632a68b258a5401d9a9c01580d50054e16ac3d0a540153802e8cc4b50054d16823d835401337812c520d50054e009d25811401cda9b6958295
  | 5, 8, 1 => 0x54e169f4592d401538031d58295005ca6652148354017da9ab0520d500636a69725835401d9e6d61164b50054d16640d835401527fa2c962950054d1e8b2588540167a9c75360d50078aa71f458a5401baac22cf21b50066600da4d92d4015389401164b500562008b330a5401d9ac4ad164b5
  | 5, 8, 2 => 0x76ea70045835401d9a9cad580d50053a00ba4d835401535d0a42c0d500736a6c04792d401536c3555829500736a6ac400a54019a8022c963150053a56ac14835401538026cd04b50053a168b320a5401eeac401164b500766a6ec458354015392a2c962950078e00e8258a5401e2ecd4e009b5
  | 5, 8, 3 => 0x562008b33149401539a4009629500766cb004583540153802e9580d50054e009b2581d401539cab05204500666e44b1883540153812b0520d50076783588022d401cda72b0520d50056217004d92d401d9a9c015eac5006666a8b258a5401538022cc81a50053a00af560a5401e2b954e16295
  | 5, 8, 4 => 0x54e00ac16035401588026ca44b50054e00af4d83540199b0a2cc80d5007aaa68b290354017a85b889629500666a68b258b9401bcac22cf2295007baa70056035401d9b942d164b50054e00ba579e540199b912c520d50054e8700560a54018da9a2c962e50056200d8560c5401d9e6d4d580d5
  | 5, 8, 5 => 0x707775395a2d401f5a9b21164b5006eabc8b3c8a5401b5ccc2c96295005aa009b25835401c4a9c2d804b50078ab1004d8354015385b7558295006eaa68b3d835401d9a9c2d1680500766a68b25885401f0a9c75580d50054e3e9b29035401f0ac42d164b5005ce6a8b258a5401538026c963a5
  | 5, 8, 6 => 0x706a72b45949401f0d554e000d50066622ac14835401d9a9c2d163c5005caa71f258a54015385a1c962950054e9f00560a5401117522c962950054e00ba57ab1401d8b912c520d5005623a8b258c540199b0a2c96315006eaa6ea560a54015395ae9580d50054e029b258354015385a6cc8295
  | 5, 8, 7 => 0x7676b588012d401bca9a2cf4795005edb4c6560a54019985a2cc84b50054e569b3d12d4015b632b0520d500666a6c84d92d401baa9ab0f629500586008b2587d401baa9cb656ac500636a6c84d92d401baa9c2d742950054d908b2b8a5401bbada2cf20d500736a6ba56035401f0a9c2d580d5
  | 5, 8, 8 => 0x5daa7004f92d401e2a742d162950054e3aac18835401baada2cf40d500766b1004585940153802b0882950054e00da561914015899c009631500562168b258c5401548026c960d5005e600c84d92d40152802b0f22950054db88b258a540188a922c962950066ab09b258354015b5622c520d5
  | 5, 8, 9 => 0xe6d4ddc8b258a580161742b0520d50054d66ac148354015388c01580d5006ea9f00560a5401c7a9c015e2950054db0ac148454015385b19589b500561164b10835401487522c962950054e6a9f4592d401e2ecd4e168b50054e3aac14835401534592c522650054e00de459914015885a2c96295
  | 5, 8, 10 => 0x766a70b4d8354015389c2d584b50054e16d4560a540199802e8520d50054e168b2a0a540199a12b0520d500602e44b14835401bca9b01160d500509d48b258a540177a9c00a42950053a009b4792d401baccc2d587950054d164b100354015385ab1368b5006eae700600a5401baac54e56ac5
  | 5, 8, 11 => 0x54e571156035401fea9c01364b5006eb0553560a5401538226cf24b5006eaa7006127d401baa9cad587f5005ca6664148354015385ab0520d50054e069b25835401aaa9c00520d500766cf618022d401535d0fc520d50065aa68b258a54015385ab0620d5007aaa7004d92d401aaa9c00620d5
  | 5, 8, 12 => 0x66a268b25835401d9a9c01260d5007eb3353560a54014e8fa2c96295005ca664b188a5401cda9c45580d5007eb1b53560a5401534592c420850078aa70b4d8a54015388c015eac5005eae50b258a5401f0f554d164b500662a48b258a5401538eabd582950053a00ac32035401117423d164b5
  | 5, 8, 13 => 0x536008b290a54015880369364b50054e16af560a540199a32b0520d5007679d534592d4015385ae9360d5006aaa700578a5401eaed54d164b5007669d004d92d4015385b59582950078ee50025835401467522c962950054e00ae468a5401aaa9cac520d500766a71f4592d4017288c2d164b5
  | 5, 8, 14 => 0x54e16ac3b0a5401faa9a2cc8165007aae48b25835401d9b954e164b5005ca670b258a5401afa9c00a40d50054e76ac3c8a5401535d1902c0d500752e50b258a540172a742c96295005e5d48b258a5401baa9a2cf61a500737555314835401534592c480d500666868b258a5401e3a9a2c2c0d5
  | 5, 8, 15 => 0x666a68d258a5401538026c960d5005626a8b258a5401d988ba1164b500585b0c8560a54014b4592c520d5007aaa68b258a54018da9a3496295007eaa500560a540000ecd6d160d400666169b25835401badad4cf60d500796a7004d835401047422c96295006eabd5b459e540153802e91e295
  | 5, 9, 0 => 0x6669e8b258a54019fccc44960d50054e3e9b258a5401d9e0562008b5007eaa6ff4d92d4018da7a2c962950054e16cb560a54010b71319582950054e3f1d4d92d401538030d740d500706a72b459914017299948962950054dc6c64d92d401538022cca2950054e00ba4f83540199b9190960d5
  | 5, 9, 1 => 0x7abb3584592d4015b459e4c80d500636a68b280a5401eaddd4d164b500666a6ac14811401eaa9c2d164b500622a7134592d4019988ba0960d5007afb3534592d401f0ccccc960d5006b6a7004d92d4019a85ab0520d50054e00ac330a54018da9ab0520450078ae53314835401006d34158295
  | 5, 9, 2 => 0x54d164b1485540153802f13e9b500445b4c84592d401538026ca60d50056200ac458c540172b642c962950054d2e7925835401539b446164b500766b1004da2d401539aab0520d50078aa71185a2d4015880319583150054e00b314835401eaa9a2c780d500666a68b280a5401535626c2c0d5
  | 5, 9, 3 => 0x766a7005d0a54019988a2c960d50054e6d006412d40153802b05c2950054e16f4560a540153802bd364b50054e6d3356035401007422c962e50056ea6ac14835401eaa9a2ca44b50053a00c8560a5401baa9a2cf25f50054e3a9b4792d401b5ac42c962950054e16ac14849401bca9a2cf20d5
  | 5, 9, 4 => 0x56116521485940153802b0cc52500712a68b3d835401c8b0b85164b50054e34ac14835401fadd54e56ac50054d164b200a5401887422c96295007abc5534583540153a43a8962950054d16640b01140153802f8960d50054db4c65626d401eaecd4d580d50054e3e9b2912d401538fb6158295
  | 5, 9, 5 => 0x666664b1483577561803b9164b6007f2a7004d92d401c1a9c017479500562168b3212d401536d35158295006eaa72945835401d9a742d164b5006f2a6ac3c8a57b361803a1164b60054db48b2a0a540153782b0520d500666664b18835401baac475587950054e169b4792d401baccd8558795
  | 5, 9, 6 => 0x66a009b25835401539f2b0520d50054e3f114592d401729accc9629500622a70b560a5401524592c5216500766b0e8458a5401f0a9c2d584b5007e7b353458354015385ab0fe7950054e3c8b280a5401dfa9a2c520d5006eab6ac14835401d9ac37d8c8b500703755385ab1401538eab0c80d5
  | 5, 9, 7 => 0x54e16ac32035401bba9a2cf416500766a71d4d92d401aaa9c00c80d50054e00c85d2b1401d9bbd4e000d500736b08b3c949401baa9c2d589b50054e009b258f94015382401364b500712e4790b0354015387a2c96295006eab0fc459e5401537422ca43150054d365725835401baac42d58795
  | 5, 9, 8 => 0x636a6ba2583540153560a44a0d50054e009d25835401f0a9ce5580d5006bea7003203540172a9c46164b50054e089b25811401baa9a2cf21c50054e328b258a5401f5a9ab0f20d500736a6a43c8354015b4595c520d50056200ba14835401faa9c01744b500666e4c8258a5401537e22cc80d5
  | 5, 9, 9 => 0x66600ac4d8354015385ab0962950054e2c9b25835401c2dd54d160d500401d49b4592d401538026c961a50054e16ac258c5401006c345364b50054e168b258ed4017285ab116295005ea16d8560a540199a9ae8960d50054e410056035401f0a9c11164b50054d6657148354014e85a6c96295
  | 5, 9, 10 => 0x7c2a68b25869401588ea6c960d500666c29b2583540153823a096295005dea7005d035401536fb215829500656168b258a5401afa9c00963150054e7700560a5401c4b94ac960d5007ab6b53258a5401d9a9a3d16165007aae55325835401535612c420d5005ca66da258a54015380294960d5
  | 5, 9, 11 => 0x54e72ac1483540153802e8960450054e16e2560a5401e0ac40116295006eab08b3c86940153922b0520d50053e009b3c92d401536c22cbe0d5007eab68b258a5401bca9a2cf21a500766a70b6c2b1401539cab0620d500736a6c0560a540153a22b0520d50053a16d8560a540188a9c01364b5
  | 5, 9, 12 => 0x7aac3534592d401bcdad4cf20d50054e009b3c94140153560c45218500562169b258354015385a6c960050054e2300642b1401538222c962950054e00d94d92d401538eb21582950054d16640d035401afa9c2e004b5007aaa68b3212d40199bb12c520d50071aa7004f9e5401539aa6d1e4b5
  | 5, 9, 13 => 0x54db0c65d2bd401aaa9c01902950076aa68b0b03540153803a0962e500702a72b45991401d9b94cc960d50054e00ac33191401afa9c00a44b5006d7331125835401538025c960d500562a700560c540194a9a6c960d5007c311534592d401d9ac54e009b500596168b258a54015b8022cc80d5
  | 5, 9, 14 => 0x54e72af560a5401c1a9c2d5829500525d08b258a540153802b0fe3150054e00ba4f92d40153802b1368f50054d164b14869401e2d7d4e000d500726a6c8560a54018ea9ab0520d50054d1672258a5401534592c621a5006eea68b3d8354015385b215829500796a7004d92d4014e88c2d164b5
  | 5, 9, 15 => 0x622a68b258c54015345990964050054e00ac1a8354019a85ab096295007aa9c8b25835401538022c962e50054dd08b320c540153a0a2c96295005dea71d14835401baac40158315004d9c4c6258354015370319582950054e16d85d2b14015380379364b500616a6ac14835401b2a9a6c960d5
  | 5, 10, 0 => 0x7678153802b14019999990960d50054e509b25835401c4b9c00f22950054d36570b0354015389411164b500002b1004d949001f0e6d4d5879500766a6d84586940188a9a2c9629500401d08b280a5401539aab096295006eae68b3c8594015380375740d50056d164b148114019985ab0f2295
  | 5, 10, 1 => 0x54e00ac1683540153742b11e2950054e568b258b940000a9401364b40054e1690258a5401526c3195829500766a68b38835401538fab1162950054e230b4d92d401d9ac22c2c0d50054e009b26035401538035d582950054d583114859401538fb19582950054e00c54d92d401f7a9a2c960d5
  | 5, 10, 2 => 0x736a68b258b94016385a2c962950054e00c84d92d401c4ac401802950054dd08b32149795618022cf24b600766a70075835401d9a9c01589b50054e66ac4d83540180742b0520d500736a6ac3f8a5401877422c960d5006eab0c045859401f5a9c01580d5005ca008b290c5401c0a9c0174795
  | 5, 10, 3 => 0x54d58521485940199b912c520550054d1675258a54015380351740d500521e04b1483540153a142d364b500662a68b258a54015388c2db0ac5007ebe153802b1401cda9ab0f229500746e44b1483540153803a9364b50054e16ac14859401539a41096295005caa70b560a5401724992c520d5
  | 5, 10, 4 => 0x56116823c859401f0ccd4d580d5007377753561e5401cda9c2d5879500766b10066a2d401534a22c96295007c31b5356035401f0a9ba9164b50071aa70061035401539047d164b50054e00d85d0c54015385ab0c84b500746a6ac3c8a54015899a2ca42950054e00ac42835401faa9a6c96165
  | 5, 10, 5 => 0x766a6f6458354015299a2c96295006bea7006d12d401baa9bb958295005ca67112583540178b942c962950066622c84592d40000a9c4e16ac40056200ac4d835401baac22cf2185007aaa6d856035401d9a9ba158295006eaa72b561e9401b5a9c1096295006aaa70b6c0a54015385a4c96295
  | 5, 10, 6 => 0x7eaa700560c5401f0a9c011a4b50056d36792583540174ad92c520d50054e00bc4d835401faecd4e009b50054d3e9b2586140153802b0dc29500736a6ac3c94940199ac22c963150066b108b258a5401baa9b01260d500401d48b320a540000d954c960d400636b08b258c54015345990300d5
  | 5, 10, 7 => 0x66600ac1482540153a342d364b5007c29f004592d40153802e95e0d5007cea68b258a5401b5a992c521a50054d167b32035401a2a9b19582950054e088b3212d401faa9c015829500445c4c6560354019999b20962950054e72ac32035401aaa9bf0520d5006eab08b3d9e540153802b0700d5
  | 5, 10, 8 => 0x54e009b350354015375369582950054dd48b258a540199a9ab0620d50066600ac188a5401f0a9c01580450053a16c6560a5401d9ccd4d360d50054e00ce560a54015399c46164b500636a6ac18835401538036174525007673558458a5401d9c6d4d360d50054e009b28011401536d32158295
  | 5, 10, 9 => 0x54e16ba320a540158742b0520d50054e6d0b4592d401baa9cfd580d50054d364b0b011401d9a9c2d588b50054e00bc5d2b140199a9ab0520d5007669b004592d401b5a9c00962e50054d8c8b2f835401f0a9c011650500766a70b632b14018da9ab0520d50053a16ac458a57cf6180361164b6
  | 5, 10, 10 => 0x54e008d258a5401cda9b8558295005ca008b320c540153802b0560d50054e00e8280a54019985c015829500766cf588022d401538032d740d50054db6ac14835401faa9c01749b5005e200c8560a5401faa9cad58295006d71153258a54015345990961a50076ea68b25835401afa7400960d5
  | 5, 10, 11 => 0x6f2a68b3d035401baa9cad3664500762a6ac148354014f8022c9629500782a700560a5401baa9ab0f21a50054e00ad148354017ba3a2c962950054d16640b035401c0a9c2d58295007fea700560a54015385ab0d6295007eb9b53560a5401998022c96305006eab08b3c8594015395ab1040d5
  | 5, 10, 12 => 0x54e00ac148114015385a2d0c295007eb33004d92d401536d240962950069aa70025835401534fa6c9616500666a6af560a540199802b0a429500622a68b3212d40152802b0520d500666a6ba4d83540192a9a2c96295006eea70b4d9e540173802bd1629500636a6af560a54018da9ae9360d5
  | 5, 10, 13 => 0x6eaa70b4d9e9401baada3d16795006eaa6f7459e540194a9ab0f22950054dfe9b258354015385ab1362950055e168b258a540153802b08c0d50054e16ba5622d401e2803a9162950054e008b280a54015885ab0f22950054df89b2583540172a9c00a43150054e16c65d2b14010b7426d164b5
  | 5, 10, 14 => 0x766a7004fa6d40153632c4520d500736a68d258a5401539cb2158295006eab10056201401999b1e4960d5005ca008b321494014f95a2c962950054e62ac14835401d9a9b19161a50054d165b14835401536d2b052165006eb1153561e540199c6a6c960d50054e568d258a540172802b11e295
  | 5, 10, 15 => 0x736a6ac14811401cda9ab0f26450054e86c8560a5401d9ac22c96165005ba168b258a54015385a2c96285005dea70b258a5401538226c960d50054e00ba4d811401cda7a2c962950054e568b280a540153802b13e2950073b7553560a54015395ab05204500602a6ac14835401baa9c7d58295
  | 5, 11, 0 => 0x7d6a68f4592d401998026c96045005e9b4c6560a5401baa9ca9160d50078eb1004592d40178b9368962950054e6d354592d4015385ab0642950076ea68b3d835401cdb0d4d58795006eaa72b56035401538026c960550054e009b2583d401cda9a2ca029500561b0c8560a540153802bd3e8b5
  | 5, 11, 1 => 0x54e230b5622d4015b8026c960d50054e00ba4fa6d4015388c2d8cac5007bbb5538022d401cea9cb1164b50054e66ac188a540177a9ce4520d500766a6ac0b035401534d92c340d5005ca66ac14835401cda9cad582950054e00d14d92d4017aa9c2d582950053958290b03540000f854e16ac4
  | 5, 11, 2 => 0x54e008b328b940199a9a6d1e4b5006bea71d25835401e3a9c01580d50054e16ac14875401b5a9ba896295006eabd58459e540153a3369364b50054d74790b0354018da9a6d1e4b50054e76ac148354015347a2cae295006eab100459ed4017b80369364b50053a008b290c540153802b8f2295
  | 5, 11, 3 => 0x666a68e258a540153a742d58295004cdb4c6560a5401538038116645006aaa70b630a5401c6a9c01844b5007369cac3c83540153802e8960d50056227004592d401baa9cad5eac500539b4c6560a540153802e916315004d9b0c656035401cda9b0d5829500702a72b4d92d401538031974315
  | 5, 11, 4 => 0x54e16e6560a54015399c2d582950054e16f84592d401caa9ab0f229500692a7004d92d401aaa9c2d162950054e4cac14835401bab2cad160d5007aaa6c6560354017aa326c960d500666009f4d92d4014d85a2c96295007eaa7005619140188a9a6c960d5007aaa6ac3c8a5401d4a9c2d58295
  | 5, 11, 5 => 0xdd59e00ee458a580153802b95829500002a70b560a5001537522cc84b5006eb3358561e5401afa9c2c960d5ecd9e00e8458a5801e9a9a2c9629500002a70b560c5001534599034165006e6a70b258a5401dba9a2c2c0d5007c2b68b258357d16180319164b6007aaa6ac45835401007826c960d5
  | 5, 11, 6 => 0x5caa700320c5401539dabd582950054e00bc4d92d401d9ac401362950066600da560a54015389c01580d5006d6a6640b0354015399ab0a4295a8c01d08b258a580199a9ab0c80d5007d7b3534592d40000a9ab0420d4006eb2358459e5401535d2b02c0d500636a6ac32035401badad60f2165
  | 5, 11, 7 => 0x54e00ba45949401b5a9c00a0295006eaa68b2f835401d9dd54e16ac50054e00c65d149401baa9cb9582950054e00ba5792d4015385a6cf26450054e009b290c54015385afc96295006ea9d0b560a5401eeecd62008b50054e16ac1480940191a9a2cc80d50056200ac188a5401b5a7c0096295
  | 5, 11, 8 => 0x5623e8b290a5401cde1d4d580d50056d164b18835401538726c960d5005b2a70b560a5401eea9c01165250066622ac3c835401536d31974ac50076733534d92d40000cd44d164b40054e008d3212d40158802bd16295005ce008b258c540153802b0d0295007671b534d92d401d9a9a2cae295
  | 5, 11, 9 => 0x54df29b25835401eda9a2c960d500706a7005d035401538022cc85050076aa70b458a5401bca9ab0520d5006eea7004d94940153802b0c804500566168b258a540153802b052075007673372148354015b4592c520d5006eaa68b3e9e54015885c01582950053e008b3212d401d9a9cb1164b5
  | 5, 11, 10 => 0x5ca270b4592d401999b400960d50054e00ac1d0a5401534592c621450054e00ac3d0c5401d9ccc01580d50071ea700579e5401b5a9c2c96285007eab1004d92d401d9a9c01367a50054e16ac1e8a540199a412c520d50054e169b4592d4016985a2c96295005caa70032149401f5ac22c960d5
  | 5, 11, 11 => 0x54a00ac258a540153a842d5829500636b09b25835401558026c960d500561165714835401e7a9b61582950042dd08b320a54016a802b0520d500736ef533c8a540000a9c01749f40054e009d4d92d401baa9c2d74ac500766b6d845835401c4ac22cf2165007c6a700560a540000ccc2d364b4
  | 5, 11, 12 => 0x666a6c8560a540000a9cd55829400636a6c8560a5401d9dd54d161a50054e3a8b290c5401bba9c01587a50054d16660c0354014e8022cc83150071ea72b5603540000cd42d582940054e6b33560a5401eaa9cb5164b500766b11d458a5401bab3d86568b500666b09b258354015380ab0520d5
  | 5, 11, 13 => 0x707815385a2d401eaf054d160d500742a6ac3c8a540154802b0520d50066600ba56035401eaac54d164b500766b133800a540179803215829500766b10b458a5401534592c460d50066ab0ac14835401eab3d4d162950054d364b0c0354015395ab0f42950054e72d414835401aaa98a42c0d5
  | 5, 11, 14 => 0x73755533c835401d9a9c01588f500766a6930b035401eaa9a2cfe4b50078ea700478a5401e2a9c4e168b5006aaa6da630a54015345948420d50053a00ac478a5401c4a9a4cf20d500636a69b2582140153802e82c0d5006eaa70061abd4015399c00a43150054e168b290c5401535d2b07e0d5
  | 5, 11, 15 => 0x54e009b320c54010b6c341364b50053e009b258354015381ab0520d5006eaa68b3c89d401c4a9cad580d50054e088b258b94014e8022cc8525007aaa700560a540180a412c520d50054e66da560a54010b7438896295006bea7005603540153802b8520450054e6d004792d401536422cc8165
  | 5, 12, 0 => 0x5e216c6560a54015385b355829500766b1334592d4015373b19582950054e009b28035401539aa6d164b5007baa70045991401fea9c01582950069aa7004d835401539fab0520d50054e009b4212d40153822b0f2295006eaa71185ab14019989a2c960d50066a169b4592d401bcac40116795
  | 5, 12, 1 => 0x54e009b258454018ba9a2c9629500401d09b4792d401534d92c2c0d50054e17004d991401eaa9cad58295007ab755356035401bad554e16295006eabd00459e5401539dab09629500002a70b56191001f0a9c01580d50056d164b14869401e285ba1162950054d16660b035401baa9c0174315
  | 5, 12, 2 => 0x7ab9b53560a54015390c7d164b50054d164b120854019988c01580d50076aa7005603540199b923c96295006daa70b258a540153561e4521a5007669d00560a540000a9c013a4b40053a66ac1483540111803a9164b500562008b258c5401477522c962950054e00ba5623d401b5ad92c520d5
  | 5, 12, 3 => 0x4ce00ea258a54010b7522c96295006eaa72b5d0a540153802b0f22e50054d66290b035401f0a9cad580d5007c2a70b45991401cea9c4d164b5006d6a70b4d92d795678022cf22960054e009b3214940153802bd368f500766a7368012d401d9a9ccd580d50054e3f134592d401588036958295
  | 5, 12, 4 => 0x54e009b2e035401e1a9c01162950054e00ac148354015895a2c96315007c39b535603540188a9ab0f229500702b1004d9e540172a9c4e164b50054e00ac188354019985ab0520d5006eaa7005d149401d9a9c01360d5006ab3300148354015b45990960d5007c2a70057ab1401baa9a3d167b5
  | 5, 12, 5 => 0x6eaa68b3c959401e8a9b195829500526168b258a5401538026d0052500736b08b258c5401baadab0f20d50044e22e84592d401d9cd54d164b5007eaa6ff560a5401baafa2cf20d50054e3f1d560a54015385b7d16645007eae533258a5401f0b942d164b50054e3a8b320c54015371b1958295
  | 5, 12, 6 => 0x2b10b4d92d001d9a9cad360d50054e00c85d12d401589b400960d5007673372258a5401728022ca229500766b1005603540000a9a2cc81a400766a7005d2b14015399ae9580d500702a7005d03540167a9c2d5829500003b753458350015380258962950078aa7004d8c5401c7a9c01860d5
  | 5, 12, 7 => 0x54e23005623d40153802e9360d50054e3aac478a5401baac40180ac50054e468b258a54015395ab0520d50054e00af560c54015385a2cc82950054e3f0b560a5401babbd4e560d50054e16a0258a57d5537422c962960054e6700320c54015395ab0620d50054e168b320c54014e8026ca40d5
  | 5, 12, 8 => 0x6eea72b56035401535624c520d5006eb65533c92d4017285a2c962950054e3eac290a5401538ea2cc852500736a6ac148354017285a2c9631500766b6c645835401e2a9c2e009b500736a6ac18835401faf554d164b5006eaa6ac3c851401d9e6d4d360d50073aa70b560a540153802bd58295
  | 5, 12, 9 => 0x7d6a6ac25835401fca9c01582950065e008b258a57cf67803611629600575164b188a5401534592c6221500746a6ac14835401e2a9c013652500666009b258354015385ab11e295006aaa700478a5401d9ccccc520d50059e008b228a54015385a2caa29500445d08b29035401724592c420d5
  | 5, 12, 10 => 0x54e3adf4d835401534d92c34165005e2849b258354014e89c2d164b500736e4c0258354015399c00c85250054e56af560a54015385a2cc8525006eaa70b521e5401614592c4a0d50056200ba56035401f0f154e168b50054e00e04d92d401729992c520450054d364b1f835401d9b0ba1160d5
  | 5, 12, 11 => 0x766a71d560a54015385a2c962150054e18ac14835401786d319582950054db4cd560a540153802b07c2950054e0900560a540158803613652500736a6af560a5401535615c520d50066a00ac148354010074a2c962950056d908b258a540153632b0521350054e00f54d92d401538223496295
  | 5, 12, 12 => 0x54e08ac14811401536c33916645006d2a700258a5401536c3195c2950054d58290d835401538fc01364b5006d6b100258c54017282a2c9629500646a69b2583540000ecd6116164006eab08b3d835401d9a9c4600ac50054e67115603540178a9c2d58295006f2a68b3d835401eaf054d164b5
  | 5, 12, 13 => 0x54e00ac14869401e2a9c2d1629500401b0d1560a5401534597c520d500766a70b560a5401d9d554e00295006aaa7331483540153752b0f22950078aa70b458c5401d985ba1164b50054d165225885401538222ca02950054a00d84d92d4015371321364b500736a6ac3b0a5401538036936645
  | 5, 12, 14 => 0x706a70b561e5401617522c962950054e00e65d0354015385ab0de2950056d16640b035401538026d1e4b50054e6a8b320a54015385ae8f22950054e008d258b9401c6a9c013e4b5007c2a71f4592d4015385a2ce64b50054e2cac14835401e2a9a2c420d500401d4ac458a54019a85a2cc8295
  | 5, 12, 15 => 0x53e00ac3c8a5401538022ca02e5006eaa7005d201401538ea6ca40d5005ca6a8b258a540153802b05c0450053a009b32035401f0b954e164b500622a700560a54015888c01580d50050a66da258a5401588eab0520d500666c2ac148354015380238962950055a168b258a5401538026ca04b5
  | 5, 13, 0 => 0x5caa700288a5401538fa2c963150054d164b170594015885ab0520d5006d6a70b320a5401aaac400520d50054e16ac14801401bca9a3d167950054e569b4792d4015389c2db0ac50054e16ba560a540153802b0c80d50054e00d9560a54015385ab06c2950054e6aac478a540153a026c960d5
  | 5, 13, 1 => 0x6eab6933c835401fad7d4e004b500766ed5380035401e6a9c2d16295006eab0ec459e5401cda9a6d1e4b50073aa68b258c54019988a3d164b50054e169b29035401538fa2c962950053a009b258c5401c0dd54e56ac500652a6ac14835401b2a9b60960d500736b153561e54015378a2c96295
  | 5, 13, 2 => 0x6bf1b53258354015395ab0c80d500766b75345835401e2a9c01120d5006eaa72b5626d40172a9c2c963150068aa7004d92d401cda9ab0fe7950078aa7006d26d40000a9c0174af4006d6e50b258a54019985ab09629500766a7004d92d401d9a9a2c521a50054dd88b3203540153802c0520d5
  | 5, 13, 3 => 0x736a6ac32035401658022cc80d5007c2a700642b1401117422c963150078b350b458a540161a9c2d166450053a17004d92d40172a992c420d50054e00af56191401afccd4c960d50054dc2c8560a57b35388ba1164b60054e00de560a5401616d3191664500666668f258a540172a9c2c96295
  | 5, 13, 4 => 0x6eaba8b3c8354017aa3a2c962950054e793956035401c4a9c2d364b50053a009b2912d401d9a9cad364b500766b1005612d40193a9a6c960d50054e009b330c57d1678031916296005ca168b3212d401e2a9cd5162950054d909b25859401116c319165050054e00c3578a5401d1b91e4960d5
  | 5, 13, 5 => 0x562009b258354015380315582950054db48b25885401437522c962950078a9d004d835401d9e6d4d364b50044616e84592d4015385a2d006450076733114592d40153803a4962950054e50ac14835401d9dd56d160d50067aa68b258a540176a9c01740d5007c29d0b4592d401998222c96295
  | 5, 13, 6 => 0x445d08b2912d40153802e862295005fea68b258a540153459606229500736a6ac4003540153802b8520d5006bea70025811401c1ac40116805005caa705258a540000a940158294006ea9a8b3c859401eea9c01364b50078e00e8258354015388c2d58295005e2a6da560a54011174388960d5
  | 5, 13, 7 => 0x72aa6ac14835401e288ba1160d5006eac2ee4592d401eaa9ab0520d500766c2e84592d401d9e0d4e009b50054d265714835401538032158295007abb3534d8354015385a2cc83c5007673333258a5401eba9c2d164b5005eaf0ac14835401baa9ab0f22150054e009b2a035401e2dad4e16295
  | 5, 13, 8 => 0x54e00bc5d12d4014e4592c420d50078aa70b45991401588026d16525007c2a70b4d92d4015385c01742950054e850b560a54014e85a2c962950056200c64d949401998022c962e50053a168b258c5401bcac22cf20d50054e16d04d92d401d9a9a2c4a0d50054d36972583540153803a958295
  | 5, 13, 9 => 0x54dd0ac4d835401baaf22cf20d5006eab10b4d9e5401a3a9b21582950054e56c8560a5401baac22cf64b50054e72ac478a540000a9c11364b40054e1a8b258a5401faa9ab05216500667108b258a5401eaa9a2cf44b500445b0c74592d401538026c9608500766a70b4592d401afa9c013e4b5
  | 5, 13, 10 => 0x6eaa72c85ab1401bab922cf21a5007671b58458a5401117522c960d500736a6c8560a54015380335740d500706a72b560a5401528026d164b50054e3a9b258c579b676c33d162960054e169b3203540153802e8a42950059e008b220a54015280319364b5005caa735258a54015380321749b5
  | 5, 13, 11 => 0x56d587914835401baa9ab0f60d50066600c84d92d401baa9a2cfa0d5007c2a70b6c2b14018da9a2ca4315005ea00da4d92d401356c31958295007eb9b53561e54017271320962950054e008d280a54015385a2ccc315006d6a71f258a5401d9ccd6116295006eacf5895a2d401538da2c96295
  | 5, 13, 12 => 0x54e3e8b3212d401eea9c2d164b50054e16ac4d9e5401538024cc80d50054db0c6560b9401bda9a2cf20d500002a73b560a50015385a6c962950054e8d0b560a54015385ae9164b500561d08b290a5401534692c521650054e3b0b4d92d401baac40126795f559db0c6458a580199a9a2ca4315
  | 5, 13, 13 => 0x14f4592c52165
  | 6, 0, 0 => 0x78aa72b458a41ac00cd54d164b148358015374321164b14b003755385ab096296007c2e5538012c1ac00a9b61908b3212d801538022cd84b14b0037567a9c01367960055a008b258a41ac00a9cad1652258a5801d9a9c01167a25b0038353802b0f20d60054e00d85d12c1ac00e6eeea68b258a580153802b0de2906b0039b5385a2c96296
  | 6, 0, 1 => 0x7eaa7005622c52c00fd54e00c6560a5801b5a9c00c82906b003c5cda9a2c520d60054e00ac1483400c00ecd4e00cb4583580153802e9582906b002a700560d8520d6f3d4e00d84592c52e00a9ba9d08b258a5801badad62007914b00383bba9c01162960054d16793b92c1ac000054e16d8560a5401538022c964514b0039b534594896296
  | 6, 0, 2 => 0x66600ac258a41ac00dd54e009b479e5801539ac01164b14b0031b53632b0520d60054db0d14592c52d51803618c8b258a5c01baa9ce5582906b00001729992c520d50054dd4c64592c52c00f854e00da4592d801e6a9c01162906b00383538022ca42960054e3a9b3c92c1ac00a9c0158823c8a5bb367803618c8b14b803350b8022c96296
  | 6, 0, 3 => 0x54e169b3c92c1ac00f86eaa700561e5801536c2b0521006b002e5538012c520d6006eac3588022cf2c00adb61164b1483580000a9c46168b25a80391538026c960d6006d6a700258c452c00b954e004b1883580199a9ab1162906b0037553459ec520d600636a6ac458a41ac00dd54e088b258a580199a9b19582906b0036b728012c520d6
  | 6, 0, 4 => 0x54d8c8b320581ac00dd54d164b1486980000f554d164b06a80349536c22c96296006d600da6312c52c00b94011664258358015380235164b14b002a70b6c26d164b60066ea68b258a41ac00dd5618c8b3c85980153803191a4b14b00375534d9e4961660054e00e86d12c52c00a9c01364b0703580161a9c01166406b00200e26422c96296
  | 6, 0, 5 => 0x5caa72b258a41ac00ccde1164b148358015380369164b14b002a700632b05204600586a7004592c62c00f853a008b25835801baa9c01587f14b00375588022d007960054e270b4592c1ac00e2562008b3c8a58014f80319164b14b002a700459909631600712a7004d92c1ac00dad4e1700258a580199a1360962906b002f5007412c520d6
  | 6, 0, 6 => 0x6eaa700561e452c00dd562008b3c8f1801bac454d164b14b0033f338012c520d600736e553258a41ac00803698c8b3212d8010075321164b14b0037567a9c2d16796006d6a7002912c52c00a9c4600ac148358015380319165014b00375538022c962e60054e00ac458a408c0088c01d08b25835801538022d006406b003755395a2cfe0d6
  | 6, 0, 7 => 0x53a008b258c41ac00a9c01a09b25835801538022cc85225b002a72b6d22c9629600766a7007412c1ac0099c01d04b148358010b7422c962906b002a7005623c962960054d264b148581ac00a9c0116641e035801e2dad4e002906b003a9007412c520d60053a00e8258a41ac0085b618c8b320a5801afa9c01364b06b002a70b8022cc84b6
  | 6, 0, 8 => 0x6eaa72b561e452c00ecd4e008b258358015385a2cf44b14b003c5538022cc80d6006eaa7006426c96c00f854e009b25835801cda9b69164b14b003f7538022c962960054e8500560a41ac00a7401164b14835801baa9cf9164b06b003755349a2cf20d60078b75588022cf2c00ddeeaa700561e5801d9a9a2cf21606b003755385c0158796
  | 6, 0, 9 => 0x42dc4d86312c52c00a9c01364b218358017280321164b14b003759aac22cf24b60054e00c74592c52c00a9c01be9b258358016c803a0962906b0039bbaa9ab0f2296006eab1004d9e41ac00d1c458c8b258358015380321166414b0037553802b0f2526006eaa72b5622c1ac00dd54e00ba4d9e5801538022c962905b003755395b19580d6
  | 6, 0, 10 => 0x7369c8b258a41ac00a9c01364b188358011180361908b25b0037553459e4360d60054e008b330a41ac00a9ba1a04b14835801f0a9c01b0ac06b003b35395a2c960d6f454e00c64592c52e00e6d4d1680258a5801538022ccc3106b003b353802b0962960054e66ac258a41ac00a74ad164b14835801baccc01367925b002a70045934520d6
  | 6, 0, 11 => 0x54e008b258b01ac00dd54e008b3c869801c1a9c01168014b003c50b6c31916296007baa7004592c1ac00a9c01589b3c83580153a1c01164b14b002b1006c22c96316007679b534592c1ac00a9c01364b1483580153a3401582906b002a7005d22c960d60054e048b258a41ac00a9c76009b25835801536c26c961606b002a700632e8960d6
  | 6, 0, 12 => 0x54e008b331481ac00e4d4e009b258358015385b75164b14b003b3c1a9c01160d6006eea7004d92c1ac00a9c2e009b25835801f0a9c75164b06b002a7004d99c960d6007eb7553802b052c000054e16ac458a5401006c319368f25b002a700622b0520d600002a70b632b052a0099c01b0c8258a5801baa9c01c2ac14b00216d86422c96296
  | 6, 0, 13 => 0x401c4d0258a41ac00dd636a6ac148358015380361582906b00375537522c96296006d6a7006d12c52c00de54d1679148358015395a6c962906b0037599b0a2cf20d60056200ac258a41ac00dd562a68b3c8598015380361583106b002db53801e496296005caa7003212c1ac00f854e008a2583580000d7d4e004b06a803b35380361360d6
  | 6, 0, 14 => 0x5edb4c64592c52c00adb19164b1483580153742b0f22906b0037553459ec96296006eaa72d95a2c96c00a9c4600e825835801cda9a6c962906b003e15399c00960d6007c2a70b4592c1ac00a9c75d04b148358019988a2c962906b003c553803211629600562008b3c94852c00a9d3e008b258a5801baccd4d582906b002a7004d948960d6
  | 6, 0, 15 => 0x54db08b258a422c00a9c2d8c9b4592d801bab3d4e568b14b002a71d4592c520d6006eaa68b320581ac00a9cadb0ac148358015385b61166414b00227116c319164b60071ea700561e452dcda9b619e8b258a5c01538ea2c963106b002a7004592c882960054e00da4599096c00dd54e008d258a5801528022cf24b14b00200e85622c520d6
  | 6, 1, 0 => 0x7676b538012c1ac00e6d4db0ac1483580199a122c962906b0037553802b052046006ea00e8600a41ac00dd54e00ac3c991801b5a7400962906b002a7004512c520d6006eb330b459e496c00a9c01b0af560a58015371319364b06b002a7006c2e9360d6006eab15395a2c96c00b0ba1164b148358015388c01164b06b003754f8022c96296
  | 6, 1, 1 => 0x6eaa72b802b052c00ccc01b09b25835801c4b9400962906b002a7338012c520d6006eaa72b459fc96c00a9c2d164b14835801536c335166406b003b3538022c2c0d60054e6700258c41ac00dd586a700561e58015385a2c963106b002e50b6c22c9629600722a700561e452c00dd54e008b280a5bd5536c319164b14b80375586c33516796
  | 6, 1, 2 => 0x6ea9d00561e41ac00a9c2dc4d8258a5801baa9c0186ac14b003b3616c319160d6005caa7006412c52c00fd666a68b258a5801cda9c45164b06b003f58da9a2c96296006eae5333c8a41ac0088b618c8b29035801c4a9c01587914b0029d0045990960d60054e57114592c1ac00b0c01164b0e8358015380288962906b0037582a9a2c96296
  | 6, 1, 3 => 0x54e009b3212c1ac0000736a6ac3c835401faa9401164b14b00001536d319582950070f75588022c96c00f154e16d8458a58015385a2cec4b14b00200d8642b11629600002a7004594862a00b9401a04b14835801536c321587914b00001d9ac40116295006668c8b258a41ac00a9c2dac8b258a580000a9ab0521606a80333466312c520d6
  | 6, 1, 4 => 0x78aa6fc458a41ac0080369a08b258a5801baa9c01744b06b003e15380319580d6007eb7553459e42cc0080369a0c6258a58015385b2d164b14b00216e26322c96296006eb3500459e496c00a9b858cac1483580161a9c01364b06b003b30b6c319164b60054e00d84da3c96c00a9c01b49b25835801728022c962902b002c2d86422c96296
  | 6, 1, 5 => 0x54e168b258a424c00a9c013680258358015380361586406b00001baa9c2d582950054e6a8b258a41ac00ac4018c8b258c5801534da2c961606b002ed538012c520d6006eb33723c92c1ac00ccd4d164b14811801536326c961606b00387baa9c01580d60066a168b258a41ac00a9c011666258a58018da9a2c9629023003e153802b1160d6
  | 6, 1, 6 => 0x766a7006326c1ac00a9b698c9b4592d801eaecd4d164b06b002a71f6c22c96296e454e56d84592c52e00a9c01164b170a5b755395ba1164b14b802a70b7a22c96296006d6a7118012c1ac00dad4e3a4b14835801539b4cd164b06b002a700742b0520d60056ea68b258a41ac00a7401908b258a5801d9e054e008b06b002a6f07412c520d6
  | 6, 1, 7 => 0x6f2a68b3c92c52c00a9bc1164b14835801baac475167925b0037599b0a2cf24b60054e00c6560a41ac00a9c01588b18835801d9a9c01b09b25b6eac3006c33d164b70054e008b3314896c00dd5dea7003c8a5801d9a9c01368b06b002a7004d92c780d60054e348b258a41ac00a9c018cac18835801fadd54e568b25b002a700561e462296
  | 6, 1, 8 => 0x726a700561e452c00a9cf9164b14835801e2a9c01364b06b002a70b802b0f229600622a70b4592c52c00bc401d04b148358015385a2cfe7925b003755b4592c520d6006ead1588022cf2c00e06eaa70b4592d80172a9c2db04b14b0000199802b0520d50054e3a8b3212c1ac00dad4e164b1483580000803a9164b14a802a7005622c520d6
  | 6, 1, 9 => 0x766a6df6322c1ac00a9cad588b14835801f5a9a2cf24b06b00286d86422c962960068ea6c6560a41ac00a9cad8cac148358015399c00c84b06b002a70b6322cc8296ecd4e22d86322c96e00a9c2d1664258358015380321364b14b00375538eab0f20d6006eaa70b4da2c96c00a9a2ca4290b035801baac4ce007925b003755885a2cf24b6
  | 6, 1, 10 => 0x6eb5553801e41ac00e6d4d588b14835801ba803a1804b14b002a68b258a44a0d600736a6c6560a41ac00ac401b09b25835801d9a9ba1162906b00001538022cc83150054e00af5622c52c00a9c01749b4583580153802b0520d00b003f5538026cf24b60054e00c657ab052c00a9c018cba4d835801116c319164b18b002a700561e4a4296
  | 6, 1, 11 => 0x766a7006c3341ac00a9c01b0c8560a58011185b618c8b25b00333004da2c960d60066600c64d92c1ac00ccd4d3679258358017271318962906b0039b53459e4a40d600636a69b3c92c1ac00bd42db08b258a580153459e4ae2906b003754d8022cf2296006eaa6fc459e41ac00dd54e16ac3c8358017285b19164b14b002a7208022c960d6
  | 6, 1, 12 => 0x7ea00e84592c52c00ecd85b0c64592d801d9a9c2db08b25b0039b536022c962960054e888b258a41ac000054e008b321494014e85b61164b14b00200d8682b0520d6006eae5333c92c52c0088b618c8b2912d80172a9c00962902b0000153802b11e2950054dbec84592c52c00f1c01b0c62583580111713618c4b06b00375afa9c00f20d6
  | 6, 1, 13 => 0x78aa70b6322c52c00ac54e008b258c58018d7422c962906b002a700459fcc80d60054e00ac410a41ac00a9a2c9631148618017880361904b14b00222d86422c960d60054e23006422c96c00a9c01367925811801baac401167f3cb002a71d6422c962960078a22d86322c1ac00a9ce5164b148358015385b89164b14b002a7244592c520d6
  | 6, 1, 14 => 0x54e008b3f92c62c00a9c01368f4592d80000ecd4e00ac14a800015399ab0520d5007c37553802b01ac00dd56e008b3c835801c9a9b21164b14b002a7006326d1e4b600666008b290a41ac00c754d164b148358015399c01904b14b002a70b6422c962960054db0c65626c1ac00f054e008b14835801baa9a2cf21a06b002a70045998c84b6
  | 6, 1, 15 => 0x666168b3c92c52c00a9c01164b1a8358015345990521606b00375588022c963160054e008b401fc1ac00dd5611679148598015370319164b14b00375534d92c2c0d60054e009f4d9e496c00a9c2db09b258a5801536c351582906b0030b534592c520d60054db08b2a0a41ac00dad4e00ac14835801cda9c01367925b003835385a2c96296
  | 6, 2, 0 => 0x54d164b188a42cc00a9c7d8c8b258a5801d9dd54e009b06b0038900741e4520d60076781538022c96c00b922c96290b0358015397c00962906b002a7007612c520d60054e00ac459901ac00a9c01b4ac3c8a58015380319586406b002b0d86322ca4296007c39b53459e496c00dd56200ac459e5801007422c9629023002cf538022ca4296
  | 6, 2, 1 => 0x601d08b258a41ac00e6d4d167f258a5801d9ac401167925b002a71d6c334520d6007d6a7004592c1ac00ecd4e00c64d92d801daecd4e008b14b0000158802b0520d50054e008b258b41ac00a9ba11e8b258a5801baa9c01582906b002a4d86322c9629600696a7004d92c1ac00a9b698c8b320a5801baa9c01583106b002a7006ba2c96296
  | 6, 2, 2 => 0x54e168b258a42cc00b94cdb04b14835801d9b9401162906b002e55385a2c9629600635b0c84592c52c00e6dc9167925835801538023d165214b002e55385b1896296005c9b4c64592c52c00a9b19224b14835801baa9a2cf4790b3002a70067ab0520d600002a7004d9481aa00dd666667925835801d9a9c01368b25b002a7334da2c960d6
  | 6, 2, 3 => 0x736a68b401e41ac00dd54e56ac14835801baa9b01161606b003755385a2cc829600766a700561e41ac00a9c4616d84592d801faf854e008b25b002a71185b618c4b600736a68b3c92c52c00ccd4e009b25835801116d3618c8b25b0029d00561e4520d6006eae5006012c1ac00ecd4e008b188a58018da9c01364b06b002a7004595c520d6
  | 6, 2, 4 => 0x7377753459e496c00e6d4e168b3c92d801baa9b619eac14b002a7004593c520d6007c31b534592c1ac00e6eeaa6ac148358015380254962906b003a353459e4962960054e008b4292c1ac00e254e00c014835801baa9c015eac14b002a68b2912c521660042db0c65622c52c00dd54e00ba4d835801488022c962906b002a736801e4960d6
  | 6, 2, 5 => 0x6eaa70b561e496c00dd666009b25835801baa9bb9164b14b000015389c2d164b500562009b4592c1ac00dd54e00ac3b0a5801faa9c01d04b14b003d5536c22c960d600766a6e84592c52c00e6d4d16791e035801baa9cad167a25b003b3bba9c01162960056200c64d92c1ac00dd5ca168b258a5801e2a9a2c521606b003e199a9a2c960d6
  | 6, 2, 6 => 0x766a70066a2c1ac00a9c0190ac458a580199a9ba0962906b002a7004592c700d60070777538022cf2c00fd54e008b258c580153459907e2906b002a7005d12c520d60054e00c8632b052c00c6d4dd04b14835801538022cdc4b14b002a73345948520d600666008b320a41ac00e6d4d16792912d8019fccd4c962906b002f4e26312c520d6
  | 6, 2, 7 => 0xdd59e56d86322c52e00a9c01849b258358000085ba1164b14a802a6da6422c9629600666008b258a412c00dd54d16790c03580199b91e4962906b00345536322c962960078b9b53459e41ac00fd54e008b258a58011171319164b06b002a68b411e42c0d60070ea700560a41ac00dd6bea7003c92d80153802e9587906b003c5536d31916296
  | 6, 2, 8 => 0x561d08b258a41ac00dd54d167b3c8358013371318962906b00333534592c520d60054e009b3d1e496c00ecd4e16c64592d801baa9ce5587906b0031b534592c520d60054dd4da4592c52c00ccd4d164b18835801998022c963114b003e1538022c960460053a16c64592c52c00a9c019c8b258a5801c1a9c0116792930031b534592c620d6
  | 6, 2, 9 => 0x54e168b3592c52c00fd736a68b258a5801538026c960d01b002a72b45a08960d600736a6e14592c52c00a9c01809b25835801538022c962b06b003330b8022c962960054db68b258a41ac00ac401165214835801baac54e00ac3cb002a7007412c520460078b755385a2c52c00bc401908b258a5801faa9cad164b14b002db538012c520d6
  | 6, 2, 10 => 0x71ea700560a41ac00a9c2d8c9b258a5801538022c96290230037553802b0fe79600666008b2912c52c00a9401164b14835801538023d166414b003b1534592c520d600782a7004592c52c00dd54d16792586980172a992c521606b003815385a2c9629600002a7004d9901aa00ffd4e008b258a5801538026d064b06b00375538026d1e4b6
  | 6, 2, 11 => 0x6eaa700561901ac00e6dcaa6792583580172a9b698c4b14b002e50047a2c9629600002a7004d92c62a00a9b618cac188a5801e2ccc01162906b002a711802b0f20d6006eaa68b3c8581ac00ca54d1679258a5b935395b19164b14b803b367a9c01160d60054e3aac3c8a41ac00a9c2d368b258a5801538022c964606b002b10b459e496296
  | 6, 2, 12 => 0x54e00ac148381ac00a9cad164b1481180180a9a2c962906b002a70b561e4520d6006aaa7003c8a41ac00dd54e3e8b258a58017ab9318962906b002a6df66a2c520d6006eab10045a0096c00e454e00ac148358015398a2c962906b00200d86322ca43160054db48b258a42cc00ecdcaa70014835801bac454d167925b0039bb5a99e496296
  | 6, 2, 13 => 0x561b0c84592c52c00ecd4e008b320a58015399a2cc82906b0039b534592c5204600736a68b3c99096c00a9d0d908b258a58015385b61588b14b003755899a2cf22960076775538026c96c000054e17004d92d401c4803a0f24b14b002a70b6c31958296006eaa6ac3c8a42cc00a9c013e8b258a5801cedd54d164b14b002a7488012c520d6
  | 6, 2, 14 => 0x539164b148581ac00007c2a70b4592d4017299b18962906b0035553802b0520d6005e9b4c64592c52c000054e009b2912d40158a9c01364b06b002a70b4592c642960054db0c65614852c00e6d86a68b3c92d801baa9c01588006b003755395a2c960d6006eae5538592c52c00d7d4e00d825835801538eb35162906b0038953802b0520d6
  | 6, 2, 15 => 0x54e009b258401ac00dd54e56ac258a5801c0a9c01167918b003c5538023d162960054e009b3f92c1ac00a9b6190ac148358015388c2d8c8b25b002a7334592c6229600003c5538026c1aa00ecd4d164b0b035801fadad4e004b14b00383538022cf264600766e5004592c52c00b94cd164b14835801cda9cad164b14b002f55385a2c96296
  | 6, 3, 0 => 0x54e9d0b4592c52c0099b698c8b258a58015380341582906b0039b4e459e4960d600539b4c64592c52c00a9c01746425835801a580369164b14b00375588026c960d6004d9b0c64592c1ac00dae66a64b14835801c4a9c01804b14b00333728012c520d6006d71b53258a41ac00ecd4e008b400a5801e3a9c01164b06b002a70b4592c521d6
  | 6, 3, 1 => 0x70377538022cf2c000054e168b258c54015399b88962906b6eacf006c33d162970054e008b250a41ac00f8401d08b258358015399c2d164b14b0039553459e4962960054e4c8b258a41ac00a9c01367925835801eaa9b19164b06b002b10045990520d6007eaa7004599096c00ecd3a008b14835801eaa9a2cf24b14b003a95385a2c96296
  | 6, 3, 2 => 0x66600da4592c52c00a9c4e008b258358015399a2ca44b14b003f5baa9c015879600666a68b3212c1ac00a9a6c96290b03580000a9a2c962106a8031b5345990960d60054d8cac148481ac000054e168b258a5401baccd61167925b00375538032158296007c2a700560a41ac00dd54e008b3d835801538026c963906b003758dac22cf24b6
  | 6, 3, 3 => 0x767755385a2c96c00dd54e5c8b258a580153802b1364b06b003c5d9a9c01162960054e569b3c92c1ac00f154e668b14835801536c240962906b0036b538012c52046006ea9d0b4592c52c00a9c01bacb25835801538037d582906b0037553459e4341660054e168b258a404c00e0eeaa72b4583580167a9c75162906b002b1004592c62296
  | 6, 3, 4 => 0x56217004592c52c00ecd4e009b14835801cde1d4d164b06b00200e84592c620d6006eb2353459e41ac00b654e168b258a58019988a2cf24b06b0033f004592c520d600401b0c64599062c00dd6d6a6790b035801baccd4d587906b0037599802b0f22960054e008b3412c52c00a9c015843148358017880340962906b003758da9ab0f20d6
  | 6, 3, 5 => 0x54e00af458a41ac00a9c01b08b290c580199999e4962906b726a70067a2c962970054e00d86314862c00de54d164b14835801538022cc84b023003b35880361162960054e008b258a40ec00b954e008f258a5801e2a9c010e2906b003ddd9a9c01160d60054e3b00560a41ac00a9b6158290b035801007422c962906b002a700560c4520d6
  | 6, 3, 6 => 0x78ab100458a41ac00dd54e169b258a580000a9c01b49b25a802a6e85612c520d60054db4d8632b052c00ddd4e00ac148358015385c01582906b002a7005619c520d60054e3e8b290a41ac00803618cac478a58015380290962906b002a7006c32cc80d60054e008b258e852c00a9c01167a258c5801d9ccc01164b06b002b1004594896296
  | 6, 3, 7 => 0x54e00ba4d8a41ac00bd3618cac148358015380385364b06b0037562ac40116796007c200d86422c96c00bc5c9b04b148358015380a2c962906b002a7004d9b4960d60054ea10b4592c52c00803618c8b32149801e7a9b61164b14b00375b5a9cac960d6005aa008b258a41ac00e4d4e00ac148358017280300962906b0039b536c2b0f20d6
  | 6, 3, 8 => 0x6eab1006ea2cf2c00ecdcaa700258a580172a9ccc962906b00333536422c9629600002a7354592c52a0088b618cac458358018da9b21164b14b0028d006422c9629600766b0d86322c96c00e254d16790b035801bba9c01167a25b000019a85a2c96295007eaa7004d92c1ac00a9cd6668b258a580153802b0a42906b0038972801e4960d6
  | 6, 3, 9 => 0x4cdb0c6560a41ac00a9c2d8cac458a580000a7401364b06a8029cd8632b0520d60054e16ac3c92c52c00ecd4e3a8b14835801d0a9a2cf24b14b002a7006ea2cc80d6006eaa70b6c2b052c00ccc01364b14835801548022c962906b002a7466c26c960d6005e600c84592c52c00cd561164b1483580153803758c6406b002a72b459e896296
  | 6, 3, 10 => 0x7c2a7007412c1ac00ecd4e670014835801eaa9c01164b14b00001b5a9c2c9629500702a700459e4c8c00ecd4e168b14835801bab94cc962906b002a7336d22c96296006bea7004592c1ac0080361908b258a5801d9a9c011e8b25b0035f5380318960d6006d6a700250a41ac00a74011e8b258a58015371319582906b003b3536c319580d6
  | 6, 3, 11 => 0x54db0c85612c52c00bc42d8c8b258a58015385b35164b14b003fd538022c96296006eaa733561e452c00a142db08b258a5801538026c960d023002a704459e4962960000222e84592c1aa00dd54e230b4592d801539cab0f22906b00333006c2b0520d60054e068b258a41ac00803a9b08b258a5801539cc74962906b003895395a2c960d6
  | 6, 3, 12 => 0x7669d004592c52c00a74cd164b148358015380361166418b002a7004da3c962960067ea700258a41ac00a9c01b0c6320c5801b5803a0962906b00379538022cf20d60068ea7004d92c1ac00a9cae009b25835801eaa9cad164b14b003d5baa9a2c960d60054db0c65d2b01ac00dd54e009b3c8c580000a9c2d166425a803e1538022c960d6
  | 6, 3, 13 => 0x401d08b3212c1ac00a9c011679258b9801f0a9cad164b06b0000153802e8520d5006ef75538026cf2c00a9c013e9b2583580153803a0962906b00001baa9c2d5879500736a7004d92c1ac00ecd4e668b258358015880369164b14b003d5cda9a2c962960066623004592c1ac00ed54e008b2583580153459e496290d3002a7007412c620d6
  | 6, 3, 14 => 0x54e00d863190a4c00fd54dfe8b258a5801538fc75164b14b00375738022cf24b600586a700560a41ac00a9b8d8c8b258a58015380361588f14b002a7006d2b0520d60054e008b258a41ac00f8736a68b2583580188a9a2cf24b14b002a70056190520d60054e008b258c41ac00cccce004b14835801136c319164b14b003330b4592c520d6
  | 6, 3, 15 => 0x2a71d4d92c1aa00a9cad164b18835801c0a9c01367906b003b35880319162960054d588b148581ac00ecd62008b2583580153802b0963114b003b3538026c962960054d8cac148581ac00b3d4e168b258a58011385b618c8b25b003d1536322c962960054e00d845990a4c00803658c8b258a5801baada2cf24b06b0037753459e42c0d6
  | 6, 4, 0 => 0x6eaa700561e8f2c00e754e168b258a580153802bd164b14b002a7118023d164b6006eab10065a2cf2c00a9c751e8b258a5801baac401808b25b002a7006322ca43160054e00ac400a41ac00a9cad164b1483580153a1319364b06b002a71f85a2c962960054e00c84d9e496c00a9c45b0c656035801538022ca62906b0037553459e82c0d6
  | 6, 4, 1 => 0x54d268b258a41ac000054e169b25835401cda9ab1167906b0036b006c32096296006aaa6d8630a41ac00a9c2e00ac258a5801536d319588b14b002a71f459489629600736a6c6561e41ac00dd54e168b3c8c5801cda9a2c962906b002a70065a2cc80d6000037553459e434a00e0d4e009b3c92d801cda9a2c963106b0037553459e496146
  | 6, 4, 2 => 0x7c36b538012c1ac00a9ce600ac14835801e2a9c01582906b002b10045a08f24b600401b0c84599096c00ac401364b1483580153802b0a44b14b003f9538022c9629600746a68b258a41ac00dd54e00c0560358015399c011e4b14b002a70b47a2c9629600766a7006c2b052c00a9ccdb0ac14835801bba9cad164b06b002a700560f0520d6
  | 6, 4, 3 => 0x766a7118022c96c00a9cce228b2583580178a9c2d164b14b003b3538ea2c962960054e188b258a41ac00bc3698c8b258a5801536d335164b14b003755385ab1162960054e008b258f852c00a9c12008b258a5801534595c962906b00335004592c520d600401d0c84592c52c00dd54e16c6560a580153a142db04b14b002a6c64592c52136
  | 6, 4, 4 => 0x54e008b258a434c0080361a28b258a5801d9a9cce004b14b0031b53561e4520d600766a70b4592c52c00803a98c8b258a58015380361365206b002a6ea459e4962960054e00ac411e41ac00ac401b0ac14835801cda9a2cec4b14b002a7044592c520460054d164b1486c1ac00fd54e00ac3c8a5801bad7d4e004b06b00200ea7422c96296
  | 6, 4, 5 => 0x5623a8b258a41ac00ccd85164b14835801c1a9c2d167925b002a70074190960d60054e168b3792c52c00006eaa72b560a5401b5a9c00962906b0036b538012c620d60066600ac458a41ac0000766a68b0b035401538b22c962906b0033300632b0520d600666a6ac3c8a41ac00dd54e009b3c991801538026cf44b06b0037553802fc96296
  | 6, 4, 6 => 0x54e00d94592c52c00a9c2d164b1b0a5801539aa3d164b14b002a7006cb1896296006eaa7004da00f2c00a9c018c8b320c5801baac401167925b0029f00459e496296006eab68b3c8581ac00d2401b08b258a580153459e4c81606b002a7004592c5c04600622a7004592c52c00fd445b0c64592d8015888c01164b06b002a700469e496296
  | 6, 4, 7 => 0x51a16c64592c52c00e06eaa72b4592d80194a9a2c962906b003b358a9c0116296006ea9d004d9e41ac00e6d62a68b3c92d801f085b618c8b25b002a700459e4a0296005626700258a41ac00dad4e564b148358015885a2c962906b0039b67a9a2cf22960054e168b258a400c00a9c4e16d84592d80153802b0f229023002a70045990960d6
  | 6, 4, 8 => 0x54e00de4592c52c00e6d4e00ac3c8a58010b74361164b14b002a72b45990960d60051db0c64592c52c00a9c01588f458a58015380369584b14b002a7006ea6c960d6006eaa72b4da2c96c00a9c018cac478a5801cda9a2cfe7925b003755895a2cf24b600002a7005626c1aa00a33898c4b14835801baa9c01587906b0039bb5a992c520d6
  | 6, 4, 9 => 0x42db0c64592c52c00dd54e56ac3c835801baa9c01165218b00216d86322c9631600736a68b3212c1ac00bd54d8cac14835801116c319164b02300375537622cf20d60076775588022c52c00f854e00c84592d801e2dd54e009b3cb00389007412c520d6007377558459e496c00a9c018c8b32149801baa9ab0521606b002a6e16422c96296
  | 6, 4, 10 => 0x706a700459901ac0088b698c8b258a5801cddd54d587906b00375658022cf20d60054e00e86412c52c00a9ca1164b14835801baa9b698cac14b00383baac401167960054d1657148581ac00bc3618cac14835801536c335582906b00001588022ca4295006eaa70057ab0f2c00e1eeaa7004d835801c0a9c01367925b0037553803011e296
  | 6, 4, 11 => 0x54dccc6560a41ac00ecd4e00c6560a58015399b19582906b003b353802b0960d600002a5004592c52a00a7401584b1483580153803a9d04b14b0034b53802b0520d60054e230b4592c52c00bc54db48b258a58015380361366406b002a7004612c520d6006eae50b459e496c00a9c01164c1483580000a9ba1582906a802a70062a2c96296
  | 6, 4, 12 => 0x666a700560a41ac00c6d4e00ac1483580153803a9164b14b00395534592c520d60054e00d84d92c62c00f554d164b1483580153802e8f24b06b002a7006422c96296006eac2d867a2c96c00dd54e168b401e58017abc22c962906b0037553459e49621600401d0d0258a41ac00ecd4e00ac458a58015399ab1162906b0039b5345a00960d6
  | 6, 4, 13 => 0x56200c6560a41ac00dad4e006425835801baac40116790b3002a6e84da2c960d60054e00ba5612c1ac00a9c2e00d84d92d801a3a9b21164b14b002a72b6422c96296006eb6b58801e496c00fd54d164b148598014299b60962906b000015385ab0f22950054e850b4592c52c00dd54e168b3c8f1801426d319164b14b00383538022d000d6
  | 6, 4, 14 => 0x4d5b0c64592c52c00fd736a68b3c92d8015380361365225b002a7004da2ca40d60054e008d258a408c00dd54e590b4592d8015380319365206b0037599802b0520d600736a6c84592c52dcda9ba11679258a5c01e2dd54e168b3cb002a700459902c0d60054e00d64d92c1ac00ac401588b14835801c1a9cad164b14b00375007522c96296
  | 6, 4, 15 => 0x7671b53458a41ac00a9c01165014811801c7a9c01587906b002a6d86322c962e60054e8d0b4592c52c00a9d1a16c6258a580000a9b6190ac14a8028cda6322c962960078aa7006c26c1ac00dd59ec300459e5801538026cec4b06b003755385a6cf20d60056d1679258a41ac00dd54d167b25835801faecd4e008b14b003e15385b61164b6
  | 6, 5, 0 => 0x54d164b1485808c00dd54e00cf4d92d8015385b11164b14b002a700561e8f22960061ea7004592c1ac00a9d1db08b258a5801538032d364b06b00200e26326c960d60054e008b350a41ac00dd56257004592d801baa9c01166418b003b399a9a2c520d6006eacf5395a2c1ac00a9c2d368b3c92d801616c319166406b002a7467112c520d6
  | 6, 5, 1 => 0x54e009b258481ac00dd54e5700560358015388c01584b06b002a700602b0520d60073b7553459e496c00a9c2db08b258a5801538eab0962906b003754e8026cf24b600585b0c64592c62c00a9c2db08b258c5801baa9c7d167925b002a6e845948520d6006eaa700499e41ac00a9c4e16c64592d801c4ac401167925b0036b0b6c31896296
  | 6, 5, 2 => 0x42dd0c64592c52c00dd54e008b32149801bba9c2d167914b0037572a9c2cf24b60054db0c84da2c96c0085b618c8b3212d801c4a9c01587906b003755395a2cc82960054e008b3492c1ac00a9c01e89b2583580178a9b61582906b002a7005620c520d6006eaa7005623c52c00a9c0158290680d801536c22c962106b0037582a9a2c960d6
  | 6, 5, 3 => 0x6bea700258a41ac00cce35164b1483580000a9c01583114a803755385a2cf42960054e00bd258a41ac00dd5ca568b258a5801537fa2c962906b00375117422cf24b600003755b459e41aa00dd54e00c356035801537e22c962906b002a70b5612c520d6006d6a7006412c52c00d554e004b14835801faccc01164b14b003a1534592c520d6
  | 6, 5, 4 => 0x702a7004592c62c00a9c01b4d84d92d801538026d166406b003b3baa9c0158296006eaa733560a41ac000054e1700560a5401538222c962906b002a7006326cc80d6006eab1004da2cf2c00a9d42009b3c92d801baa9c011680293736a6e16322c962970054e00c84599096c00e1eeaa7004d92d801c0a9c01166406b00381baac40116796
  | 6, 5, 5 => 0x66a16d84592c52c00a9c018c9b258c5801728026d164b06b002f5006c26c960d600666008b258a408c00007eaa7004d92d401534d9e4961606b002a70045998960d6007eaa6d8632b052c000054e00ac290a540158a9c01582906b00001f5a9a2c960d5006eaa7005d1e452c00a9c01164b14815801538022c962907b003e153802b0f20d6
  | 6, 5, 6 => 0x6eab0df6322cf2c00803c1d04b1483580153802b0fe2906b000018da9a6c960d50050db0c64592c52c000054d165714835401e2dd54e568b14b002a7356c22c96296e458600d8459e496e00dd53a168b3c92db7561803a1167925b802a68b258a4340d6006eaa68b3d8581ac00a9c01368b258c58015380345164b14b002b100459e496316
  | 6, 5, 7 => 0x6eab100560a41ac00e054e568b258a580199a9a3d164b14b002a7004592c820d60054e008b258b81ac00a9b7d8c8b3203580153a3369164b14b00375587422cf229600636a68f4592c52c00fceeaa68b3c83580153802b0521006b002a7466d31896296005ee00da4592c52c0000666a69b258354015b8022c962906b00381bba9c01164b6
  | 6, 5, 8 => 0x692a7004592c52c00dd54e3a9b3c92d80153802b0f22906b002a700459fcf44b6005ea8c8b258a41ac00dd54e009b2903580188a9a2c962906b0037577a9c00f20d60054e17004da2c96c00bd5198c4b1483580153802b0f23106b0029d006c26c960d60054e17006326c96c00ecd4e009b3c835801006d319368b25b002a6e845990520d6
  | 6, 5, 9 => 0x7eaa7334592c52c00a9b618cac14811801f0a9c2d8c8b25b002a6e84592c622960054e00d8669901ac00a9c01368b2912d8014f6c319164b14b0036b5385b6096296005c9d08b258a41ac00a9c018c9b2912d80153802b0722906b0037953459e4960d600401e08b258a41ac00cfdc9164b14835801536c3191a4b14b002a7007126c960d6
  | 6, 5, 10 => 0x54e00ba4d9e41ac00a9b191655148358015395ab0f22906b002a70b459e4c82960054e008b290c452c00a34cd8c4b148358015380321364b06b002a7368026c960d60078aa7004da2c1ac00b9401165214835801536c319165014b00387baa9c2d164b600445d0d84592c1ac00f154e00c64d835801bba9c01587906b00001538026c96045
  | 6, 5, 11 => 0x6ea00e86012c1ac00a9ba1c44b14835801cda9ab0f22906b003755389c2d164b600712a700479e452c00a9c39164b14835801116c319164b06b003b3007422c520d60054e16e84592c52c00ece66a68b258a5801c1a9c01364b06b002a70b6c22cc84b6006eaa700561e81ac00a9c015eac3c8a5801baa9a3d16790b3003b38da9a2c96296
  | 6, 5, 12 => 0x54e168b401e452c00a9c01b0ba14835801cda9a2cf47925b002a70b6322c962960054df28b258a41ac00a9c01164b15035801537422ca44b14b00377538022ca4296006eaa70b6c2b0f2c00ccc0136792583580000a9c013e9b25a802a70b6322c963160054db0d04d92c1ac00dd54e008b40191801bab954e564b14b002e50b459e496296
  | 6, 5, 13 => 0x54e00ac368a41ac00c6d61164b14835801558022c962906b6eac30070b19164b7006eae5333c92c1ac00a9ccd164b14811801baa9cad1e8b25b00001538036958295006eab1538026cf2c00a9b61908b320a5801ba85ba1164b14b003c5537422c520d600003330b4592c52a00fd562008b258a5801d9a9c01167a14b002a6c64592c420d6
  | 6, 5, 14 => 0x54e3ad84d92c1ac00a9ba9164b14835801534592c521806b002a7004d92c2c0d60054e168b258a402c00a9a2c96310c03580178a1360962906b002e5538026c960d600003b3588022c96bcdb3b618c8b3c8a5c01faa9c01582906b002e4d86422c962960054e00e1560a41ac00a9b618e8b258a580199ac22c962906b0039b536022c960d6
  | 6, 5, 15 => 0x3b353802b01aa00f854d164b0b035801baa74ad164b14b002a68b3d92c520d60054e5b2b4592c1ac00a9c01368f3c92d801baa9b6116790d3000014e802b0520d50054e8533258a41ac00a9ce5584b14835801006c319589b06b002a73699c00960d60054e590b4592c52c00dd54e009b3203580153a3361582906b003c55385a2cf2296
  | 6, 6, 0 => 0x66a16c64592c52c0085b61a0c6258a5801728022cc82906b0037553459e4e20d6006eaa7004d92c62c00cfdcaa64b14835801baac22cf21606b0037953459e42c0d60054e008d258a41ac00a9c2db09b258358015380369368b25b00381baa9c01587960054dc4d86412c52c000054e6d002583540153803698c9b25b0031b534592c52086
  | 6, 6, 1 => 0x6eaa70b8026c96c00b954e005214835801538022ca02906b003e1d9a9c01160d60078aa6d86422c52c00a9c01582906811801539ab19164b14b002a70045a10962960054e00ac3c9901ac00f854db4c64592d801baa9c01d67906b0037553802b136796005caa6e8258a41ac00a9c011664188a58010b6c341164b14b0029f004592c520d6
  | 6, 6, 2 => 0x401d08f4592c52c00ecd4e00df630358015395c01582906b002a68b258a42c0d60054e17004599052c00a74018c9b2583580000a9c0174ac06a802a7469992c520d6006d622d86312c1ac00803698c8b320a5801534592c621606b002a72b459fc960d6006ef75538026c96c00a9c2d1682258a5801538fa2cf24b14b002e5004592c62296
  | 6, 6, 3 => 0x7c3755385a2c96c00b954e1679258a5801cda9c01582906b00375538026ca44b60054ea12b4592c52c00ecd4e00e814835801baac4ad164b06b002a6e86d22c9629600766a7006fa2c1ac00dd54e569b258a580000ccdc8962906a8029d004da2c960d600766a7004d9e496c00a9c01164b1484580182a9a2c962906b0034753802b0520d6
  | 6, 6, 4 => 0x54d908b258a424c00e454db0ac3c8a58017280388962906b002a70066a2cc80d6006eaa6e8561e452c00006eaa68b3d835401538030d582906b003c5baa9c01360d60073aa70b459e496c00dad4e168b258a58017a7422c962906b002e50b8022c962960054e008b3214852c00dad4e16c6258a5801baac4019a8b3cb002a70057a3d16296
  | 6, 6, 5 => 0x54e16c64599096c00e8d4d167925835801538022cb82906b003f5baa9c0136796006eaa72b6c2b052c00e0562008b3c8a5801728022ca44b14b00381538026c960d60054e009b3592c1ac00ecd4e008b14835801baa9bd9167906b00222e86322c960d600736a68b3c92c1ac00ecd4db08b0b035801536d319164b14b003b3538022c620d6
  | 6, 6, 6 => 0x54e7300258a41ac00dd54e168b258c5801cda9ab0f24b14b003759aac22cf2296006eb1b534d9e41ac00f154e008b188a5801d9a9ba1164b06b003b3007422c96296004cdd08b258a41ac00a9c011680290a5801f0ccc01164b06b002b1004d9e4960d6e454e00e14592c52e00a73a1164b14835801e2b9401162906b0033f334592c520d6
  | 6, 6, 7 => 0x766a700459481ac00a9c0190ac3c8a5801baa9c2d588b3cb00001538eab0520d5006eaa68b258841ac00dd536008b3c92d8015364a2c962906b0033f998012c520d60053a008b290a41ac00dd54e16c6561e580000ac42d164b14a803b35395a2c520d6006eaa70b4592c52c00a9c014c4b14835801baccd4d367906b002e5536c32096296
  | 6, 6, 8 => 0x7caa7004592c1ac0080369908b258a5801e2a9c2e008b14b00345006322c9629600706a700561e452c00b9361a04b14835801c9a9b3d164b14b003b3cda9a2c520d60078a00da6322c52c00a9c01748b14835801baa9cae228b25b00333007412c520d60054e16cf4592c52c00a9c018cba1483580153a1319582906b000015388c01580d5
  | 6, 6, 9 => 0x54e00e04592c52c00bd361908b258a5801534592c7e2906b002a7004d92c640d60078aa7004594852c00a9a2cf277258a5801998022c962906b003b35385a2cf24b600401d4da4592c52c00b3d4e008b32035801998022c963106b000015385ab0520d5000035553800a41aa00a742d1679258a58015380361589b06b0037567ac40116796
  | 6, 6, 10 => 0x636a6ac258a41ac00a9c75368b2583580153803d5164b14b002a71d6fa2c520d60054e3ac64d92c1ac00f854e008f4592d801538026ca42906b002a68b258a4341660054e3adf630a41ac00cd54e168b258a5801116c3218c8b25b002f1424592c520d6005eaa7004d92c1ac00f854db0c656035801faa9c01584b14b002e55380190520d6
  | 6, 6, 11 => 0x54dd0d8560a41ac00dd54dc2c6560a58014e6c321164b14b00383baa9c2d1629600646a68b258a41ac00dd54e008b3f8c580172a9c00963114b00375536322cf21a60054e009b258741ac00dd54e00da4d92d801b5a992c521606b00333535612c520d60054e86c64592c52c00ac401b08b290a5801586c319164b18b002e7004592c520d6
  | 6, 6, 12 => 0x60200e8258a41ac00a9c2d368b25835801d4a9c01364b06b002a70b6326c960d60054e9d004d92c1ac00a9401b08b258a58015371321164b14b003875385a2c962960054e169b3c92c52c00a9c4e23004592d80153803a11e4b14b00266d86422c962960054e00da4599052c00dd54e009f4d9e5801538fc01164b14b726c3006322cf24b7
  | 6, 6, 13 => 0x2a7004d92c1aa00b9401b48b258a5801cddad4cf24b06b002a7004892c520d6006eaa7354592c52c00a9b618cac148358015345990961606b00001eaa9a2c962950054d164b148501ac00a9c01587a14835801b5a9b698c4b14b002a6d8632b0620d6006eab08b3c92c2cc00bbd4e00ac148358015399c01364b06b003759a85a2c96296
  | 6, 6, 14 => 0x54e16d8561e452c00b954e0052258a5801baa7401364b06b002a70045940962960054e22e84592c1ac00f8766a7004592d801f0a9ccd164b06b002a7004d92c1a0260054e00ac258a408c00803a1804b14835801538023d164b14b00375538026d004b60054e270b4592c52c00eced6a70014835801538023d164b18b002e55385c0096296
  | 6, 6, 15 => 0x766a7007412c52c00dd6d6a70b258a580000de54d167906a802a7404592c520d60076bb3538022c96c00e7736a68b258a58016ca9c01364b06b003c572a9c00520d60054e2300459481ac00a9c751652148358014e8022cc82906b002a6da6322cc84b60054dd4c84592c52c00e2401d07925835801baa9ab0f21606b002a7004fa2c960d6
  | 6, 7, 0 => 0x54db4cf4592c52c00e6d4d1e8b258a5801d9a9b19161606b002a73380148520d6005ea00e2258a41ac00a9c2d1652148358014e8022c963114b003b3728022c960d600736a72b4592c1ac00dd445d08b25835801c0a9c01167f06b000019988a2c960d5005ca6679258a41ac00a9cad1e8b258a5801d9b0d4e008b06b002a6d8632bd58296
  | 6, 7, 1 => 0x766a70045a001ac00d154e008b258a5801f5dd54d167925b003755395b19582960078aa7006d22c52c00dd54e56ac25835801baa9c2d166425b003e1588022c960d600766a7004592c52c00a9ccd164b14835b916780361167914beeacf007422cf22970051e16c64592c52c00a9ccd164b188358015388c2d167925b00375539f22c96296
  | 6, 7, 2 => 0x76777538022c96c00ecd4e17004592d8015385a2c9629073003d553459e4960d6005daa7004d92c1ac00a742e008b258a5801538026cc82906b002a7508026c960d6006d73300258a41ac00e1eeab100458a5801baac401367914b003895380300960d600722a70b4592c52c00a9c01baac14835801baa9cad588b14b00001999992c520d5
  | 6, 7, 3 => 0x6eaa70b45a0096c00ccc01166425835801c4a9c2d164b14b0029d00459489629600766a72b4592c52c00e054e00ac3c8a5801baa9c01742906b00327534592c520d60054e008b330c452c00a9b21164b14859801baccd4d367925b003b3538022c780d60059e008b218a41ac00dd636a69b3c92d801baa9a2cf25714b002a7004392c520d6
  | 6, 7, 4 => 0x445b0d06312c1ac00a9c018cac4d835801baa9cb9164b06b003dd538022c962960078bb3538022c1ac00e6f02a68b3c835801588022c962906b003c54e8022c520d6007679b534592c52c00dd54e00c24d835801588022c963106b002a68b3212c7e0d6006eb33723c8a41ac00a9c01364b188a5801d9a9c01165225b00375539622cf24b6
  | 6, 7, 5 => 0x6d6a7004792c52c00a9c01b0ac188a5801baa9c01167f323002870b6c22c962960076783538022c52c00a9c2e009b258a58015380351582906b003d5d9a9a2c520d6006eab6d8459e41ac00a9c01165414835801536c319368f25b000015385ab09629500445b0d04592c1ac00dd66600ac3c835801baa9c01367a3cb002a7005626d160d6
  | 6, 7, 6 => 0x7c2a70b4592c52c00bc4018c9b258358015380335364b06b002b1006322ca42960054e00df668a41ac00a9c013652258a5801538ea2cc82906b002a6e26812c520d6004cdb0d0258a41ac00ac4ad164b148358015385b41164b14b002e5538036896296006eaa7006026c1ac00dd5623a8b3c8a58015385b418c4b14b00375538ea6c960d6
  | 6, 7, 7 => 0x5ca3a8b258a41ac00a9c011e8b3212d8015385c01b0ac14b003755899c00f2296006eab10b459e452c00dd54e169b258358015374319582906b003c5538026c520d600002a7044592c52a00ced4d164b14835801cdac22c962906b002a6d8632b0c80d60054e008b258a410c00bd5ca004b1483580180a9c00962906b00001539cab0520d5
  | 6, 7, 8 => 0x51a848b258a41ac00a9c01b0ac290a58015385a2c964314b003eb536c22c960d60054e00af560a41ac00a9c46008b258c58015385b7d164b14b002a7006b2b0520d6006eaa70045a00fedbab3c01c2c6458a5c01538ea2c963114b002a73380190520d60054e168b320a41ac00b9446008b258358015280319164b14b002a6e85622c520d6
  | 6, 7, 9 => 0x7676b538012c52c00dad4e664b14835801d9b954e004b06b002e5338012c520d6005ca168b258a41ac00ccc01908b258a580000a9a2c96290d2802f5006d22c962960054e009b411e41ac00a9b619eac14835801baa9c01588f3cb0037553499e42c0d600752e500258a41ac00b953a004b14835801faa9c01b09b25b002f5006d31896296
  | 6, 7, 10 => 0x2a7004592c5ca00bc3a1164b1483580199a9b61364b06b002a70b632b0f22960054e230b8022c96c00a9d1e168b258a58018da9b61364b06b002a6d84595c520d600742a68b3c92c1ac00a9c76168b258a580111803698c8b25b002a7338012c622960051db4c64592c52c00a9bb9164b148358015385a2c963114b002a700561d8520d6
  | 6, 7, 11 => 0x4ce00da6312c52c00dd54e00cf560a58010b6d319164b14b0029d006d22c962960000311534592c52a00d7d4e007925835801538ea2ca44b14b003755899a2cf24b60054e00cb560a41ac00803898cac14835801c8a9b69164b14b003c7006c318520d600726a6c6561e452c00a9c2d588b3c8a5801cda9a2cf44b06b002a68b258a4420d6
  | 6, 7, 12 => 0x702a700459fc96c00b95b2004b14835801539b446004b06b003c55388c01160d6007677553458581ac00f154e3a8b14835801d9b0d4e008b25b003935385a2c96296007aaa7004592c1ac00b3d4e009b25835801bba9c2d164b14b002a73385c00962960054e168b3392c52c00ecd4e008b3212d8015399a2cc84b06b002a7118022ca44b6
  | 6, 7, 13 => 0x78aa733800a41ac00f154e168b14835801d9a9b619a8b06b002a6d8642b11629600002a7006426c96a00a9b6190c6560a580153803d1582906b002a7006c26c96046006eaa736801e496c00a9cce0052258a5801b5ac400962906b003755399ab0f20d60054e168b2912c52c00a9c01582909035801baa9c01367f06b003754e802b0f2296
  | 6, 7, 14 => 0x54e00ac3f9e41ac00bd54d908b258a5801bacd54d167925b002d7538022c96296007037553802b01ac00f5736a68b258358015380369364b14b002a6d86722c9629600562008b3212c1ac00ecd3a008b25835801a585b61164b14b00001cda9ab0f22950054e009b4792c1ac00dd54e009b3c835801eaa9cad164b06b002a70045998c8296
  | 6, 7, 15 => 0x562a7004594852c00ccc2db0c6258a5801136c319164b06b002a750802b0f2296006eaa7005626c1ac00dd54e569b3c835801baccdc8f24b14b002f0d86422c96296006eab100561e41ac00e1eeaa700560a5801baa9c0174ac3cb002a7006c27d364b60054db4d04592c52c00f854e00ac25835801baa9cb2568b25b002a6da6831896296
  | 6, 8, 0 => 0x6eea700459e462c00a7401364b1483580153a9401164b14b003755b6322cf20d60054e66c84592c52c00b954e230025835801538fa2c962906b002e5538e92c520d60073775534d9e41ac00a9c01b4d8560a5801cde054d167925b00200e36322c962960066616d84592c52c00bc54e009b258358015b4592c521606b003755380309364b6
  | 6, 8, 1 => 0x6eb33333c8a41ac00a9d1a844b148358015380319583114b002a7005612c620d600766b100459e452c00e6d4d368b3c92d801538022c963b06b002e5005622c520d6005ea00d8560a41ac00ecd4e009b25835801539acce004b14b003d5d9a9a2c962960054e6b0b4592c52c00007eaa700560a540153561e4521606b0039d534592c520d6
  | 6, 8, 2 => 0x54e009b3792c1ac0000666a6ac14835401958022c962906b000018da9ab0520d500002a6ea4592c52a00dd585d08b3c835801baa9c01167a18b002e5538592c520d60054e008b3c94862c00dd54e00c04d92d801c6a9c01367906b003b35880361164b6006eab1004594852c00a9c01584b14835801c1e054e008b3cb002a7005622c62296
  | 6, 8, 3 => 0x766a7006c2b01ac00a7d3a008b258a58015385c01588b14b0029d006c2b0520d60054dd88b258a41ac00a9c2e00c6560a5801006d319588b14b00375528022c9629600445d08b258a41ac00a9b698cac3c8a5801bab9401802906b002a71180369164b600722a6d8560a41ac00a9d1db48b258a5801baa9ba1582906b002a71d6d22c96296
  | 6, 8, 4 => 0x54e00ba4d92c1ac00fad4d8c8b258358015399c01b44b14b002c2da6322c962960054e16da4592c52c00a9c01364b1b03580000dd56116790b2802a72b5612c520d60056200c84592c52c00a9c2d1664258a5801bba9c011679293003755388c015879600002a7004692c52a00a9c01c4ac14835801539b401b04b06b00375538eab0f2296
  | 6, 8, 5 => 0x6ea16e8459e496c00a43a1164b14835801cda9ab0962906b002cb004592c520d600712a7004792c52c00fd54e009b4592d801baa9cad167a14b002a7005622ca4296000029f004592c52a00fd54e00c64d92d80161a9c2d164b14b0039bbba9a2cf229600002a68b320581aa00a9c01364b068018015380319585214b002a70057ab096296
  | 6, 8, 6 => 0x666a69b4592c1ac00ecd4e3a8b258358018da9a6d164b06b00333536326c960d60054e00c8560a41ac00a7446008b258358018da9b19364b06b002a6c64595c520d60053a3a8b258a41ac000054e008b280a5401427422c962906b003755385ab0f2296006eb5553801e452c000054e00ac14811401538026d047925b00375538022cf4526
  | 6, 8, 7 => 0x54d1677258a41ac00ccc01587914835801d9a9cce004b06b002a6d8682b0520d600766a70b4592c1ac00803a91679258a5801539722c962906b0029d338012c520d60053a168b258a41ac00ccdc9b04b14835b936780319167914b802a7006c2e9580d60078e00d86312c52c00e0d4e00ac14835801539622cf24b14b002a70b45a0096296
  | 6, 8, 8 => 0x54e0090258a41ac00a9c46009b25835801faa9c01165214b002a71d4d92c520d60054e009b4592c08c00a33a1164b1483580000dd54e56ac06a80222d86422c962960054e008b258a43cc00a9c018c9b25811801baa9c01367f25b00375536c32158296006eaa6d8459ec1ac00dd54e16c04592d801faa9ba1164b14b002a70b4592c78296
  | 6, 8, 9 => 0x5caa700560a41ac00a9c2d364b14835801e8a9c01164b14b003755ba9a2cf20d600666a68b290a41ac00b1c01164b14835801538022c9629053002f0d86812c520d600636a68b290a41ac00a9c011679320c5801c4a9c01367906b00375538026cf24b6006eaa68b3c8a434c00a9c01c68b258a5801babb54e007906b003c55385a2c96296
  | 6, 8, 10 => 0x54e85004d92c1ac00a9c4600d8560358015399b40962906b002a700459c09629600002a7005d12c1aa00a9c75b0ac14835801538027d368b25b002a70b45a08f24b600509b0c84592c52c00ac42db08b258a580153803193e9b25b0039b588022cf24b60054e870b4592c52c00a9c0158290b035b755388ba1167925b8039b67a9a2cf20d6
  | 6, 8, 11 => 0x54e008b3c990a4c00e6eeaa69b3c92d801aaa9c01b02906b002a7004992c520d60054e00da5622c52c00dd666228b3c92d801cda9c01587906b0000000a9c2d582940054e00da632b052c00ecd4e008b3f83580153802b0c84b06b002a7005623cf22960066616c64592c52c00a9ba1164b14811801baa9cad367925b0037558802b0f24b6
  | 6, 8, 12 => 0x6eac2e8459e496c00a3361908b258a5801c1dd54e009b3cb0038d538026cf24b60054e90e8258a41ac00e9d4e008b258a5801bacccccf24b14b0039fcda9a2cf24b600766b1006322c96c00a9c76228b25835801cda9a2cf26414b0037553802b062296005e2e500258a41ac00b0b618cac148358015385b61582906b003cf538022c96296
  | 6, 8, 13 => 0x54e230b4592c1ac00dd54e008b401e9801bab9401804b14b002a7338e92c520d600002b68b258a41aa0088b618c8f4592d801baa9a2cf22506b00377baa9c015829600766a68b148581ac00dd54e1700560a5801116d319164b06b002a7468026c960d60054e008b258a426c00a9d09d04b14835801c8b0b61167925b0039b72459e496296
  | 6, 8, 14 => 0x6eaa7005614852c00ecd4e00ac458358015380311364b06b003ebbaa9a2c960d6006eaa70b459e496c00f1d4e008b14835801baa9c01c29b25b002a73680318960d600766a700632b01ac00e6d4d16803c8a58014e802b1162906b003b353802b0f22960054e66ac3c8a41ac00a74018cac14835801796c321164b14b002a73388c00960d6
  | 6, 8, 15 => 0x636a68b320a41ac00a9c01586b14835801baccd61167914b0037599a9a6c960d6006eb1b58459e452c00dd636a69b258358015380361364b06b00375534595c520d6007aaa6d84592c52c00a9c01164b14831801faa9c01166414b003755395a2ca40d60054e00ba320a41ac00fd6eaa7004d92d80000a9c2d368b25a802a7368022c960d6
  | 6, 9, 0 => 0x401d09b4592c1ac00a9c51164b14835801d988b618c8b25b002a70045a18520d60068e00c84592c52c00ddd4e009b3c8358015380321584b14b00208d86322c962960069622d84592c1ac00a9cb2568b258a5801baa9cb1164b06b002a7007226c960d600666a68b320a41ac00fd5ca008b258a580153a33a0962906b0038153802b0520d6
  | 6, 9, 1 => 0x696a70b4592c52c00c6d4d164b188a5801baa9c01367a06b002a7004d9e4a40d60054e008b258a40cc00ccdc9164b14835801c1a9cad164b06b00333534592c5209600636e48b258a41ac00ccdc98c4b1483580153802b1362906b002af004592c520d60054e00ba5622c1ac00ac401587914835801e2e6d4d167914b002a700632e9580d6
  | 6, 9, 2 => 0x75aa68b258a41ac00c6b698c8b258a5801538022cc829023002a7004592c521f600722a7004d9e496c00e0eeaa70b459e5801fda9c01164b14b002a7426c32096296006eaa6c6459ec1ac00fcd4d164b14835801baa9c01364b02300333116c22c960d60066622d86312c1ac00dd54e72ac3c8a580199a9a2c963114b00379536c22cf20d6
  | 6, 9, 3 => 0x54d1674258a41ac00dd5daa7003c92d801536fb19582906b00284d86812c520d60066666d8258a41ac00a9cad1682258a5801d9ccc01162906b003755395c01364b600636a68b258841ac00ccd4e168b258a5801bacd42d167925b002dd004592c520d600636a70b4592c52c00a9c01164b1403580177a9c00962906b00200d86322c962e6
  | 6, 9, 4 => 0xecd8600d86322c96e00dd54e009f4d92d801bab922cf21606b003335345948962960054e448b258a41ac00dd54e00ec3c8358015389c2d167925b0031b5345948962960054e008b258cc52c00e254e009b3c92d80153802b0642906b003f5e2a9c0116296006eaa735459e496c00dd585c2c64592d801728022c962902300310d86322c96296
  | 6, 9, 5 => 0x54e3aac458a41ac00ecd61b0c6458a58015388c018cac06b003c599a9a2c520d600766b1538022c96c00ddd4e008b3d0a580000a9a6c961606a802a71d632b0520d60078b1b53458a41ac00ecd9ea700458a58015885b19164b14b0038972801e4520d6007c3755395a2c96c00bd54e00ac14835801007422ca42906b00001f0a9c01580d5
  | 6, 9, 6 => 0x54e00cc4592c52c00a9c01167a290a58010b7422cf24b14b00375b5a9c2cf24b600401b0c84da2c96c00e7736a68b3c92d801536c319165218b002a700560a43a0d6006eaa7006d2b052c00e6dcaa679258a58015347a2c96290b300001588022c963150054ea3004592c52c00a9c4600ac45835801baccc2d164b14b003c1d9a9c01160d6
  | 6, 9, 7 => 0x6e6a700258a41ac00a9c01164e148358015385b61584b14b002a700732b0520d60054e6700560a41ac00e4d4d8cac1483580153803e1164b06b002a70b5622c520d6006aaa700458a41ac00a6c01164b14835801d4a9c01582906b002a70b632b0520d60054e9d00560a41ac00ddeeaa68b3c859801aaa9c018c2906b003b3538022cfe4b6
  | 6, 9, 8 => 0x50a00da4592c52c00a9c823a8b2583580153802b0520d0130037553803011e4b6006eaa7005620052c00dd54e568b258a5801e2a9c0116290230000153802b0520d500766a70047a2c52c00e6d4d1e8b3c92d801b5a9c009629063003b3baac401164b600002a700560c41aa00dd5ca568b2583580000ecd4e009b06a802f5788012c520d6
  | 6, 9, 9 => 0x54e00e84d92c1ac00a9c2d164b1480d801cda9b3d164b14b00377baa9cad164b60054e08d84592c52c00dd54e570b4592d8015385b01164b14b00375539b400960d60054e08d86312c52c00eceeaa70056035801d9a9a2c96290b3002a7396c2b0520d6007eae5538012c52c00a9c0136793203580153802fc962906b003754e802b0520d6
  | 6, 9, 10 => 0x566008b258a41ac00e6d391679258a5801538026cf24b18b003755395a2ca44b600696a6da4592c52c00ccdcaa64b1483580000a9c015eac14a803895385a2cf24b600002a7005d26c1aa00c6dcaa64b14835801e3a9c01164b14b000015395ab0520d500002a70b4599052a00a9c2d1683258a58016ca9c01582906b003755395a2c780d6
  | 6, 9, 11 => 0x6eaa7005d2b01ac00ccc011e8b258a580000ccc01364b06a8036b538012c500d60078b755395a2c1ac00a9b61164b14869801538026d164b06b002a7004da00f20d6007c2a6e84592c1ac00b4c01164b14835801d9a9ccd162906b000017285a2c962950054e00c64d92c1ac00ed54e008b14835801eaa9b19164b14b00001cda9ab0520d5
  | 6, 9, 12 => 0x666f4c6258a41ac00b954e004b14811801c9a9c01367925b00383baa9cad162960054ea100560a41ac00a9a2ce24b14835801baccdc8962906b002a7006c22c962e600666a6da4592c52c00a9c2e009b3c92d801007422cc82906b002a7138022c9629600561164b148581ac00f854e008b290358018da9b69164b14b002a7006c318962e6
  | 6, 9, 13 => 0x5ce008f4592c52c00a9c01364b06805801baada2cf22906b766a7007422c96297006eae5533c8581ac00dd666a6ac3c8a5801538026cf25225b002a72b4da2c960d600666f48b258a41ac00dd5ce008b3c8a5801bac6d4d587914b00379536322cf20d60054e00eb258a41ac00c454db08b258a5801cde054d164b06b003915370a2c96296
  | 6, 9, 14 => 0x562a70b4592c52c00e6d61167925835801faa7401164b14b0039bc3a9a2c962960054dd08b258c41ac00ac3698c8b258a5801007422c963114b0039b534d9e496296007d7e1534592c1ac00f854e168b3c92d8019988b19164b06b6eaa7007722c962970067ea68b258a41ac00a9c01d052148358015389c2e008b25b002a6d86322cc8316
  | 6, 9, 15 => 0x66666c6258a41ac00a9c01b0c84d92d80199a722c962906b00001e2a9c2d16295006369c8b258a41ac00dd56200c0458a5801538022ca43106b00383c0a9c01160d6007bbb3538022c52c00803618c8b280a5801537422c962906b003b3588022c520d6007ebb3538022c96c00a9d09908b258a5801e2a9c01367906b0039b534da2c960d6
  | 6, 10, 0 => 0x61db0c64592c1ac00803a1c44b1483580000a9c01368f25a802a70b4592c521060054e00d24d92c1ac00a9b618cac478a5801536d319582906b00217007422c962960051e00c64592c52c00a9c2d167f258a5801d9ccd4d164b06b003b3998022c9629600666668b258a41ac00dd54d167932059801d9c6d4d164b06b002a70045948520d6
  | 6, 10, 1 => 0x712e5003c92c52c00fad4d164b148358015385a2cf24b14b00200e84594896296007c2a6d86422c96c00dd54e2300560358015385a2cf24b18b00375538eab0520d60054dec8b258a41ac0080361a09b25835801536c319166429300375b5a9cac96296006eab10b4592c52c00dd5caa72b25835801538022d007a14b0039b536c2b0f2296
  | 6, 10, 2 => 0x6eb5553800a41ac00ac40116823c8a58014e8022c96290230000153802b0c80d500401b0c84599052c00a9c01368225835801e2803a1162906b003c1d9a9c01164b60054e168b258e452c00bc4018cac148358015380335582906b002a72b45948520d60054e008b258dc52c00fd54e009b258a580153459e4962106b002a7004fa3d164b6
  | 6, 10, 3 => 0x6daa700258a41ac00a9c2d8cac258a5801a5a9b61582906b00200d863a2c96296006eac35395a2c96c000054e3e8b258a5401c9b0b19167925b003915395a2c9629600736a711459e496c00ccd4d364b14835801baa722cf21606b003775385a2cf24b600736a68b290a41ac00c6d4d364b14835801baa9cad166425b003755385ab0520d6
  | 6, 10, 4 => 0x6eaa7284592c52c00005caa70b258a5401007522c962906b003e1538022cc80d60054db0c84592c52c00a9ccd1e8b258a5801b5a9c01364b06b003f5538036158296006eaa70b459e896c00f86eab100459e580000ecd4e009b25a803b3536c319582960068e16c64592c52c00ecd4e00d865835801539622c962906b002a70b5622c96296
  | 6, 10, 5 => 0x6ea9d2b4592c1ac00a9c118c8b258a5801538037d166406b002a7004d92c52046006eab100459fc52c00a9ce5588b14835801f0b9401164b06b002a7006fb18c80d60054e72c6560a41ac00ccd4db0ac14835801baac401be8b3cb00287006c22c962960054e308b258a41ac00c6d4db0ac148358015375361164b14b003895395a2c96296
  | 6, 10, 6 => 0x7ab75534592c52c00dd561b08b3c85980153803611a4b14b00375588022cf23160059ea700560a41ac00dd54e00ba3c92d801d9a9c01ba8b06b003f55388c01164b60070f7553458581ac00dd54d36790b035801faa9c75164b14b003b353803758c0d600401c4d86412c52c00f854e008b258c580153803a0c82906b002a7006d26cf24b6
  | 6, 10, 7 => 0x54e008b320a41ac00a9c2dc28b258a58018da9c45164b06b003e1006d319164b60053e00d84592c52c00a9c01404b14835801536c22cc81606b0036b537412c520d60054e168b3692c52c00a9c01166418835801baac401167914b00001588026c960d5006eaa7004d92c1ac00ac3618cac14835801b3a9c01164b14b003350b459e496296
  | 6, 10, 8 => 0x6d6a700290a41ac00a9c013e9b258a580153803618c5014b002a7006c2b052046007eaa7338012c52c00ecd4e668b258a5801faa9c2d164b14b00333786c12c520d6007c2a70b8022c96c00f1401b0c8458a580199a9c45164b06b002a6c64592c521a60054e00cf4d92c1ac00a9cd51679258a580153803a0963114b002b10047a2c96296
  | 6, 10, 9 => 0x666a733258a41ac00a9c01164b188a5801538022caa2906b002a6e845990960d600636a733258a41ac00f854e008b2912d801cea9a2cf24b06b00375538022cfe7a6005ca008b258a41ac00a74013679258358015380319164b17300375587422cf24b60054e008b258a412c00b9401164b188358015380361165014b00001538032158295
  | 6, 10, 10 => 0x6d6a70b3c92c52c00dd666228b25835801f0f154e008b06b002a72b45990520d6000029d0b4592c52a00dd562008b3c94980188a9b19164b14b002a7478022c962960042db0c64da2c96c00a9b69164b148418015385c01d04b14b002a7005623c520d60054e84d0258a41ac00dd562568b3c8a58010074369164b14b00379baa9a2cf20d6
  | 6, 10, 11 => 0x6eea7004592c62c00803698c8b258a58015385c01164b18b0039b5345990520d60054e00e82912c52c00a9c46008b25811801baa9ba1587906b002a6d96322c96296006eab68b3c92c52c00a9c75164b14811801cddd561167914b72aa700459e4962970054e008b321481ac00dd54e00a43c835801cddd54d364b06b00001d9a9c2d164b5
  | 6, 10, 12 => 0x70775538026c1ac00e354e009b25835801baa9cadb0ac06b002f153802b0520d60054e568b258c452c00f154e00e814835801baccccc962906b0039fcda9a2c960d60054e008b258841ac00ecd62008b258a58015899a2c962906b002a70b8022c96296005ca568b258a41ac00a9ab096290b035801117422cf24b06b00375538026cec4b6
  | 6, 10, 13 => 0x78aa700458c41ac00ecc01d08b2583580153803618e4b14b002a6da632b09629600706b100459e496c00e6d4d164b188a5801c3a9c01364b06b002a70045948962960054e00c84da2c96c00a9cce004b148118015385a2c96290230039b724592c520d60054e00c04792c52c00a9c2d16793212d801538022ca44b18b002a70064319364b6
  | 6, 10, 14 => 0x54e00ba3c8a41ac00dd54e00c0560a5801c9a9cad164b14b002a700459cc960d60068ea70b4592c52c00a9cae168b258a580000a9c2d364b14a802a7368012c520d60078aa700458a41ac00e6d4d588b3c8a5801b5a9b61904b14b003b353802b0520d6006eb33004d9e41ac00e6d4d8cac3c8a5801cda9ab0f24b06b00389538023cf24b6
  | 7, 0, 0 => 0x736a68b3c92c520d7006eaa700459e8960d7006eaa7006c334f20d70068e00c64592c520d70054e00ac4592c520d70054e568b3c92c520d70054e00c65612c520d7006eea700459e4960d70054db0c64592c52047006eaa6e8459e4520d70054e008b258e4520d7006eaa6df6322cf20d7dd54e22d86322cf24b80054e008b3c92c520d70054e008b3c92c620d7006eab1004592c520d7
  | 7, 0, 1 => 0x70375538022cf24b700003b3538022c960d6006d6a7003c92c520d7000029d004592c520d600401b0c64da2c960d70054e8cd84592c520d70054e8cd86312c520d7000037553802b0f2296007eaa7004592c520d70054e00e14592c520d70054e008b3692c520d700002a7006d22c962960054e84d86312c520d7006eac2d86322cf24b7006eaa70b6c22cf24b700002e5538012c520d6
  | 7, 0, 2 => 0x6eaa7005612c520d700722a6d8459e496297006eaa6e8459e496297006ef75538022cf229700736a7004592c520d700401b0c645948520d70068ea7004592c520d70054e57004592c520d700002a7004d92c520d60068ea7006312c520d7006eaa700459e462297006eae500459e4520d70054e008b258a41a0470054e008b3c990960d7006eaa7004da2cf24b7006eaa7006326cf24b7
  | 7, 0, 3 => 0x7c2a6d86322c960d700002a7338012c520d600002a70b4592c520d60054e00d84da2c960d70054e00d86326c960d700706a700459e4962970054e84c64592c520d700002a7118022c960d60054e00c8459e49629700002a71d4592c520d6006eaa70b6322cf24b700702a700459e4520d7006eaa70066a2cf20d7006eaa72b6c22c9629700002a7006c2b0520d60042db0c6459e496297
  | 7, 0, 4 => 0x6eaa68b3c92c2c0d70054e16d8459e496297006eae500459e4962970054db0c64592c520d7006eaa700459e4c82970054e008b3d12c520d70054e00d845948520d70054db0c64592c620d700401b0c64592c622970054e00d863148520d7ecd4e00d86322c962980054dd0d84592c520d7006eaa6e16322c96297006eae553801e4520d700401b0c645990520d7006eacf538022cf20d7
  | 7, 0, 5 => 0x6eaa7004d9e4520d700702a700459e4962970078b75538022cf22970054e00dd4592c520d70054e00dd6312c520d7006eaa72b6322c9629700002a7005622c520d600002a700632b0520d600401b0c84592c520d70078a00d86322c520d7006ea9d00459e4520d700401b0c64594896297006eaa70045a00f22970054e00d86592c520d700401c4d86312c520d70042e00d86322c96297
  | 7, 0, 6 => 0x54e17006c3189629700401b4d86322c96297006eae553801e4962970054db0c645990960d7006eab0d86322cf24b70054e00d84592c622970054e00d86312c62297005ca00d84592c520d7006d6a6d86312c520d7006eb3300459e4960d70054e00c64da2c960d70054e00d845990520d70054e00d863190520d7006eab1006c22cf2297006eaa7006c26c960d70070f75538022c520d7
  | 7, 0, 7 => 0x54e008b3b12c520d7006eaa733801e4520d70078aa7006c318520d7006eaa70b459e4520d70054db0cf4592c520d7006eaa70047a2cf24b700445b0c6459e4960d70054e00d845948962970054e00d86314896297006eaa6d8632b0f20d70054e00c645948520d70054e00d64592c520d70054e00e26c12c520d7006eaa71d459e4520d70054e17006c22c962970054dd0c64592c520d7
  | 7, 0, 8 => 0x70375538022c960d7005caa7006c12c520d7000039b53459e4962960054db0c86322c962970054e00f44592c520d7006eaa733459e4960d70054e008b258a4240d7000037553802b0520d6006ea9d00459e496297006eaa70067a2c962970054e00cb4592c520d700401c4c64592c520d70076600d86322c960d700726a6c6459e4962970054e16c6459e4962970078aa7006c22c520d7
  | 7, 0, 9 => 0x5ea00d84592c520d700003f5538022c962960054d1679258a42c0d7005ca00c64592c520d7005ea00d86312c520d70054e00da6c22c962970054e00da6c318962970054e00c645990520d70054ea100459e496297006eaa7004da2c960d7006eab1006322cf2297006eab100459e4960d7006eaa7006326c960d70070f75538022c96297006eaa7004d9e4962970054e008b3f9e4960d7
  | 7, 0, 10 => 0x766a7006c318960d7004ce00d86312c520d70042db0c64592c520d70053a00d84592c520d70054e17006322c9629700766a700459e4520d70075200d86312c520d70053a00d86312c520d70054db4c6459e49629700722a6d84592c520d7006eaa6e84592c520d70000333534592c520d6000031b534592c520d60044600d86322c960d7006eaa7006c2b0f22970054e00c64592c62297
  | 7, 0, 11 => 0x54db0d06312c520d70054e00d84d92c520d700706a7004592c520d7005b200d86312c520d7000037553459e42c0d60054e00c84592c520d7006eaa733801e496297006eaa70b459e4962970078aa7006322c520d700002a7004592c520460054e00c64594896297006eaa7118022cf24b70054e00e24592c520d7006eaa71d459e49629700766a7006c22c960d7006eaa70045948520d7
  | 7, 0, 12 => 0x401b0c65622c520d700002a7004d9e4960d60054db0c6561e4520d7006eaa70045990520d70054e23006c22c960d70054e3ad84592c520d70054e23006c318960d70054e3ad86312c520d70054e008b258a42c0d7005caa7004592c520d7005caa7006312c520d7006eab1538022cf229700003755395a2c960d6006eaa6d86422c9629700666008b3c92c520d70054db0d04592c520d7
  | 7, 0, 13 => 0x6ef75538022c96297006eaa70b8022c96297006ea00da6322c96297006eaa7005622cf2297006eaa700632b0f2297006eaa700561e4960d7006ea00d863300520d7006eaa7004592c622970054e67006c12c520d700585b0c64592c520d70054e16d84592c520d7006eae5004592c520d700736a700459e4960d700000015385a2c962950054e00da6322c962970054e008f459e496297
  | 7, 0, 14 => 0x200d86422c96296006eb3353459e4520d7006eb1b53459e4520d70054e009b4592c520d700562008b3c92c520d70054e00c64d92c520d7007eb75538022cf229700702a7004592c520d70054e008b3592c520d70078b75538022c520d7006eaa700459489629700766a7006322c960d700766a700459e4962970054e668b3c92c520d70053a00c64592c520d70000200e84592c520d6
  | 7, 0, 15 => 0x2a7007412c520d60054e008b258a43a0d7006eaa7006d22c96297005e200d86312c520d70054e00d86692c520d70054e23006322c960d70054e3ac64592c520d7005eaa7004592c520d700003e1538022c960d6005eaa7006312c520d70054e008b258c8520d7006eae5538012c520d70054dbec64592c520d7dd54e56d86322c962980054e00d85622c520d70054e00d8632b0520d7
  | 7, 1, 0 => 0x2a72b4592c520d6005b2a7004592c520d70076775538022c960d7006ea9d004592c520d70054e008b258a41a027006eaa70045a009629700002a7004592c520d6006ea00d8633009629700002a7004592c620d600766a6d86322c520d70054e67004592c520d700726a6c64592c520d70054e67006312c520d700752a7004592c520d70054e16c64592c520d70054e9d004592c520d7
  | 7, 1, 1 => 0x6eaa700459e8f22970071200d8631e4520d70054e00c65622c520d7005e2a7006c12c520d70054e00ac3c92c520d7006eaa7006c2b0520d700401b0c64592c52047006ea00e8459e4520d7006eb3353459e496297006eb1b53459e496297dd54e00d867a2c962980054ea1004592c520d7006eaa7004d92c520d700635b0c64592c520d7000039b534592c520d6007ea00d86322c96297
  | 7, 1, 2 => 0x37553802b0f20d600696a6d84592c520d7006eaa7338012c520d7006eaa70b4592c520d700002a70045990960d6005e200c64592c520d70054e00cd4592c520d70000375588022cf24b60050a00d84592c520d7006eaa7118022c960d7006eaa7006022c520d7006eaa71d4592c520d700736a6d8459e496297000036b538012c520d60054db0c647a2c962970054db4c64592c520d7
  | 7, 1, 3 => 0x6eaa700459fc520d7006eaa700741e4520d7006eaa7006fa2cf20d700561b0c64592c520d7006eaa7006fb18f20d70059ea7004592c520d70000216d86322c96296007c375538022cf20d700666a6d84592c520d700636a6d84592c520d700666a6d86312c520d700636a6d86312c520d70054e008b411e4520d7007eaa7006c22c96297007eaa7006c3189629700766a6d86322c96297
  | 7, 1, 4 => 0x6eaa72b6c22c960d7005e2a7004592c520d7006eaa700459e4a40d7006eaa7005622c520d7006eaa72b459e4520d7006eaa700632b0520d70054e85006c12c520d7006eaa6e8459e4960d7006ea00e8459e4962970054e008f4592c520d7006eaa700459e4520d7006eaa6d8459e42c0d7006eaa700459e4620d700002a7006422c962960054e00d84592c520470054e00d86312c52047
  | 7, 1, 5 => 0x636a6c64592c520d70051a00c64592c520d70054e008b411e496297007c200d86322c960d7007eaa7006322c962970054e008b258a41a0070054e008b258d8520d700002a70b6c22c962960054e00d84d9e4960d700706a700459e4960d70054e008b3792c520d7006eaa7006022c9629700766a7004592c520d700736a6c6459e4962970071200d8631e496297007377553459e4520d7
  | 7, 1, 6 => 0x6eaa700459e4962970054db0c65612c520d7006eaa6c6459e42c0d70054e23004592c520d7006eae500459e4960d70054e00c64592c52047006eaa700459fc96297006eac3538022cf20d7006eaa700741e49629700401b0c64592c520d700401b0c64592c620d7007c375538022cf24b70054db08b258a4200d700401d0d84592c520d7006eb6b53801e4520d700666a6c64592c520d7
  | 7, 1, 7 => 0x222d86322c960d60070775538022cf2297007c2a7006c22c960d7007c2a7006c318960d70078b75538022cf20d7007377553459e496297006eaa700459e4a44b7006eaa72b6322c960d7006eaa72b459e49629700002a700561e4520d60054e85004592c520d7006eaa700459e4780d7006ef75538022cf24b7006eaa70b8022cf24b7006eaa70045a00f20d700712a700459e4520d7
  | 7, 1, 8 => 0x6eb33534592c520d7006eb1b534592c520d70054e00d84592c520d70054e00d86312c520d70054e00d84592c620d70054e00d86312c620d7006d600d86312c520d7007eb75538022c962970054e00c44592c520d700002a70b6322c96296006eaa70070a2c962970054e00e86c12c520d70054e009b459e4960d70054e00c64d9e4960d70054e8d004592c520d70054e8d006312c520d7
  | 7, 1, 9 => 0x6eaa6d866a2cf20d7006eaa72b8022c96297006eac3538022cf24b700722a700459e49629700736a6d84592c520d7006eaa7004592c52047006eaa700459e4c84b70054e56d84592c520d7006eaa700459e8520d70054e008b3c948520d700401d0c64592c520d70054dd08b3c92c520d7006eb6b53801e496297006eea700459e4520d7006eae553801e4960d700401b0c645990960d7
  | 7, 1, 10 => 0x54e00d863190960d7006eab1006c22cf24b70054e008b3c990520d70070f75538022c960d7006eaa7004d9e4960d7007c2a7006322c960d70054dc2c64592c520d7006d6a7006c12c520d700003b3538022c520d6000039b53459e4960d600002a6da6322c9629600401b0c86322c962970054db0c8459e49629700002a68b258a42c0d6006ea9d00459e4960d700712a700459e496297
  | 7, 1, 11 => 0x6eaa71d459e4960d700726a700459e4962970054e1700459e49629700401b4c6459e496297006ea00e84592c520d70000333004592c520d60054e008b401e4520d70054e00c64592c520d7006eaa7006c2b0f20d70054e00c64592c620d70054e008b3c92c62297005ca008b3c92c520d70054e00e84592c520d70054e00e86312c520d70054e00d845990960d700003755385a2c96296
  | 7, 1, 12 => 0x401b0d04592c520d700401b0d06312c520d700002a70047a2c962960000001538026c960d500002a6d8632b0520d60054e00d86422c962970054e00d86431896297006eaa733801e4960d7006eaa70b459e4960d70078aa700459e4520d700736a6c64592c520d70054e008b258a41a0170054e008b3c948962970071200d86312c520d70068ea6c64592c520d70054e56c64592c520d7
  | 7, 1, 13 => 0x6eaa68b3c8a42c0d70054e00da459e4962970054e00c645990960d7006eaa7007412c520d7006eab1006322cf24b7006d6a7004592c520d7e6d4db0c6459e496298006d6a7006312c520d700003b3538022c9629600002a7334592c520d6007c375538022c960d7006eaa700459fcf20d7005caa7003c92c520d70054db0c64da2c960d70054e008b4112c520d7006ea00d86422c96297
  | 7, 1, 14 => 0x54e00c86322c962970070775538022c520d7006eaa700459d896297006eaa6d867a2c962970073775534592c520d7006ea22d86322cf24b7006eaa72b4592c520d700766a700459e4960d70053a008b3c92c520d70054e00cf4592c520d70054db0c645948520d7006eaa7005622cf20d7006eaa700632b0f20d700002b1004592c520d6006eaa7004592c520d7006eaa7004592c620d7
  | 7, 1, 15 => 0x54db0c64592c622970054e2300459e4960d70000375538026cf20d60054e3a8b3c92c520d7005c9b0c64592c520d7006eaa700459fcf24b7006eb6b538012c520d70054db0c645990520d7006eab0d86322cf2297006eab1538022cf24b7006eacf538022cf22970054e00d8561e4520d7dd58600d86322cf24b8006eb3300459e4520d70070ea7004592c520d70054e009b3c92c520d7
  | 7, 2, 0 => 0x6eaa733459e4520d70078aa6d86322c520d70054db0c64594896297006eaa70045a00960d700712a7004592c520d7006ea00d863300960d70054dc4d86312c520d70076600d86322c520d70054e16d86322c96297006eaa68b3c92c521670054e008b258a41c0d70054e67003c92c520d70054e168b3c92c520d700722a7004592c520d7006eaa70045990960d7006eaa70047a2cf2297
  | 7, 2, 1 => 0x54e008b2590c520d7006eb1b53459e4960d70054e00df4592c520d70054e00df6312c520d7006eab100459e4520d7007eb75538022cf24b70054d8c8b258a4240d7e454e00d8459e496298006eaa7006422c96297007c2a7004592c520d7dd54e00e8459e4962980054e00d04592c520d70054e00d06312c520d700002a7005612c520d60054db0c84592c520d7006ea16d86322c96297
  | 7, 2, 2 => 0x736a6d8459e4960d700766a7006c318520d70054db4d86322c96297006eea7004592c520d70054e17004592c520d70054e008b3392c520d700401b0c647a2c9629700401b4c64592c520d70054e00ac459e4520d70054e00c6561e4520d70054e3b004592c520d70054db08b258a42c0d70054e008b258c4520d7005caa6d86312c520d7006eb3353459e4960d7006eb3300459e496297
  | 7, 2, 3 => 0x6eaa7006eb18f20d70054dc4c64592c520d700766a6d86322c960d70076600d86322c96297004cdb0c64592c520d700539b0c64592c520d7dd54e00e16322c962980069600d84592c520d7006eaa70b6c22c962970000375538026cf24b6006eaa6d8632b0f22970054e008b2912c520d7006eaa7006c32cf20d7005e9b0c64592c520d700766a7006c22c520d700726a7004592c520d7
  | 7, 2, 4 => 0x401b0c66012c520d70054d8c8b258a42c0d7006eaa700561e4520d7006ea00e8459e4960d700586a7004592c520d70054e00d847a2c962970054e00da4592c520d70054e00d86323c962970054e008b3212c520d700002a7006c26c960d6006eab100459e49629700003755385a2cf24b6006eaa733459e4962970066600d84592c520d70066600d86312c520d7006eaa7006ea2cf20d7
  | 7, 2, 5 => 0x78aa7004592c520d7dd59e00d86322cf2298006eaa70065a2cf20d7006ea22d86322c960d7006eaa7006022c960d700766a7006c22c962970054e66d84592c520d70054e008b258f0520d700766a7006c3189629700766a7006322c520d700736a6c6459e4960d700696a7006c12c520d7006eaa700459e8f24b70071200d8631e4960d70054e008b4012c520d70054e22d86322c960d7
  | 7, 2, 6 => 0x2a7004da2c960d60054db0c65622c520d700002a7006326c960d6006eaa700459e4960d70054e008b3c92c52047006eaa700741e4960d7e4d4e00c6459e49629800003755395a2c96296000000153802b0520d50066600c64592c520d700666a68b3c92c520d700636a68b3c92c520d70054e008b411e4960d70056200d84592c520d7007eaa700459e496297006eaa70b6322c96297
  | 7, 2, 7 => 0x2a70045948520d600766a7006322c962970054e66c64592c520d700696a7004592c520d700002a6e84592c520d60076775538022c520d7007377553459e4960d7006eaa6da6322c96297005e1b0c64592c520d70054db0cd4592c520d7006eaa72b459e4960d7006eaa700561e496297005eaa6c64592c520d7006eaa68b258a42c0d700736a700459e4962970054e00c647a2c96297
  | 7, 2, 8 => 0x375538026c960d6006eaa6d8632b0520d7006eac2d86322cf20d70054e008b3d1e4962970054e00d85612c520d700002a6d86422c96296006eaa700459e42c0d700401d08b3c92c520d7006eb6b53801e4960d7006eb33004592c520d70056200c64592c520d700002a70b459e49629600666a7004592c520d700636a7004592c520d7006eaa7006c26cf20d70070775538022cf20d7
  | 7, 2, 9 => 0x200da6322c9629600509b0c64592c520d700401b0c8459e496297006ea16d86322cf24b700002a7004592c6229600002e5004592c520d600712a700459e4960d700002a70045990520d6005e2a6d84592c520d70054e008b4192c520d7006eaa70047a2c962970054e008b258a41a03700445b0c64592c520d70000375588022cf2296006eaa72b8022c960d70054e00c04592c520d7
  | 7, 2, 10 => 0x54e008b258a4200d70054e008b3f92c520d70054e00e83c92c520d700519b0c64592c520d700003c5538022c520d6006eaa7006c26cf24b7006eaa7004da2cf20d7006eaa7006326cf20d7007eaa6d86322c9629700002a700459489629600562a7004592c520d7007c2a700459e4960d70070375538022cf20d70076775538022c96297006eaa7334592c520d700002a70b8022c96296
  | 8, 0, 0 => 0x375538022cf22906b80375536c319164b14836000000054e008b258a41ac00dd54e008b3c92c520d8006eaa6d86322cf24b14c002a7006322cf24b14836001baa9b618c8b3c8a41b000a9c01b08b3c92c520d80054e00d8631e4962906c003755380319167925836001006c3191679258a41b0000054db0c64592c520d7006eaa7006c22cf24b06c0037553803618c7925836001ba803618c8b3c92c1b0000054e008b3c92c520d7
  | 8, 0, 1 => 0x6eaa7006322cf24b14c002a6d86322cf24b14836001baa9c01b08b3c92c53000dd54e00d8631e496298006eaa7006322cf22906c00001baa9c01164b14835c01baa9b618c8b3c92c1b000dd401b0c6459e496298006eaa7006c22cf22906c0037553803618c791483600000a9c018c8b258a41ae00dd401b0c6459e4520d800002a7006c22c962906b8000153803618c4b14835c0000dd54e008b3c92c52e0000401b0c64592c520d7
  | 8, 0, 2 => 0x6eaa7006c3191679258a6401baa9c018c8b258a41b000006eaa700459e4960d7006eaa7006c22c962906c0037553803618c4b14836001ba803618c8b258a41b000a9c01b0c64592c520d8
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 25 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff000000000000000000000000000000fff000000fff000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000
  | 0, 1 => 0xffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000ffffffffffff000000000000000000000000000fffffffff000000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000fff000ffffff
  | 0, 2 => 0xfff000000000000000000000000000000000000fff000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000
  | 0, 3 => 0xfff000ffffffffffff000000000000000000000fff000fff000000000000000000000000000000fff000000000000000000000000000000000000000fffffffffffffff000000000000000000000000fff000000000000000000000000000000000000fffffffffffffff000000000000000000000000ffffff000000000000000000000000000000000fff000fff000000
  | 0, 4 => 0xffffffffffffffffff000000000000000000000ffffffffffff000000000000000000000000000ffffff000000000000000000000000000000000fff000ffffffffffff000000000000000000000fff000fff000ffffff000000000000000000000fff000fff000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000
  | 0, 5 => 0xfffffffff000000000000000000000000000000fffffffff000000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000fff000000000000000000000000ffffff000000000fff000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000
  | 0, 6 => 0xffffffffffff000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000fff000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000ffffffffffffffffff000000000000000000000ffffffffffff000000
  | 0, 7 => 0xfff000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000ffffff000000000000
  | 0, 8 => 0xffffffffffff000000000000000000000000000fffffffff000000000000000000000000000000fff000000ffffffffffff000000000000000000fff000000fff000000000000000000000000000fff000000000000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000000fffffffffffffff
  | 0, 9 => 0xfff000000000fff000000000000000000000000fff000000000000fff000000000000000000000fff000000000000000fff000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000ffffff000fff000ffffff000000000000000000ffffff000000000000000
  | 0, 10 => 0xfff000fff000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000ffffffffffff000000000000000000fff000000fff000000000000000000000000000fff000000fff000000000
  | 0, 11 => 0xffffff000000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000fff000fff000000000000000000000000000000fff000fffffffffffffff000000000000000000fff000ffffff000000000000000000000000000fff000fff000fff000000
  | 0, 12 => 0xfffffffffffffffffffff000000000000000000ffffffffffff000000000000000000000000000fffffffff000000000000000000000000000000fffffffff000000000000000000000000000000ffffff000ffffffffffff000000000000000000ffffff000fff000ffffff000000000000000000ffffff000fff000000000
  | 0, 13 => 0xfff000000000000000000000000000000000000000fff000000000000ffffffffffff000000000000fff000000000000000000000000000000000000000fff000000000ffffffffffff000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000ffffffffffff
  | 0, 14 => 0xffffffffffff000fff000ffffff000000000000000000000000000000000000000000000000fff000000000000fffffffffffffff000000000fff000000000000fff000fff000000000000000fff000000000ffffff000000000000000000000fff000000000000fffffffffffffff000000000fff000000000000fff000000000000000000000fff000000000000000ffffffffffff
  | 0, 15 => 0xfffffffff000ffffff000000000000000000000fffffffff000000fff000000000000000000000fffffffff000000fffffffffffffff000000000fffffffff000000fff000fff000000000000000fffffffff000000fff000000000000000000000fffffffff000000000ffffffffffff000000000fffffffff000000000000000000000000000000000ffffffffffff000fff000ffffff
  | 1, 0 => 0xfff000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000fffffffffffffff000ffffffffffff000000000ffffffffffff000000000000000000
  | 1, 1 => 0xffffffffffff000000000000000000000000000ffffff000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000fff000000000000000
  | 1, 2 => 0xfff000000000000000000000000000000000000fff000fff000000000000000000000000000000fff000000000000000000000000000000000000000fffffffffffffff000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 3 => 0xffffffffffffffffff000000000000000000000ffffffffffff000000000000000000000000000fffffffff000000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000fff000ffffffffffff000000000000000000000fff000fff000ffffff000000000000000000000fff000fff000000000
  | 1, 4 => 0xfff000000fff000000000000000000000000000fff000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000
  | 1, 5 => 0xfff000000ffffffffffff000000000000000000fff000000fff000000000000000000000000000fff000000000fff000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000ffffff000000000000000000000000000000000ffffffffffff000000000000000000000000000fffffffff000000000000
  | 1, 6 => 0xffffff000000000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000fff000fffffffffffffff000000000000000000fff000fff000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000
  | 1, 7 => 0xfff000000000ffffff000000000000000000000fff000000000000000000000000000000000000000000000fffffffffffffffffffff000000000000000000ffffffffffff000000000000000000000000000fffffffff000000000000000000000000000000ffffff000ffffffffffff000000000000000000ffffff000fff000000000
  | 1, 8 => 0xfff000000fff000000000fff000000fff000000fff000000fff000000000000000000fff000000fff000000000000000000ffffffffffff000000fff000000000000000000000000000000000000000ffffffffffff000000000000000000000000000fffffffff000ffffff000000000000000000000fffffffff000000fff000000000000000000000fffffffff000000000000000000000
  | 1, 9 => 0xffffffffffff000000000000000000fff000000fff000000ffffff000000ffffffffffff000000fff000000ffffff000000000000000fff000000fff000000fff000ffffffffffffffffff000000fff000000fff000ffffff000000000fff000000fff000000fff000000000ffffffffffff000000fff000000fff000000000000000000fff000000fff000000fff000000000ffffffffffff
  | 1, 10 => 0xfff000000000000000000000ffffffffffff000fff000000000000000000000000000000000000000fff000000ffffff000000ffffffffffff000000fff000000ffffff000000000000000fff000000fff000000fff000ffffffffffffffffff000000fff000000fff000ffffff000000000fff000000fff000000fff000000000ffffffffffff000000fff000000fff000000000000000000fff
  | 1, 11 => 0xfff000000fff000fff000000000000fff000000fff000000fff000000ffffffffffffffffff000fff000000fff000000ffffff000000fff000000fff000000fff000000000000ffffffffffff000fff000000fff000000000000000000fff000000fff000000fff000000000000ffffffffffff000fff000000fff000000000000fff000fff000000fff000000fff000000000000000000fff000
  | 1, 12 => 0xfff000000fff000fff000000ffffffffffff000fff000000fff000fff000000000000fff000000fff000000fff000000ffffffffffffffffff000fff000000fff000000ffffff000000fff000000fff000000fff000000000000ffffffffffff000fff000000fff000000000000000000fff000000fff000fffffffff000000000000000fff000000fff000000fff000fff000000ffffffffffff
  | 1, 13 => 0xffffff000ffffff000000000000000000000000fffffffffffffff000000000000000ffffff000ffffff000fffffffff000000ffffffffffff000ffffff000fffffffff000000000000ffffff000ffffff000ffffff000ffffff000000ffffff000ffffff000ffffff000000000ffffffffffff000ffffff000ffffff000000000fff000ffffff000ffffff000ffffff000000000000000ffffff
  | 1, 14 => 0xfff000000000000000000000ffffffffffffffffff000000000000000000000fff000000000000fff000000000000000000000000fffffffffffffff000000000000000000000000000000000000000ffffff000fffffffff000000ffffffffffff000ffffff000fffffffff000000000000ffffff000ffffff000ffffff000000000ffffffffffff000ffffff000ffffff000000000000000ffffff
  | 1, 15 => 0xfff000000fff000000000000fff000000000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000fff000000fff000000000000fff000000000000fff000000000000000000000ffffffffffffffffff000000000000000000000fff000fff000000fff000000000000000000ffffff000000000000
  | 2, 0 => 0xfff000000fff000000000000fffffffff000ffffff000000fff000000000000fffffffff000ffffff000000fff000000000000fffffffff000000fff000000fff000000000000fffffffff000000fff000000fff000000000000fff000ffffff000fff000000fff000000000000fff000fff000ffffff000000fff000000000000fff000fff000000fff000000fff000000000000fff000fff000000
  | 2, 1 => 0xfff000000fff000000000ffffffffffff000000fff000000fff000000000ffffff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000ffffffffffffffffff000000fff000000000000ffffffffffff000fff000000fff000000000000ffffffffffff000
  | 2, 2 => 0xfff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000fff000000fff000000000fffffffffffffffffffff000000fff000000000ffffffffffff000000fff000000fff000000000ffffff000fff000000fff000000fff000000000ffffffffffffffffff
  | 2, 3 => 0xfff000000fff000000fff000ffffffffffffffffff000000fff000000fff000fffffffff000000fff000000fff000000fff000fff000fff000000fff000000fff000000fff000ffffffffffffffffff000000fff000000fff000fffffffff000000fff000000fff000000fff000fff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000
  | 2, 4 => 0xfff000000ffffff000000000ffffffffffffffffff000000ffffff000000000fff000fff000000fff000000fff000fff000000ffffffffffffffffff000000fff000fff000000fff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000fff000000fff000000ffffffffffffffffffffffff000000fff000000fffffffff000fff000000
  | 2, 5 => 0xfff000000000000000000000000000000000000fff000000ffffffffffff000fff000fff000000fff000000fffffffff000ffffff000fff000000fff000000fffffffff000000ffffffffffffffffff000000fffffffff000000fff000fff000000fff000000fffffffff000000fff000fff000000fff000000fffffffff000000fff000000000000fff000000fff000000000000fff000fff000000
  | 2, 6 => 0xfff000000fff000000000ffffffffffff000000fff000000fff000000000ffffff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000fffffffff000000fff000000fff000000000000fff000fff000000fff000000fff000000000000ffffffffffffffffff000000fff000000000000fff000fff000000fff000000000000000000ffffff000000000000
  | 2, 7 => 0xfff000000ffffffffffff000fff000fff000000fff000000fffffffff000000fff000fff000000fff000000fff000000ffffffffffffffffffffffff000000fff000000fffffffff000fff000000fff000000fff000000fff000ffffffffffffffffff000000fff000000fff000fffffffff000000fff000000fff000000fff000fff000fff000000fff000000fff000000000ffffffffffffffffff
  | 2, 8 => 0xffffff000ffffff000000000fffffffffffffffffffff000ffffff000000000fff000ffffff000ffffff000fff000000000000fffffffffffffffffffff000fff000000000000fff000fff000000fff000ffffff000fff000000ffffffffffffffffff000ffffff000fff000000fff000fff000ffffff000ffffff000000000000ffffffffffffffffff000ffffff000000000000fff000fff000000
  | 2, 9 => 0xffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000fff000fffffffffffffffffffffffffff000000fff000000000000ffffffffffffffffff000000000ffffffffffffffffffffffffffffff000000000000fffffffffffffffffffffffffff000000000000000000000ffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000fff000fffffffff
  | 2, 10 => 0xffffff000ffffff000000000000000000000000ffffff000fff000fff000000000000000000000ffffff000fff000000fff000000000000000000ffffff000fff000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2, 11 => 0xffffffffffff000000000000000000000000000fffffffffffffffffffff000000000000000000fffffffffffffff000000000000000000000000ffffffffffff000000000000000000000000000ffffffffffff000000000000000000000000000fffffffff000000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000ffffffffffff
  | 2, 12 => 0xffffff000fff000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000fff000000000000000000000000000ffffffffffff000000000000000000000000000ffffff000fff000000000000000000000000000fffffffffffffffffffff000000000000000000ffffffffffff000000000000000000000000000fffffffffffffffffffff
  | 2, 13 => 0xffffff000fff000000000000000000000000000000000000000000000000000000000fffffffffffffff000fff000000000000000000fffffffff000000000000000000000000000000fff000000ffffff000fff000000000000000000000000000ffffff000fff000000000000000000000000000ffffff000ffffffffffff
  | 2, 14 => 0xffffff000fff000000000000000000000000000ffffffffffff000000000000000000000000000fffffffffffffffffffff000000000000000000ffffffffffff000000000000000000000000000ffffff000ffffffffffff000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000
  | 2, 15 => 0xffffff000ffffffffffff000000000000000000ffffff000fffffffff000000fff000ffffff000ffffff000ffffff000fff000fff000ffffff000ffffff000ffffff000fff000000000000000000fff000000fff000ffffff000ffffffffffff000fff000000fff000ffffff000fff000fff000000000fff000000fffffffff000ffffffffffff000000fff000000fffffffff000fff000000fff
  | 3, 0 => 0xffffff000fffffffff000000fff000ffffff000ffffff000fffffffff000000000000000000000ffffff000ffffff000fff000fff000ffffff000ffffff000ffffff000fff000000000000000000ffffff000000000ffffff000fff000ffffff000ffffff000000000ffffff000fff000ffffff000ffffff000ffffffffffff000ffffffffffff000ffffff000ffffffffffff000fff000ffffff
  | 3, 1 => 0xffffff000ffffffffffff000000000000000000ffffff000ffffffffffff000ffffffffffff000ffffff000ffffffffffff000fff000ffffff000ffffff000ffffffffffff000000000ffffff000ffffff000ffffffffffff000000000fff000000ffffff000ffffffffffff000000000000fff000ffffff000ffffffffffff000000000000000000ffffff000ffffffffffff000000000000000
  | 3, 2 => 0xfff000000fff000000fffffffff000000000000fff000000fff000000000000fff000fff000000fff000000000000000ffffff000fff000000000fff000000fff000000000000fff000fff000000000fffffffffffffffffffff000fff000ffffff000fffffffffffffffffffff000000000000000000ffffff000ffffffffffff000fff000ffffff000ffffff000ffffffffffff000000000000000
  | 3, 3 => 0xfff000000fff000000fffffffffffffff000000fff000000fff000000fffffffff000000000000fff000000ffffffffffffffffffffffff000000fff000000fffffffff000000fff000fff000000fff000000fff000000fffffffffffffff000000fff000000fff000000ffffffffffffffffffffffff000000fff000000fffffffffffffff000000fff000000fff000000fffffffff000fff000000
  | 3, 4 => 0xffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000000ffffffffffffffffff000ffffff000ffffffffffffffffff000ffffff000ffffff000fffffffff000000000000fff000ffffff000ffffffffffffffffff000ffffff000ffffff000ffffffffffff000000000000fff000000fff000000fffffffffffffff000000fff000000fff000000fffffffffffffffffffff
  | 3, 5 => 0xfffffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000000ffffffffffffffffffffffffffffff000000000000000000ffffffffffffffffff000000fffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000ffffff000fffffffffffffffffffffffffff000ffffff000000000000
  | 3, 6 => 0xfffffffffffffffffffff000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000000000000fffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000fff000ffffffffffffffffffffffffffffff000fff000fff000000
  | 3, 7 => 0xfffffffff000000000000000fff000000000000fffffffff000000000000000ffffffffffffffffffffffff000000000000000fff000fff000000fffffffff000000000000000fff000000000000fffffffff000000000000000000fffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fffffffffffffff
  | 3, 8 => 0xfffffffff000000000fff000000000000000000fffffffff000000000000ffffff000000000000fffffffff000000000000000fff000000000000fffffffff000000000000000000000000000000fffffffff000000000ffffffffffffffffffffffffffffff000000000ffffff000fffffffffffffffffffff000000000fff000000000000000000fffffffff000000000000ffffff000000000000
  | 3, 9 => 0xffffffffffff000000000ffffff000fff000000ffffffffffff000000000000fffffffffffffffffffffffffff000000000000fff000fff000000ffffffffffff000000000000fff000fff000000ffffffffffff000000000000fff000000000000fffffffff000ffffff000000000000000fffffffffffffff000fff000000000000000000fff000fffffffff000000fff000000000000000000fff
  | 3, 10 => 0xffffffffffff000000000000fff000fff000000fffffffff000ffffffffffff000fff000fffffffffffffff000ffffffffffff000000000000000fffffffff000000000ffffff000fff000000000fffffffff000000000000000000000000000000ffffffffffff000000fff000fff000fff000000ffffffffffff000000000000fff000fff000000ffffffffffff000000fff000fff000fff000000
  | 3, 11 => 0xffffffffffffffffff000fff000ffffffffffffffffffffffffffffff000000fff000000000000ffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000fff000fff000000ffffffffffffffffff000000fff000000000000ffffffffffffffffff000000000ffffffffffffffffffffffffffffff000000000000000000000ffffffffffff000000fffffffffffffff000000
  | 3, 12 => 0xffffffffffffffffff000000000000000000fffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000ffffff000000000000ffffffffffffffffff000000fff000000000000ffffffffffffffffff000000000000000000000ffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000ffffff000fffffffffffffffffffffffffff000ffffff000000000000
  | 3, 13 => 0xfffffffffffffffffffff000000000ffffffffffffffffffffffffffffff000000000000000000ffffffffffffffffff000000fff000fff000000ffffffffffffffffff000ffffff000fff000000ffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000fff000fff000000ffffffffffffffffff000000000000000ffffffffffffffffffffffff000000000000000fff000
  | 3, 14 => 0xfffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000fff000fff000000fffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000fff000ffffffffffffffffffffffffffffff000fff000fff000000fffffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000000000000000fffffffffffffffffffff000000ffffffffffff
  | 3, 15 => 0xfffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000fff000000fffffffffffffffffffffffffff000000fff000fffffffffffffffffffffffffff000000000ffffffffffffffffffffffffffffff000000000000fffffffffffffffffffffffffff000000000000ffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001001001001001001001001001001001001
  | 0, 1 => 0x3003003003003003003003003003003003003002002002002002002002002002002002002002001001001001001001001001001001001001001000000000000000000000000000000000000000001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000001001001001001001001001001001001001001
  | 0, 2 => 0x100100100100100100100100100100100100100000000000000000000000000000000000000000d00d00d00d00d00d00d00d00d00d00d00d00d00c00c00c00c00c00c00c00c00c00c00c00c00c009009009009009009009009009009009009009008008008008008008008008008008008008008005005005005005005005005005005005005005004004004004004004004004004004004004004
  | 0, 3 => 0x1001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000003003003003003003003003003003003003003002002002002002002002002002002002002002001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 4 => 0x100100100100100100100100100100100100100000000000000000000000000000000000000000000000000000000000000000000000000000000f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00c00c
  | 0, 5 => 0xf00f00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00c00c
  | 0, 6 => 0x2102102102102102102102102102102102102102002002002002002002002002002002002002001e01e01e01e01e01e01e01e01e01e01e01e01e01001001001001001001001001001001001001001101101101101101101101101101101101101101001001001001001001001001001001001001000f00f00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00e00e00e00e
  | 0, 7 => 0x8008008008008008008008008008008008008008108108108108108108108108108108108108108108108108108108108108108108108108108108008008008008008008008008008008008008004e04e04e04e04e04e04e04e04e04e04e04e04e04104104104104104104104104104104104104104004004004004004004004004004004004004002e02e02e02e02e02e02e02e02e02e02e02e02e
  | 0, 8 => 0xe00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00100100100100100100100100100100100100100000000000000000000000000000000000000000000000000000000000000000000000000000008f08f08f08f08f08f08f08f08f08f08f08f08f08e08e08e08e08e08e08e08e08e08e08e08e08e081081081081081081081081081081081081081
  | 0, 9 => 0xf00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f10f10f10f10f10f10f10f10f10f10f10f10f10f00f00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00e00e00e00e007f07f07f07f07f07f07f07f07f07f07f07f07f07e07e07e07e07e07e07e07e07e07e07e07e07e
  | 0, 10 => 0xf00f00f00f00f00f00f00f00f00f00f00f00f00fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0f80f80f80f80f80f80f80f80f80f80f80f80f80f40f40f40f40f40f40f40f40f40f40f40f40f40f20f20f20f20f20f20f20f20f20f20f20f20f20f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f00f00f00f00f00f00f00f00f00f00f00f00f0
  | 0, 11 => 0xfe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f20f20f20f20f20f20f20f20f20f20f20f20f20f10f10f10f10f10f10f10f10f10f10f10f10f10f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f0
  | 0, 12 => 0x1001001001001001001001001001001001001000ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0f00f00f00f00f00f00f00f00f00f00f00f00f00ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe
  | 0, 13 => 0x10010010010010010010010010010010010010000000000000000000000000000000000000000010010010010010010010010010010010010010000000000000000000000000000000000000001f01f01f01f01f01f01f01f01f01f01f01f01f010e10e10e10e10e10e10e10e10e10e10e10e10e101101101101101101101101101101101101101
  | 0, 14 => 0x37f37f37f37f37f37f37f37f37f37f37f37f37f20020020020020020020020020020020020020008108108108108108108108108108108108108108008008008008008008008008008008008008000e00e00e00e00e00e00e00e00e00e00e00e00e001001001001001001001001001001001001001000000000000000000000000000000000000000001001001001001001001001001001001001001
  | 0, 15 => 0x30e30e30e30e30e30e30e30e30e30e30e30e30e3023023023023023023023023023023023023023013013013013013013013013013013013013013003003003003003003003003003003003003003003003003003003003003003003003003003003013013013013013013013013013013013013013003003003003003003003003003003003003003ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff
  | 1, 0 => 0x5035035035035035035035035035035035035034f04f04f04f04f04f04f04f04f04f04f04f04f040e40e40e40e40e40e40e40e40e40e40e40e40e4014014014014014014014014014014014014014004004004004004004004004004004004004003ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3f03f03f03f03f03f03f03f03f03f03f03f03f0
  | 1, 1 => 0x51351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351151151151151151151151151151151151151150f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f50f
  | 1, 2 => 0x51f51f51f51f51f51f51f51f51f51f51f51f51f51351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351351f51f51f51f51f51f51f51f51f51f51f51f51f51b51b51b51b51b51b51b51b51b51b51b51b51b517517517517517517517517517517517517517
  | 1, 3 => 0x51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f
  | 1, 4 => 0x51351351351351351351351351351351351351351351351351351351351351351351351351351359f59f59f59f59f59f59f59f59f59f59f59f59f59359359359359359359359359359359359359355f55f55f55f55f55f55f55f55f55f55f55f55f55355355355355355355355355355355355355353f53f53f53f53f53f53f53f53f53f53f53f53f533533533533533533533533533533533533533
  | 1, 5 => 0x5f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f15f15f15f15f15f15f15f15f15f15f15f15f157f57f57f57f57f57f57f57f57f57f57f57f57f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f51f
  | 1, 6 => 0x5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5f75f75f75f75f75f75f75f75f75f75f75f75f7
  | 1, 7 => 0x71371371371371371371371371371371371371351f51f51f51f51f51f51f51f51f51f51f51f51f5135135135135135135135135135135135135135ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff
  | 1, 8 => 0x240240240240240240240240240240240240240240240240240240240240240240240240240240010010010010010010010010010010010010010000000000000000000000000000000000000007f37f37f37f37f37f37f37f37f37f37f37f37f371f71f71f71f71f71f71f71f71f71f71f71f71f713713713713713713713713713713713713713713713713713713713713713713713713713713
  | 1, 9 => 0x3243243243243243243243243243243243243240f50f50f50f50f50f50f50f50f50f50f50f50f50f40f40f40f40f40f40f40f40f40f40f40f40f402f02f02f02f02f02f02f02f02f02f02f02f02f02e02e02e02e02e02e02e02e02e02e02e02e02e02d02d02d02d02d02d02d02d02d02d02d02d02d02c02c02c02c02c02c02c02c02c02c02c02c02c025025025025025025025025025025025025025
  | 1, 10 => 0x10010010010010010010010010010010010010000000000000000000000000000000000000005f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f75f753f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f53f537537537537537537537537537537537537537537537537537537537537537537537537537537
  | 1, 11 => 0xf80f80f80f80f80f80f80f80f80f80f80f80f804f04f04f04f04f04f04f04f04f04f04f04f04f04e04e04e04e04e04e04e04e04e04e04e04e04e04d04d04d04d04d04d04d04d04d04d04d04d04d04c04c04c04c04c04c04c04c04c04c04c04c04c049049049049049049049049049049049049049048048048048048048048048048048048048048048048048048048048048048048048048048048
  | 1, 12 => 0x5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b55b3483483483483483483483483483483483483480f90f90f90f90f90f90f90f90f90f90f90f90f9
  | 1, 13 => 0x57e57e57e57e57e57e57e57e57e57e57e57e57e36c36c36c36c36c36c36c36c36c36c36c36c36c0fd0fd0fd0fd0fd0fd0fd0fd0fd0fd0fd0fd0fd0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc06e06e06e06e06e06e06e06e06e06e06e06e06e06d06d06d06d06d06d06d06d06d06d06d06d06d06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c06c
  | 1, 14 => 0x10010010010010010010010010010010010010000000000000000000000000000000000000000010010010010010010010010010010010010010000000000000000000000000000000000000005ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f57f
  | 1, 15 => 0x8008008008008008008008008008008008008000100100100100100100100100100100100100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008108108108108108108108108108108108108108008008008008008008008008008008008008000e00e00e00e00e00e00e00e00e00e00e00e00e
  | 2, 0 => 0x81081081081081081081081081081081081081080080080080080080080080080080080080080081081081081081081081081081081081081081080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080081081081081081081081081081081081081081080080080080080080080080080080080080080
  | 2, 1 => 0x80080080080080080080080080080080080080080080080080080080080080080080080080080083083083083083083083083083083083083083082082082082082082082082082082082082082081081081081081081081081081081081081081080080080080080080080080080080080080080081081081081081081081081081081081081081080080080080080080080080080080080080080
  | 2, 2 => 0xa10a10a10a10a10a10a10a10a10a10a10a10a10a00a00a00a00a00a00a00a00a00a00a00a00a009109109109109109109109109109109109109109009009009009009009009009009009009009008f08f08f08f08f08f08f08f08f08f08f08f08f08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e08e081081081081081081081081081081081081081
  | 2, 3 => 0xf10f10f10f10f10f10f10f10f10f10f10f10f10f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00810810810810810810810810810810810810810800800800800800800800800800800800800800800800800800800800800800800800800800800c10c10c10c10c10c10c10c10c10c10c10c10c10c00c00c00c00c00c00c00c00c00c00c00c00c0
  | 2, 4 => 0x810810810810810810810810810810810810810800800800800800800800800800800800800800810810810810810810810810810810810810810800800800800800800800800800800800800801811811811811811811811811811811811811811801801801801801801801801801801801801800ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe
  | 2, 5 => 0x5135135135135135135135135135135135135133f03f03f03f03f03f03f03f03f03f03f03f03f038e38e38e38e38e38e38e38e38e38e38e38e38e381381381381381381381381381381381381381380380380380380380380380380380380380380300300300300300300300300300300300300300300300300300300300300300300300300300300280280280280280280280280280280280280280
  | 2, 6 => 0x59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59f59359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359359348148148148148148148148148148148148148148048048048048048048048048048048048048051f51f51f51f51f51f51f51f51f51f51f51f51f
  | 2, 7 => 0x7f37f37f37f37f37f37f37f37f37f37f37f37f37937937937937937937937937937937937937935ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f35f359f59f59f59f59f59f59f59f59f59f59f59f59f
  | 2, 8 => 0xc90c90c90c90c90c90c90c90c90c90c90c90c90c80c80c80c80c80c80c80c80c80c80c80c80c80810810810810810810810810810810810810810800800800800800800800800800800800800800a50a50a50a50a50a50a50a50a50a50a50a50a50a40a40a40a40a40a40a40a40a40a40a40a40a4081081081081081081081081081081081081081080080080080080080080080080080080080080
  | 2, 9 => 0x5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe0ed0ed0ed0ed0ed0ed0ed0ed0ed0ed0ed0ed0ed0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec
  | 2, 10 => 0xa00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a01a01a01a01a01a01a01a01a01a01a01a01a01a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00800800800800800800800800800800800800800
  | 2, 11 => 0xa02a02a02a02a02a02a02a02a02a02a02a02a02a01a01a01a01a01a01a01a01a01a01a01a01a01a00a00a00a00a00a00a00a00a00a00a00a00a00a01a01a01a01a01a01a01a01a01a01a01a01a01a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a02a02a02a02a02a02a02a02a02a02a02a02a02a01a01a01a01a01a01a01a01a01a01a01a01a01
  | 2, 12 => 0xaf0af0af0af0af0af0af0af0af0af0af0af0af0a81a81a81a81a81a81a81a81a81a81a81a81a81a80a80a80a80a80a80a80a80a80a80a80a80a80a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a0fa0fa0fa0fa0fa0fa0fa0fa0fa0fa0fa0fa0fa0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea03a03a03a03a03a03a03a03a03a03a03a03a03
  | 2, 13 => 0xf13f13f13f13f13f13f13f13f13f13f13f13f13e00e00e00e00e00e00e00e00e00e00e00e00e00d13d13d13d13d13d13d13d13d13d13d13d13d13b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00a00a00a00a00a00a00a00a00a00a00a00a00a00b00b00b00b00b00b00b00b00b00b00b00b00b00af1af1af1af1af1af1af1af1af1af1af1af1af1
  | 2, 14 => 0xff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3f1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f12f12f12f12f12f12f12f12f12f12f12f12f12
  | 2, 15 => 0xa6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca60a60a60a60a60a60a60a60a60a60a60a60a60a0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca49a49a49a49a49a49a49a49a49a49a49a49a49a48a48a48a48a48a48a48a48a48a48a48a48a48a25a25a25a25a25a25a25a25a25a25a25a25a25a24a24a24a24a24a24a24a24a24a24a24a24a24
  | 3, 0 => 0xf71f71f71f71f71f71f71f71f71f71f71f71f71f70f70f70f70f70f70f70f70f70f70f70f70f70f0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ecffcffcffcffcffcffcffcffcffcffcffcffcffc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fa6da6da6da6da6da6da6da6da6da6da6da6da6da6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca6ca6c
  | 3, 1 => 0xffeffeffeffeffeffeffeffeffeffeffeffeffef7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7e
  | 3, 2 => 0xa80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a00a00a00a00a00a00a00a00a00a00a00a00a00880880880880880880880880880880880880880f7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 3 => 0xf93f93f93f93f93f93f93f93f93f93f93f93f93f92f92f92f92f92f92f92f92f92f92f92f92f92b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80b80af0af0af0af0af0af0af0af0af0af0af0af0af0a81a81a81a81a81a81a81a81a81a81a81a81a81a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80a80
  | 3, 4 => 0xa00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00fdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdafdafdafdafdafdafdafdafdafdafdafdafdafb7fb7fb7fb7fb7fb7fb7fb7fb7fb7fb7fb7fb7fb6fb6fb6fb6fb6fb6fb6fb6fb6fb6fb6fb6fb6ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3f93f93f93f93f93f93f93f93f93f93f93f93f93
  | 3, 5 => 0xae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0a80a80a80a80a80a80a80a80a80a80a80a80a80a0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0c
  | 3, 6 => 0xaf0af0af0af0af0af0af0af0af0af0af0af0af0aeeaeeaeeaeeaeeaeeaeeaeeaeeaeeaeeaeeaeeaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecaecae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0ae0
  | 3, 7 => 0xc02c02c02c02c02c02c02c02c02c02c02c02c02c01c01c01c01c01c01c01c01c01c01c01c01c01c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01c01c01c01c01c01c01c01c01c01c01c01c01c00c00c00c00c00c00c00c00c00c00c00c00c00afcafcafcafcafcafcafcafcafcafcafcafcafcaf0af0af0af0af0af0af0af0af0af0af0af0af0
  | 3, 8 => 0xdf3df3df3df3df3df3df3df3df3df3df3df3df3d1fd1fd1fd1fd1fd1fd1fd1fd1fd1fd1fd1fd1fd13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13d13cffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcffcf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0c0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0e
  | 3, 9 => 0xc8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec81c81c81c81c81c81c81c81c81c81c81c81c81c80c80c80c80c80c80c80c80c80c80c80c80c80c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c6cc6cc6cc6cc6cc6cc6cc6cc6cc6cc6cc6cc6cc48c48c48c48c48c48c48c48c48c48c48c48c48c24c24c24c24c24c24c24c24c24c24c24c24c24
  | 3, 10 => 0xe80e80e80e80e80e80e80e80e80e80e80e80e80f7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ef7ee00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00df3df3df3df3df3df3df3df3df3df3df3df3df3d93d93d93d93d93d93d93d93d93d93d93d93d93cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0
  | 3, 11 => 0xf0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff02f02f02f02f02f02f02f02f02f02f02f02f02f01f01f01f01f01f01f01f01f01f01f01f01f01f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f01f01f01f01f01f01f01f01f01f01f01f01f01f00f00f00f00f00f00f00f00f00f00f00f00f00e80e80e80e80e80e80e80e80e80e80e80e80e80
  | 3, 12 => 0xf24f24f24f24f24f24f24f24f24f24f24f24f24f1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f13f0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0e
  | 3, 13 => 0xff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0f93f93f93f93f93f93f93f93f93f93f93f93f93f8ef8ef8ef8ef8ef8ef8ef8ef8ef8ef8ef8ef8ef81f81f81f81f81f81f81f81f81f81f81f81f81f80f80f80f80f80f80f80f80f80f80f80f80f80f6cf6cf6cf6cf6cf6cf6cf6cf6cf6cf6cf6cf6cf48f48f48f48f48f48f48f48f48f48f48f48f48
  | 3, 14 => 0xff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1
  | 3, 15 => 0xfffffffffffffffffffffffffffffffffffffffffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffefffffffffffffffffffffffffffffffffffffffffeffeffeffeffeffeffeffeffeffeffeffeffefffffffffffffffffffffffffffffffffffffffffeffeffeffeffeffeffeffeffeffeffeffeffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 156 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 156 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 512 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 512 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 512 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 512 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_F goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_F goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_F goalM u ys) : RunD dom_F goalM u (ori ys) := h
def Z (s : Nat) := bar dom_F goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_2 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_3 : ∀ i, 96 ≤ i → i < 128 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_4 : ∀ i, 128 ≤ i → i < 137 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 128 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 137 → Z 3 i = true := range_split (range_split (range_split (range_split (z3_0) z3_1) z3_2) z3_3) z3_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_3 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_4 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_5 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_6 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_7 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_8 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_9 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_10 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_11 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_13 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_14 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_15 : ∀ i, 480 ≤ i → i < 512 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 512 ≤ i → i < 544 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_17 : ∀ i, 544 ≤ i → i < 576 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_18 : ∀ i, 576 ≤ i → i < 608 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_19 : ∀ i, 608 ≤ i → i < 640 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_20 : ∀ i, 640 ≤ i → i < 672 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_21 : ∀ i, 672 ≤ i → i < 704 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_22 : ∀ i, 704 ≤ i → i < 736 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_23 : ∀ i, 736 ≤ i → i < 768 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 768 ≤ i → i < 800 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_25 : ∀ i, 800 ≤ i → i < 832 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_26 : ∀ i, 832 ≤ i → i < 864 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_27 : ∀ i, 864 ≤ i → i < 896 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_28 : ∀ i, 896 ≤ i → i < 928 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_29 : ∀ i, 928 ≤ i → i < 960 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_30 : ∀ i, 960 ≤ i → i < 992 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_31 : ∀ i, 992 ≤ i → i < 1024 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 1024 ≤ i → i < 1056 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_33 : ∀ i, 1056 ≤ i → i < 1088 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_34 : ∀ i, 1088 ≤ i → i < 1120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_35 : ∀ i, 1120 ≤ i → i < 1152 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_36 : ∀ i, 1152 ≤ i → i < 1184 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_37 : ∀ i, 1184 ≤ i → i < 1216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_38 : ∀ i, 1216 ≤ i → i < 1248 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_39 : ∀ i, 1248 ≤ i → i < 1280 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_40 : ∀ i, 1280 ≤ i → i < 1312 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_41 : ∀ i, 1312 ≤ i → i < 1344 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_42 : ∀ i, 1344 ≤ i → i < 1360 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 1344 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1360 → Z 4 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z4_0) z4_1) z4_2) z4_3) z4_4) z4_5) z4_6) z4_7) z4_8) z4_9) z4_10) z4_11) z4_12) z4_13) z4_14) z4_15) z4_16) z4_17) z4_18) z4_19) z4_20) z4_21) z4_22) z4_23) z4_24) z4_25) z4_26) z4_27) z4_28) z4_29) z4_30) z4_31) z4_32) z4_33) z4_34) z4_35) z4_36) z4_37) z4_38) z4_39) z4_40) z4_41) z4_42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_8 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_9 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_10 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_11 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_13 : ∀ i, 416 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_14 : ∀ i, 448 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_15 : ∀ i, 480 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 512 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_17 : ∀ i, 544 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_18 : ∀ i, 576 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_19 : ∀ i, 608 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_20 : ∀ i, 640 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_21 : ∀ i, 672 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_22 : ∀ i, 704 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_23 : ∀ i, 736 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 768 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_25 : ∀ i, 800 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_26 : ∀ i, 832 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_27 : ∀ i, 864 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_28 : ∀ i, 896 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_29 : ∀ i, 928 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_30 : ∀ i, 960 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_31 : ∀ i, 992 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 1024 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_33 : ∀ i, 1056 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_34 : ∀ i, 1088 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_35 : ∀ i, 1120 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_36 : ∀ i, 1152 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_37 : ∀ i, 1184 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_38 : ∀ i, 1216 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_39 : ∀ i, 1248 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_40 : ∀ i, 1280 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_41 : ∀ i, 1312 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_42 : ∀ i, 1344 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_43 : ∀ i, 1376 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_44 : ∀ i, 1408 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_45 : ∀ i, 1440 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_46 : ∀ i, 1472 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_47 : ∀ i, 1504 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 1536 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_49 : ∀ i, 1568 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_50 : ∀ i, 1600 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_51 : ∀ i, 1632 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_52 : ∀ i, 1664 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_53 : ∀ i, 1696 ≤ i → i < 1728 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_54 : ∀ i, 1728 ≤ i → i < 1760 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_55 : ∀ i, 1760 ≤ i → i < 1792 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_56 : ∀ i, 1792 ≤ i → i < 1824 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_57 : ∀ i, 1824 ≤ i → i < 1856 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_58 : ∀ i, 1856 ≤ i → i < 1888 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_59 : ∀ i, 1888 ≤ i → i < 1920 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_60 : ∀ i, 1920 ≤ i → i < 1952 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_61 : ∀ i, 1952 ≤ i → i < 1984 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_62 : ∀ i, 1984 ≤ i → i < 2016 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_63 : ∀ i, 2016 ≤ i → i < 2048 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 2048 ≤ i → i < 2080 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_65 : ∀ i, 2080 ≤ i → i < 2112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_66 : ∀ i, 2112 ≤ i → i < 2144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_67 : ∀ i, 2144 ≤ i → i < 2176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_68 : ∀ i, 2176 ≤ i → i < 2208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_69 : ∀ i, 2208 ≤ i → i < 2240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_70 : ∀ i, 2240 ≤ i → i < 2272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_71 : ∀ i, 2272 ≤ i → i < 2304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 2304 ≤ i → i < 2336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_73 : ∀ i, 2336 ≤ i → i < 2368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_74 : ∀ i, 2368 ≤ i → i < 2400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_75 : ∀ i, 2400 ≤ i → i < 2432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_76 : ∀ i, 2432 ≤ i → i < 2464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_77 : ∀ i, 2464 ≤ i → i < 2496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_78 : ∀ i, 2496 ≤ i → i < 2528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_79 : ∀ i, 2528 ≤ i → i < 2560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 2560 ≤ i → i < 2592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_81 : ∀ i, 2592 ≤ i → i < 2624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_82 : ∀ i, 2624 ≤ i → i < 2656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_83 : ∀ i, 2656 ≤ i → i < 2688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_84 : ∀ i, 2688 ≤ i → i < 2720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_85 : ∀ i, 2720 ≤ i → i < 2752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_86 : ∀ i, 2752 ≤ i → i < 2784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_87 : ∀ i, 2784 ≤ i → i < 2816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_88 : ∀ i, 2816 ≤ i → i < 2848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_89 : ∀ i, 2848 ≤ i → i < 2880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_90 : ∀ i, 2880 ≤ i → i < 2912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_91 : ∀ i, 2912 ≤ i → i < 2944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_92 : ∀ i, 2944 ≤ i → i < 2976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_93 : ∀ i, 2976 ≤ i → i < 3008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_94 : ∀ i, 3008 ≤ i → i < 3040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_95 : ∀ i, 3040 ≤ i → i < 3072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 3072 ≤ i → i < 3104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_97 : ∀ i, 3104 ≤ i → i < 3136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_98 : ∀ i, 3136 ≤ i → i < 3168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_99 : ∀ i, 3168 ≤ i → i < 3200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_100 : ∀ i, 3200 ≤ i → i < 3232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_101 : ∀ i, 3232 ≤ i → i < 3264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_102 : ∀ i, 3264 ≤ i → i < 3296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_103 : ∀ i, 3296 ≤ i → i < 3328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_104 : ∀ i, 3328 ≤ i → i < 3360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_105 : ∀ i, 3360 ≤ i → i < 3392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_106 : ∀ i, 3392 ≤ i → i < 3424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_107 : ∀ i, 3424 ≤ i → i < 3456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_108 : ∀ i, 3456 ≤ i → i < 3488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_109 : ∀ i, 3488 ≤ i → i < 3520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 3488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_110 : ∀ i, 3520 ≤ i → i < 3537 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 3520 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3537 → Z 5 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z5_0) z5_1) z5_2) z5_3) z5_4) z5_5) z5_6) z5_7) z5_8) z5_9) z5_10) z5_11) z5_12) z5_13) z5_14) z5_15) z5_16) z5_17) z5_18) z5_19) z5_20) z5_21) z5_22) z5_23) z5_24) z5_25) z5_26) z5_27) z5_28) z5_29) z5_30) z5_31) z5_32) z5_33) z5_34) z5_35) z5_36) z5_37) z5_38) z5_39) z5_40) z5_41) z5_42) z5_43) z5_44) z5_45) z5_46) z5_47) z5_48) z5_49) z5_50) z5_51) z5_52) z5_53) z5_54) z5_55) z5_56) z5_57) z5_58) z5_59) z5_60) z5_61) z5_62) z5_63) z5_64) z5_65) z5_66) z5_67) z5_68) z5_69) z5_70) z5_71) z5_72) z5_73) z5_74) z5_75) z5_76) z5_77) z5_78) z5_79) z5_80) z5_81) z5_82) z5_83) z5_84) z5_85) z5_86) z5_87) z5_88) z5_89) z5_90) z5_91) z5_92) z5_93) z5_94) z5_95) z5_96) z5_97) z5_98) z5_99) z5_100) z5_101) z5_102) z5_103) z5_104) z5_105) z5_106) z5_107) z5_108) z5_109) z5_110
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_18 : ∀ i, 576 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_19 : ∀ i, 608 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_20 : ∀ i, 640 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_21 : ∀ i, 672 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_22 : ∀ i, 704 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_23 : ∀ i, 736 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 768 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_25 : ∀ i, 800 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_26 : ∀ i, 832 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_27 : ∀ i, 864 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_28 : ∀ i, 896 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_29 : ∀ i, 928 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_30 : ∀ i, 960 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_31 : ∀ i, 992 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 1024 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_33 : ∀ i, 1056 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_34 : ∀ i, 1088 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_35 : ∀ i, 1120 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 1152 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_37 : ∀ i, 1184 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_38 : ∀ i, 1216 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_39 : ∀ i, 1248 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_40 : ∀ i, 1280 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_41 : ∀ i, 1312 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_42 : ∀ i, 1344 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_43 : ∀ i, 1376 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_44 : ∀ i, 1408 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_45 : ∀ i, 1440 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_46 : ∀ i, 1472 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_47 : ∀ i, 1504 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 1536 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_49 : ∀ i, 1568 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_50 : ∀ i, 1600 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_51 : ∀ i, 1632 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_52 : ∀ i, 1664 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_53 : ∀ i, 1696 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_54 : ∀ i, 1728 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_55 : ∀ i, 1760 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_56 : ∀ i, 1792 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_57 : ∀ i, 1824 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_58 : ∀ i, 1856 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_59 : ∀ i, 1888 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_60 : ∀ i, 1920 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_61 : ∀ i, 1952 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_62 : ∀ i, 1984 ≤ i → i < 2016 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_63 : ∀ i, 2016 ≤ i → i < 2048 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 2048 ≤ i → i < 2080 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_65 : ∀ i, 2080 ≤ i → i < 2112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_66 : ∀ i, 2112 ≤ i → i < 2144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_67 : ∀ i, 2144 ≤ i → i < 2176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_68 : ∀ i, 2176 ≤ i → i < 2208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_69 : ∀ i, 2208 ≤ i → i < 2240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_70 : ∀ i, 2240 ≤ i → i < 2272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_71 : ∀ i, 2272 ≤ i → i < 2304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 2304 ≤ i → i < 2336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_73 : ∀ i, 2336 ≤ i → i < 2368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_74 : ∀ i, 2368 ≤ i → i < 2400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_75 : ∀ i, 2400 ≤ i → i < 2432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_76 : ∀ i, 2432 ≤ i → i < 2464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_77 : ∀ i, 2464 ≤ i → i < 2496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_78 : ∀ i, 2496 ≤ i → i < 2528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_79 : ∀ i, 2528 ≤ i → i < 2560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 2560 ≤ i → i < 2592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_81 : ∀ i, 2592 ≤ i → i < 2624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_82 : ∀ i, 2624 ≤ i → i < 2656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_83 : ∀ i, 2656 ≤ i → i < 2688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_84 : ∀ i, 2688 ≤ i → i < 2720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_85 : ∀ i, 2720 ≤ i → i < 2752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_86 : ∀ i, 2752 ≤ i → i < 2784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_87 : ∀ i, 2784 ≤ i → i < 2800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2800 → Z 6 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z6_0) z6_1) z6_2) z6_3) z6_4) z6_5) z6_6) z6_7) z6_8) z6_9) z6_10) z6_11) z6_12) z6_13) z6_14) z6_15) z6_16) z6_17) z6_18) z6_19) z6_20) z6_21) z6_22) z6_23) z6_24) z6_25) z6_26) z6_27) z6_28) z6_29) z6_30) z6_31) z6_32) z6_33) z6_34) z6_35) z6_36) z6_37) z6_38) z6_39) z6_40) z6_41) z6_42) z6_43) z6_44) z6_45) z6_46) z6_47) z6_48) z6_49) z6_50) z6_51) z6_52) z6_53) z6_54) z6_55) z6_56) z6_57) z6_58) z6_59) z6_60) z6_61) z6_62) z6_63) z6_64) z6_65) z6_66) z6_67) z6_68) z6_69) z6_70) z6_71) z6_72) z6_73) z6_74) z6_75) z6_76) z6_77) z6_78) z6_79) z6_80) z6_81) z6_82) z6_83) z6_84) z6_85) z6_86) z6_87
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_21 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 688 → Z 7 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z7_0) z7_1) z7_2) z7_3) z7_4) z7_5) z7_6) z7_7) z7_8) z7_9) z7_10) z7_11) z7_12) z7_13) z7_14) z7_15) z7_16) z7_17) z7_18) z7_19) z7_20) z7_21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1 : ∀ i, 32 ≤ i → i < 39 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 39 → Z 8 i = true := range_split (z8_0) z8_1
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootGz (zs : List Nat) (s : Nat) : Bool :=
  !(coversP pairsG s zs) || scr dom_F goalM s pool6G zs || cutHit s (ori zs) || found SS NN idx s (ori zs)

def zsOK (zs : List Nat) : Bool :=
  !(unorientedCov pairsG zs) || (List.range 9).all (fun s => !(decide (zs.length ≤ s + 1)) || RootGz zs s)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsChecked : xsM.sublists.all zsOK = true := by decide +kernel

theorem noRunAny (zs : List Nat) (s : Nat) (hs : s ≤ 8) (h : RunD dom_F goalM s zs) (hz : zsOK zs = true) : False := by
  have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) h
  have hlen := run_len h
  unfold zsOK at hz
  rw [hcov, Bool.not_true, Bool.false_or, List.all_eq_true] at hz
  have hr := hz s (List.mem_range.2 (by omega))
  rw [decide_eq_true hlen, Bool.not_true, Bool.false_or] at hr
  unfold RootGz at hr
  have hc := coversP_ok (by decide +kernel) pairsG (by decide +kernel) h
  rw [hc, Bool.not_true, Bool.false_or, scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_F roots_F goal_F 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_F goal_F := by
    have h0 : isConstB dom_F goal_F = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  exact noRunAny zs s (by omega) hrun' (List.all_eq_true.1 rootsChecked zs (List.mem_sublists.2 hsub))

end S_F

theorem low_F : Lower dom_F roots_F goal_F 9 := S_F.noCircuit

def uOf (r : Nat) : Fin 5 := ⟨r / 5 % 5, Nat.mod_lt _ (by decide)⟩
def vOf (r : Nat) : Fin 5 := ⟨r % 5, Nat.mod_lt _ (by decide)⟩
theorem roots_bits : ∀ r : Fin 25, roots_F.map (·.testBit r.val) = PEqualNP.Represents.oneEach (uOf r.val) (vOf r.val) := by decide +kernel
theorem dom_F_lt : ∀ r : Fin 25, dom_F.testBit r.val = true := by decide +kernel

theorem lower_to_side (A : Fin 5 → Fin 5 → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 25, T.testBit r.val = A (uOf r.val) (vOf r.val))
    (hncT : ¬ IsConst dom_F T)
    (hlow : Lower dom_F roots_F T lb) :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, FanInTwo C → PEqualNP.Represents.Represents A C → lb ≤ C.gates.length := by
  intro C hfan hrep
  have hsup0 : ∀ v ∈ roots_F, Avail mask256 roots_F v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_F hfan 0 roots_F roots_F rfl hsup0
  set out := (execN C.gates roots_F).getD C.output 0
  have hout : out &&& dom_F = T &&& dom_F := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 25
    · rw [dom_F_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_F r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_F).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_F)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hrep (uOf r) (vOf r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_F.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_F < 2 ^ 25 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_F).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_F &&& mask256 = dom_F := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_F = T &&& dom_F := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_F, hd63, hout]
  have hnc_m : ¬ IsConst dom_F (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_F roots_F w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_F, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_F roots_F 0 roots_F from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  omega

theorem main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398433 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hfan, _hrb, hsz, hrep⟩
  have h := lower_to_side (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398433 (5 * i.val + j.val)) 18398433 9 (by decide +kernel) (by unfold IsConst; decide) low_F C hfan hrep
  have h2 : C.gates.length ≤ 8 := hsz
  omega

end PEqualNP.Outside.L_meta_120115_aux

theorem PEqualNP.Outside.L_meta_120115 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398433 (5 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_120115_aux.main
