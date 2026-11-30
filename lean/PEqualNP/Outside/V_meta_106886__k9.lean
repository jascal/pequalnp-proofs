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

namespace PEqualNP.Outside.V_meta_106886__k9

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

def dom_F : Nat := 0xffffffffffffffffffffffffffffffff
def goal_F : Nat := 0xfffffff8fffffff8fffffff8f0000000
def roots_F : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_F
def pairsG : List (Nat × Nat) := [(3, 35), (3, 67), (4, 36), (4, 68), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (8, 40), (8, 72), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50), (64, 68), (64, 72), (64, 80), (65, 67), (65, 69), (65, 73), (65, 81), (66, 67), (66, 70), (66, 74), (66, 82), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 96, 96, 96, 97, 97, 97, 97, 98, 98, 98, 98]
def r2sG : List Nat := [35, 67, 36, 68, 37, 69, 38, 70, 39, 71, 40, 72, 41, 73, 42, 74, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50, 68, 72, 80, 67, 69, 73, 81, 67, 70, 74, 82, 100, 104, 112, 99, 101, 105, 113, 99, 102, 106, 114]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_F.map (· &&& dom_F)
def goalM : Nat := goal_F &&& dom_F
def NN : Nat → Nat
  | 3 => 42
  | 4 => 207
  | 5 => 404
  | 6 => 305
  | 7 => 69
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff3b7cbcfefc8e9df26a9315ee91fee6e4217c11d776b3e0d6633ea5d478f7b9d1698c9dd13e874fc7475656c355bb0cc26ec717bbad4098b592cdb2b45fda49b3ee3cfaa21e77c99f85b0d89c16afde9aba846896af6d659507cc2b6f1f5fdb6be4438c6a1f2867640fa17f623a4dca5fc28d415231701d51d040df466ef3a332cb3d3e2c45bd422bcb02862a02be782089e58b1462e0181334ac8410f079aa045a22ea002b9bf3
  | 4, 0 => 0x54bde10e547d52e653eb631453a3aaed53837b905371fa474f95bee94f6f4ae04d55ca584b7228f249a8276f486688f943b8752f4340e43b3fc882d23cebb5823c55192a3b37dbc33b1264313aaffc98374675f93647f49a3481814c33f0e58333a52e43327a5d0a322681af3219019e30c223722fd8ba262cb1f0572ca494612b84ab3029597a20276384d226eccf3126be41d326bd68cb267aaa442644a2c1257b5ea820e2cd6919b71f1f1611f7ef15d926ee15b1a06b14c0408113c7ecc11334ac84128a840c12310d90121745331129a8b70c00d60d0ad42f920ac599110868632307ea8eb905fba05304e7e26803635ac10302ce47025c0b8601df1d46
  | 4, 1 => 0xa091a83a9fd825199e9b0c789d603aa59caca8f49c16afde9b263f409a2d7e369a27eb8b97ac00d4975b4b12974de7da96b485e89606876f95ee323a95d9377994999d1194838a2093410c9f901f12228f8fe19a8ddf1ca78d3e66998add51848abc8d6b894569ee88cdd77f88bf27ea888f47b8870940f2843f8c79821e06e78082222b7e664b5d7c810d467c669ae37bc01df2787029c177fe3e9d77068b587622145273674f1f718563b9702d6cc3702559736f57dbc26f1f5fdb6d062b766b9d2a8d68191fd063739618633f449d6246e9db60b98a055fc1593f5f9db4685f1dd1b25b67c6275b2598055aa3c6cd57efb95456c185c05637da10555a7696
  | 4, 2 => 0xf4e9b950f45bc978f408b168f3849789f1e9f889f172a355f0812324f027d7e3ee12da57eb28ed35e97bc009e919a374e79fea66e68110bce6451a01e34bd2e8dfa3891ade8aafcbde04f3d7dd11e0e7da5d4143da46728eda3c46a1d8dc3056d6540fbad63bce58d63b67afd3a814e6d30caa1bd2f13eafd028c2d9ce95a6f4cd268865cd1f0310ccd50d66cc08da34cbc70aa3caf33ddbca8ff6edc4ca4609c3c2a2b0be319d32bc87319dbc683493b8f12315b7a4c666b691ff0bb5c37814b58697bbb4e36485b356a82db2ac3917b1e43605b0b56b21aebeeabbaea01662ab4a3988a8ebf2e0a738e309a63933a1a5f0c10ca5c72706a522603fa1b6851e
  | 4, 3 => 0xffe88eb2ff7bc709fe07315efde88917fd1abd40fb8158dffb4950e6fb1ee751fb058ea1f91fa6eef78aa49df629db75f611db8df57f13f9f505e5cf
  | 5, 0 => 0x273f51ea2705a1fe26c6492724fdaf6d236f7a0d22a4d63c2217890721cdfcdb215a769620e2cd69209eba23207e31e5205401671c6909921c0179541b4562471b3c76f319e0e8f6199a5f9b1983d88b1902c9631887a9591734ee2216f8fed116be53a81699835714fa018e13b59c15129ce0bd10b361a110abdc4c1061e6a2100782c70f95b3700f72f41f0f53e3df0ef75b880e8017170e25a2cf0db0599c0d4fd6e60d4d2c630cf67ce80c75825a0c673dc80a781cd90a50565709784a4808237b8907ea8eb907c2af20074f7bec06f10952067cd5760644718005fb2a4c0591ca7603d6fbd6031aaed1026ceb4c02463551023b171a0028b787001f404c
  | 5, 1 => 0x46f033fd46df8e7746833af845e8e4c2457b979f453400d44308a04542ebad7441ab48de4175625340df7f0e3ffd1bc03f26d35c3ed62a223e9267dd3e2129823d95f18e3b89f0513b177dd93b0560713aaa18043a52b546396fbc4f390bed3538de3c5c37e8a2b437b7a69c37958aa4374dee3236e5091d36c0e4de36719c64366aae1435961a3d3576d1c5354137c934ff7c91344254b3332c7b4732a129c93219019e319fb3933157350030be568a308de2702fd8ba262fa4701c2f7295872f5989062ed5143d2ec05b3d2d3730902d032e772ccbcf992ca67cb02c6dfb042b2cc3a22a8f3a5e2a0de9f82a03985d29d1f33d28ecf99527f228902780a3dc
  | 5, 2 => 0x703ec993702559736fbdf1bc6f11846c6efbe1c86ef7928f6c84d6206c11c5266af05e0e6ad298636ab5f85e6a79a86d6a4a42076a00219769d17bfd69b473fc699d266d69694415690837e46905a6c66674fcc365fa5fcd65c3a137654cfdb96504c7d7646fa6a5641323b261b1840b61a22e4c616729696136ee2e60f8ec7f5f9db4685ed495935dc555465d3389cc5ab322a85966002a5754c5fd56fccc1056175d4855f656e155a41e6f556109d5549625665493695a508fc4f650493be54f95bee94f6d69d14f41613e4f074b3d4e52724d4e2f6fa24d3fd0c54cc741134cad2e794bf53c5f4b88e97b4b7767f549796b174948a203488f614b470c22be
  | 5, 3 => 0x9ddc5b259be850c59ac4216598e74fd297caecde97ac00d49785916f971054cc97097ee396b2a87d9580e1b093ea027f93aa98fa93270e3293229825920230eb916e267a90e2a394905c92a98e3567ce8db9cafc8d3500ab8bf362358a9291f889b30b89899541508986123b896938bd8845bdb1849acc4b823380ce8217edbd81d2921280d8c92180d0b66b80788ebe7fd2c21c7eeaf77d7ec4b4ff7e9f3d6d7e3cd5d47de31cd67ca9b8bc7be4152079dab3c679500c80790d9c45789003967856e9ea77fe3e9d77fc50197614be677607364675cf718f75aa64f575a5dada744efcae73c5e3197370c73373659362732b9844717c4ff871399fb770fd8d8b
  | 5, 4 => 0xcbd67bc1cafeb392caf1b08dca961a2eca1f7de8c98fac8ac8ede397c7cc65b5c7aaf14cc77f7d66c5aae023c5a15e40c40efb67c249add5c1e3de6dc184400ec0a3ec83c00de682bf4cf72ebf45d922bf0b8e37bd2fb52bbd0cee34bbfd02fdbb8b17d9ba1fe8b3b9c1fd36b9aeed8eb80af455b6f4285bb6a14813b64f43cab5068adbb3ba45ffb3b232afb11be8b1b09304b2b035a78daf6048ccaf3fb279af2a03c9ada9a57bace161b8abe910a8abc92060aba5f90cab59a998ab59296eab126f0faa8f61e9aa6b1578a9883290a72b98fda7006f54a5604736a44ce8cca4466341a34e327ba32a8da49ef49f639eb271419ea7fc409e9b0c789e30a009
  | 5, 5 => 0xeed712c4eed3a560ee6d7f6ced561f7cec9d13dfec78cc1cec10b77aeac5bc45e9e5edc1e9d214bfe97d9a48e9744c07e8af397be80d844be80b6228e74a8c0ae734048fe6be3e2be68110bce62c29e8e61c712ae4d1c94ee42a4438e3e9ef3de364fe55e227e5b4e142732ae0398230dfae1de6deef8327deb3187cddd4ec15ddba5772ddb4c4c7db38da10dadac116da415f24d99360abd97b0b76d973782ad8acaa62d83e17d2d83dfa34d826764dd810635cd6cde5dbd676d5fdd6449a85d5a45803d53c707fd4c9eba3d3cb2fb4d3abeb5ed0da7ffcd089d17fd03aa6c0cf132378cf0b02bcce6a2ac0cda36cf3ccdd1945ccd2d532ccd2432acc5ab0bb
  | 5, 6 => 0xfff50dcffff0f899ff7ddb18fe512ee1fdb2616afb8b9789f9505150f941965df8cdae06f7014ee5f6155897f57511a2f5710f41f5202372f442445df2dfdbfaf231f6a4f22cef9ef1eadb7eef6accea
  | 6, 0 => 0x39a231d3385a3d02380838b936e6867b35becfe03577b4ba32f7a62632c5139031fa58a831de8d1d30f8a76830e2f8b83029ed1b2dc2dfc42dbd1a322da205972d5eedfb2d121e5d2d0125432ad765462a4b17672a0de9f829b9032429a94a6628ecf99528cac30b288fbe28285ea28a27b71d7427193c252605ddbb246e4b3d233af722227c5c632161c551205401671d1eeba01d0051661bcaf10e1bcad37018fd78b518c949bb18c273d214e00321146759381416aabb13c77ffc1297dbf81130462f1069f281105fae6e0f6354fd0e8b8cce0dac57240c4b86e70b6c00780b0c56a209feb2a007c4f17b0653c13a0570b7a90430c5bf03d0e2ac02d2b25e
  | 6, 1 => 0x700bbc326ffad4406fbdf1bc6f663ebe6e1c139a6dc9ac696d9071996c79d2d16b0d7d186acc2b266ab5f85e69c6793a690380f9668abe3d65c3a137655ad61764e74fd2646fa6a5640b0b2163e0daa362fb681961a22e4c616729695f8de1045d84b8b85d10b1c75c1482955a85d80d5a659f515886daca55f656e153945c0352ffcd5b513d32d850da059f5091cd7c4ff417044e960e344ddd2f934cb7a8814c705a914bb054c54b846afa4b7767f54b4f885c4aa6d8864a7de28e4a09aeb249d14abc49880388491ea3b247f94b2a4763d51246a7880d45d30e8d45c7f0564402a2c443d7d83f43b590c3437dd1d5425ce172413f3aa640c483263c5a8742
  | 6, 2 => 0x9b3ccd7a9a89a54c9a409e489983301d98ede31198204296980314bb941c9e3293e1a1d09322982592fa430d9294247991c077b691bc48de90ccaa0190541a4f903a07b58f15c2b78f0621528eaf71d78d0644538c1c3a878b313f378a98fbfa897ba40f896938bd890870db88c0da108835ca65867886b08538221a846c584a8425e03b8389f4fc81e1ac7681ae02be8136d00780d0b66b800a23d07f6b56597f3389147ddf8e827c6b15987b1216297a86a2f57a7d51517a71e2597a4dbe1a79fe75a079f787507922f37977cf2def762e030575a5dada74e40e3c744b2fc6741abbac73eaeb937331495872e662427261ed79724d347970c409cc709007b3
  | 6, 3 => 0xd248b9e5d1c2410ad0da7ffccfe86491cef8c5b4ce803602ce662368cd221a8ccd12eb77ccf611f9cbd296edcb326006c8c517adc6ecf5c3c5c05a0ac5a4c6f9c45d8fa7c35f9b58c1b610afc16ff612bd678d02bc9a7581bc1cdcd2bbe3c326bb8b17d9bb892955b9a197a3b9709b8bb95c4acbb823a303b80af455b6fa2cb8b6b87180b5fb49a2b5092934b4c678f3b45a1eb8b3b232afb34acaf8b288bb04b2846bcbb15d650bb12b8a76b011af5caf056e46ae5f719fae42d19aae26eff3ad8cfad3ad54bea7ad414d38acf61d51ac928002a9873909a9334bbca8d9d6f5a8be96eda6b6a45ca53e5d47a4f402a5a4c3c76aa32a8da4a0c063089e9b0c78
  | 6, 4 => 0xff9c11c5fd9d0a0ffd4ed672fb97cd91fb93a8b5fb09016ffa48f885fa2e214ff9dc1d06f9b54508f8936417f57ed808f4a8c1edf3c280c9f33544e7f2ed2208f0b0877ef06e3af4f0158e54eee682d4ee3dcb0fee1c3b25edcaba15ebf41b69eb6d68ebeb223904e8ed2072e7d9c208e77c9626e705f2a8e62c29e8e35b233be2b1e16ee234d57ce227e5b4e1693461df7e4a35df752a01deec7ebbdb38da10da96581fda3f81b9d90dbaecd70629ebd6b3e76ed64f1a55d64c5e49d4faffb6d3e96be5
  | 7, 0 => 0xf1b3c92fe77c9626e35b233be227e5b4dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c45d8fa7c2f82f95be137c31b777c4cfb398956eb34acaf8b2f317faac905a35aa83b7faaa179779a4f402a5a31aba40a11191f49983301d9222e770904481bd85e9baae7be7163e7b9511f56c79d2d16aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe429b90324227957f72054016719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 7, 1 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47
  | 8, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000888800008888000088880000888800000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff00000000000000000000000000000000ffffffff
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0808080808080808080808080808080800ff00ff00ff00ff00ff00ff00ff00ff00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa008800880088008800880088008800880000ffff0000ffff0000ffff0000ffff
  | 0, 2 => 0x888888880000000088888888000000008888000088880000888800008888000088008800880088008800880088008800808080808080808080808080808080807777777777777777777777777777777755555555555555555555555555555555333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 3 => 0x888888888888888888888888cccccccc888888888888888888888888aaaaaaaa888888888888888888888888888888888888888888888888888888888888000088888888888888888888888888008800888888888888888888888888808080808888888888888888888888880000000088888888888888880000000000000000
  | 0, 4 => 0xa8a8a8a8a8a8a8a8a8a8a8a888888888a8a8a8a8a8a8a8a8a8a8a8a800000000a8a8a8a8a8a8a8a88888888888888888a8a8a8a888888888a8a8a8a888888888a8a88888a8a88888a8a88888a8a88888a888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0888888888888888888888888ffffffff
  | 0, 5 => 0xaa88aa88aa88aa88aa88aa8888888888aa88aa88aa88aa88aa88aa8800000000aa88aa88aa88aa888888888888888888aa88aa8888888888aa88aa8888888888aa888888aa888888aa888888aa888888aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0
  | 0, 6 => 0xaaaa8888aaaa8888aaaa888888888888aaaa8888aaaa8888aaaa888800000000aaaa8888aaaa88888888888888888888aaaa888888888888aaaa888888888888aaaa0000aaaa0000aaaa0000aaaa0000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00
  | 0, 7 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa00000000aaaaaaaa00000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000
  | 0, 8 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 9 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8c8c8c8c8c8c8c8c8c888888888c8c8c8c8c8c8c8c8c8c8c8c800000000c8c8c8c8c8c8c8c88888888888888888c8c8c8c888888888c8c8c8c888888888c8c88888c8c88888c8c88888c8c88888c888c888c888c888c888c888c888c888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 10 => 0xcc88cc88cc88cc88cc88cc88cc00cc00cc88cc88cc88cc88cc88cc8888888888cc88cc88cc88cc88cc88cc8800000000cc88cc88cc88cc888888888888888888cc88cc8888888888cc88cc8888888888cc888888cc888888cc888888cc888888cc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 0, 11 => 0xcccc8888cccc8888cccc8888cccc0000cccc8888cccc8888cccc888888888888cccc8888cccc8888cccc888800000000cccc8888cccc88888888888888888888cccc888888888888cccc888888888888cccc0000cccc0000cccc0000cccc0000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 12 => 0xcccccccccccccccccccccccc00000000cccccccccccccccc8888888888888888cccccccccccccccc0000000000000000cccccccc88888888cccccccc88888888cccccccc00000000cccccccc00000000cccccc88cccccc88cccccc88cccccc88ccccc8c8ccccc8c8ccccc8c8ccccc8c8cccc8888cccc8888cccc8888cccc8888
  | 0, 13 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaddddddddddddddddddddddddddddddddccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc88888888
  | 0, 14 => 0xf0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeecccceeeecccceeeecccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeecceecceecceecceecceecceecceecceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaecececececececececececececececec
  | 0, 15 => 0xf0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000
  | 1, 0 => 0xf8f8f8f8f8f8f8f8f8f8f8f888888888f8f8f8f8f8f8f8f8f8f8f8f800000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f8f8f8f8f8f88888888888888888f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f8f8f8f888888888f8f8f8f888888888f8f88888f8f88888f8f88888f8f88888f888f888f888f888f888f888f888f888
  | 1, 1 => 0xfafac8c8fafac8c8fafac8c8fafac8c8fafaaaaafafaaaaafafaaaaafafaaaaafaf8faf8faf8faf8faf8faf8faf8faf8faf8faf8faf8faf8faf8faf8f0f0f0f0fac8fac8fac8fac8fac8fac8fac8fac8faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0
  | 1, 2 => 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafafafafafafafafafaaaaaaaaafafafafafafafafafafafafa00000000fafafafafafafafaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaafafaf8f8fafaf8f8fafaf8f8fafaf8f8fafaf8f8fafaf8f8fafaf8f8f0f0f0f0
  | 1, 3 => 0xfcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8f0f0f0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfca8a8fcfca8a8fcfca8a8fcfca8a8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfca8fca8fca8fca8fca8fca8fca8fca8
  | 1, 4 => 0xff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcfcfcfcfcfcfcfcfcfcfc00000000fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 1, 5 => 0xff888888ff888888ff888888ff888888ff08ff08ff08ff08ff08ff08ff08ff08ff00ff88ff00ff88ff00ff88ff00ff88ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff000000000000000000
  | 1, 6 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff88ff88ff88ff88ff88ff8888888888ff88ff88ff88ff88ff88ff8800000000ff88ff88ff88ff88ff00ff00ff00ff00ff88ff88ff88ff888888888888888888ff88ff88ff00ff00ff88ff88ff00ff00ff88ff8888888888ff88ff8888888888
  | 1, 7 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaff88ffaaff88ffaaff88ffaaff88ffaaff88ffaaff88ffaaff88ff00ff00ffaacc88ffaacc88ffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ff00ff00
  | 1, 8 => 0xffccccccffccccccffccccccffccccccffccaa88ffccaa88ffccaa88ffccaa88ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaa00000000
  | 1, 9 => 0xffccffccffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ffccffccffccffccffccffccccccccccffccffccffccffccffccffcc00000000ffccffccffccffccccccccccccccccccffccffccccccccccffccffccccccccccffccff88ffccff88ffccff88ffccff88ffccff88ffccff88ffccff88ff00ff00
  | 1, 10 => 0xfff8fff8fff8fff8fff8fff8f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 1, 11 => 0xffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff000000000000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffafffafffafffafffafffafffafffafff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8fff8ff00ff00
  | 1, 12 => 0xffff8888ffff8888ffff0000ffff0000ffff8888ffff88888888888888888888ffff8888ffff0000ffff8888ffff0000ffff888888888888ffff888888888888ffff0808ffff0808ffff0808ffff0808ffff0088ffff0088ffff0088ffff0088ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000
  | 1, 13 => 0xffffaa88ffffaa88ffffaa88ffffaa88ffffaa88ffffaa88ffffaa88ffff0000ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffff0000ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff8888ffff8888ffff888888888888ffff8888ffff8888ffff888800000000
  | 1, 14 => 0xffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffc8c8ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaffffaaaa00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 1, 15 => 0xffffccccffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffffccccffffccccffffccccccccccccffffccccffffccccffffcccc00000000ffffccccffffccccccccccccccccccccffffccccccccccccffffccccccccccccffffcc88ffffcc88ffffcc88ffffcc88ffffcc88ffffcc88ffffcc88ffff0000
  | 2, 0 => 0xfffff8f8fffff8f8fffff8f8f0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 2, 1 => 0xffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffffff00ff00ff00ffffff00ff00ff00fffffcfcfffffcfcfffffcfcfffffcfcfffffafafffffafafffffafafffffafafffff8f8fffff8f8fffff8f8fffff8f8fffff8f8fffff8f8fffff8f8ffff0000
  | 2, 2 => 0xffffffccffffffccffffffccffffffccffffffaaffffffaaffffffaaffffffaaffffff88ffffff88ffffff88ffffff88ffffff88ffffff88ffffff88ffff0000ffffff88ffffff88ffffff88ff00ff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffffff00ffffff00ff00ff00
  | 2, 3 => 0xffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000
  | 2, 4 => 0xffffffffffffffff8888888800000000ffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000
  | 2, 5 => 0xffffffffffffffffff00ff0000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffff8888888888888888
  | 2, 6 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff88888888ffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000ffffffffffffffffff00ff00ff00ff00
  | 2, 7 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x99b85589a499c255877499ba95888499c21587d499b7d5889499be1587d499ba96c7d499bad567d499b855c7d499b85588c49c385687d499b89587d499ba9587d499c554c7d499b85589e499b85587f4
  | 3, 0, 1 => 0x99b855a7d499b85b07d499b85587e499b856c88499b8d587d499c4dc27d499b85787d499b855890499bb1587d499b855888499b85707d499b85b276499bd9587d499b856c7d49cba1587d499bad587c4
  | 3, 0, 2 => 0x99c1dc2ac499b85887d499b85548949bb855886499b856e7b499b85907d499c51587d499b85aeac499b816e7d499bb9587d4
  | 4, 0, 0 => 0x4cdd4ac3ea4ce5ce1562256670470ab03ab3370ab0fa52599b85587d2b2ccdc2d53e87564d1970ab4fab3370ab0fa59599b8558913eaccdc2ac449f564d1970ab0fcb3370ab14897599b8558803eaccdc2ac3e869666e1561f458b3370ad1587d5
  | 4, 0, 1 => 0x99b85588b3eaccdc2aa3e875666e1561f464b3370ab1087d599b85587d2facce12e1561f5666e15b1f48ab3370ab11277599b95587d0eaccdc2ac3e8a5666e1561f4aeb3370aacfa1d599b85587d262ce666eb561f5666e1561f43cb3387384fa1d5
  | 4, 0, 2 => 0x99b8558883eacce60e15b9f5666e15627cfab3370ab0fa3a599bf9eaac3eacce32e15b1f5666e870ab0fab3370ab0fa5e599ba9587d202ccdc2ac449d96672670ad8fab3370ab0fa58599b856e7d0aaccdc2ac3e865666e1561f448b33752b0fa6c5
  | 4, 0, 3 => 0x99c15587d0eac9a3315531f5666e1561f03ab3799b855889599c0d587d0eaccdc2ac44115666e15bab0fab3370ad8fa19599b85588d3eaccdc2ce619f5666e1561f496b3370b49581d593465c2ac3faccdfef4561f5666e1561f438b3370ab0fa235
  | 4, 0, 4 => 0x99b85a27d0eacce18e13e875666eb56298fab338cb855888599ba9587d0eaccdc2ac3e8d5666e15620c3ab3370ab0fa60599c99c2ac442cce64eb561f5666e1561f40ab3370ab0fa2d593465c4ac3eac9a32ea561f5666e1561f49ab3370ab10a1d5
  | 4, 0, 5 => 0x99c01c2ac0eacddc2ac3d075666e1561f41ab3370ab11019599b856e7d152ccdc2b7531f5666e1561f472b33752b0fa67599b85588f3eaccdd6ac3e9dd666e15aab0fab3370ab1027d599b85587d18ac9a32e1571f54013370ad8fa93370ae5587d5
  | 4, 0, 6 => 0x99b856e7d3b2ccdc2ac4d9f56670d561f43ab3370b25587d599b856c7d202ccdc2ac3e89966710709f43ab3370ab0fa4959c385527d0eaccdc2bb561f5666e1561f4c2b336fab0fa1d599b856c7d362ccdc2ac3e951666e1561f456b3381385581d5
  | 4, 0, 7 => 0x99b85587d102ccdc2ac3e895666e1561f43ab3370ab0fa5d599c8dc2b73ea80266e156221266e1561f4b8b3370ab0fa09599b856e7d28accdd6e1561f5666e1561f4aab3370abd587d599b8558890a2ccdd6ac3e859666e15622442b3370ab0fa365
  | 4, 0, 8 => 0x99b855888362ce266e15b9f5666e1561f44eb268cb856c7d599b91c2ac3eaccdc2ac3e889666e1561f43eb3370ab0fa34599c494c7d0eaccdc2ac411f5666f770ab0fab33702b0fa1d599b85587d312c9a3309561dd666e670ab0fab3388ab0fa1d5
  | 4, 0, 9 => 0x99b858cac3eaccdc2b0561f56672575ab0fab3370af5587d599b85627d0eacce2ae1561f5666ea561f48ab3370b51581d599c1958770eaccdc2b63e875666e15622080b3380ab0fa1d599b85587b0eaccdd2e1561f5666e1561f450b3373ab0fa1d5
  | 4, 0, 10 => 0x93465c2ac442ccdc2ac3e96d666e1562952cb3370ab1307d599c65d4ac3eaccdc2ac3e8dd64d1970b64ecb3377b85587d599b858aac3eacce4cea561f5666e1561f45eb3370b41581d599b85587d252ccdc2b63e99d666e1561f4a6b3370ab10e7d5
  | 4, 0, 11 => 0x99b856cac3eaccdc2d33e875666eb561f466b33752b0fa19599b85b2ac3eaccdc2d63b075666e1561f436b3370ab0fa30599b8564ac3eaccdc2ac44075666e156218fab3387ab0fa1d599b85587d1daccdc2ac3e941666e1599f43ab396f2b0fa1d5
  | 4, 0, 12 => 0x4cdc2ac4419d666e15622490b3370ab0fa4f599bb5c2ac3eaccdc2cf611f5666e1561f49cb337cb85587d599b85587d1c2ccdd6ac3e96964d1971ab0fab3370ab1387d599b85587d172ccdd4e1561f56672170ab112b3470ab0fa195
  | 5, 0, 0 => 0x99b8574ac3e9b18013370ab1127d599b85587d0e845a4d19832b0ee1d699b856eac3e915a66f570ab0fa1d699b8558923e9b1a66e1561f4d80a699b85587d0e855a670270ab0d845699bc5c2ac3e9b1a66e1561f4ce1d699b8558a03e915a670070ab0d845699c7dc2ac3e875a6ee1561e8d8456
  | 5, 0, 1 => 0x99cc1c2ac3e875a4d1970af5587d699b85589d3e915a4d1970ac4fa1d699c41c27d36115a4d198ab85587d699b85587d34115a670b70ab0fa45693469c2ac3e875a672a70ab0fa1d697c65c2ac3e875a70e1549f4d845699b85587d3611da66df561f4d845699b85587d360fda4d2370a9cfa1d6
  | 5, 0, 2 => 0x99bd5c2ac3e99da4d1970b15587d699b85587d36105a66e16eab0fa1d69346dc2ac3e85da66ff70ab0fa1d693465c2d056075a66e1561f4c045699c65c2b7561f5a4d1970ab0fa4a699c35587d36115a4d1970ab0fa53699c99c2b7561f5a4d1970b19587d693465c2b0561f5a4d258cbad587d6
  | 5, 0, 3 => 0x99b859eac4b9f5a4d1c70ab0fa1d699c65c2ac3e981a4d2270ab0fa1d699c45587d36115a672670ab0fa60693465c2ac3e96da66e156228fa6c699b8558893e9b18013370ab0fa29593465c2ac4c1f5a66e1562949045699b85587d36115a4d1977b85587d699b8598ac3e915a66fc70ab0fa456
  | 5, 0, 4 => 0x99b85587d228e5a66e1561f4de6c699b85587d0e84da66f5561f4d833699c494c7d36115a66e166ab0fa456934661eac3e875a672170ab0fa1d693465c2ac3e8eda66e1561f48a0b693465c2ac3e941a66e1561f4d83d693465c2b33e875a66e156294fa45699b81587d36115a66e1561f48a316
  | 5, 0, 5 => 0x99b85587d24075a66e167b0d587d693465c2d9561f5800e1561f43a00593465c2d63b075a66e1561f4c61d699c99c2ac3e8c5a66e1561f43a046004cdc2ac3e96164d1970ac9587d699bfdeae1561f5a66e1679f4a245699c59c2ac3e9b18013370ab0fa19599b85587d0e821a5d1970ab0f21d6
  | 5, 0, 6 => 0x99b8558a23e915a66e1561f4d445693465c2ac4e1f5a672670ab0fa39699b85587b36115a66e1561f4d829699bcdc2ac3e9b1a4d218cb855889699b8586ac3e961a4d1970b4cfa1d69b4cdc2ac3e875a4d1975ab0fa33699c65c2ac3e8c5a66e1561f4d80e699b85587d399b1a66e165ab0fa456
  | 5, 0, 7 => 0x93465c2ac401f5a66e1561f4d844699b85a8ac36115a4d1970ab0fa2c699c19587736115a673270ab0fa1d693465c2ac44921a66e156294fa29699b85587d2283da4d1976b85587d699b8558a13e915a66e15629cfa1d699c65c2ac3e8e5a4d197cb85587d693465d6ac3e969a6701561f4d8456
  | 5, 0, 8 => 0x4cdc2b7561f5666e167ab0fa31699b859eac3e901a66eb70ab0fa45693465c2ac3e965a66e1561f47c1d699b8558a63e87580133561f43a08599b85acac3e875a4d1970ab1227d699b85587d36161a4d1970ab1127d699cb9c2ac3e875a66e1561f4d819699b85587d0e8618013370ab03a105
  | 5, 0, 9 => 0x4cdc2ac3e9816671975b85587d699465baac3e875a66e1561f4ee1d699c99d6e1561f5a4d1970ab0fa4c6934661ce13e875a66e156224fa1d69749a32e156225a66e1561f48a1d693465c2ac3e949a66e1682b0d84568cb85587d0e80da671870ab0fa1d699b85587d15075a66e1561f480196
  | 5, 0, 10 => 0x99bf9c2ac3e915a66e1561f4ec1d693465caac3e875a66e15bab0fa6c69ab85587d36101a66e1561f4d806699c65c2ac3e875a671270ab0fa1d69cb79587d36115a4d1970ab0fa29699b8558a43e915a66f070ab0fa6c699c99c2ac3e875a66e15625cfa6c699b85587d38115a531970ab0fa1d6
  | 5, 0, 11 => 0x93465c2ac3e8918013370ab0fa31599b8586ac3e9b1a4d1970ab1167d699b85587d33115a66e1561f4a21d699b8558a83e875a66e1562a4fa1d693465c2ac3e8c9a670f561f4d845699b85587d33915a4d1970ab1087d69346612e1561f5a66e1562952e7d693465c2ac449dda672c70ab0fa1d6
  | 5, 0, 12 => 0x99b8586ac529f58013370ab0fa39599b85587d0e831a66e1699f4d845693465c2ac449d9a66e1561f48a07699b8558963e9b1a4d1970ab0fa58693465c2b73e855a4ce1561f43a01699b8558a33e915a4d1970ab0fa19699b85ac7636115a672370ab0fa1d699b857cac3e9b1a66f270ab0fa6c6
  | 5, 0, 13 => 0x99b859cac3e915a66e1602b0fa6c699bfdc2ac3e915a4d1970ab0fa23699b85587d0e859a66e1561f43a1969849a32e15b9f5a4d1970ab13e7d693465c2ac3e8e9a66e167ab0fa1d699b85587d36109a66e1561f43a00699b85587d32875a66e1561f4f41d699b85587d36181a671d70ab0fa1d6
  | 5, 0, 14 => 0x99b85587d360e5a4d1970ab11a7d699b85587d389b1a670a70ab0fa6c699b85aa7d36115a4d1970ab0fa4b693465c2d256075a6f3370ab0fa1d69c4cdc2ac3e875a66e1561f4d831699b85587d32115a66e1561f4d840699c19c2ac3e875a5b1970ab0fa1d699b8594ac3e915a66e1561f4f01d6
  | 5, 0, 15 => 0x99b85587d28115a66e1619f4d82a699b85587d36119a4d1970ab10a1d699b85567d361158013375b85587d599b85587d3610da4d1981ab0fa1d699b8558973e875a66f570b3d587d699c39c27d36115a670470ab0d845699b85587d33865a66e1561f43a12693465c2b7561f5a66e156294fa406
  | 5, 1, 0 => 0x99b85547d36115a66e1561f4e44569a4cdc2ac3e875a672670ab0fa50699b85587d35915a4d1975ab14c7d699b8586ac3e875a66e1561f4f21d693465c2ac3e8d5a4d1970ab1061d693465c2ac3e981a65268cbad587d693465c2ac3e815a66e15bab0fa1d6004cdc2ac3e87564d1970ab0fa2d6
  | 5, 1, 1 => 0x99c5dc2ac3e915a4d1970ab1027d693465c2ac3e8c5a66eb70ab0fa6c693465c2b9561f5a66e1561f4e845699b85b6ac3e915a4d256e2b0fa1d693465c2d13e875a671970ab0fa50699b8558993e915a66e16f2b0fa1d699b8558973e99da4d1986384fa1d699b8558933e9b1a4d2070ab0fa1d6
  | 5, 1, 2 => 0x99b8558a53e875a4d1970ab0fa0d693465c2b73e8a9a66e156224fa45699b85587d20075a6ce1561f4ce45699b8584ac3e9b1a4d1970add4c7d693465c2ac3e8e5a66e161ab0fa67699c6dc2ac3e875a4d1970ab11e7d699b85587d36075a4d1975ab0fa77699c95c2ac3e875a66e1561f4781d6
  | 5, 1, 3 => 0x99bedc2ac3e915a66e1561f43a02699c99c2ac449f5a4d1970ab0fa54699b85a4ac36115a66e156250fa6c695c65c2ac3e875a4d1970ab0fa2b699b85587d36915a66f570ab0fa6069346604e156075a66f470ab0fa6c69346600e156075a6b3370ab0fa1d699bfdc2ac4b9f5a511970ab0fa186
  | 5, 1, 4 => 0x99b85587c36115a6703561f4d845693c65c2ac3e875a66e1561f4ce40693465c2c9561f5a66f570ab0fa6c699b85587d0e85da66ff70b0d587d699c65c2ac449f5a66e163ab0fa45693465c2ac3e925a66e1561f43a14699b85587d10875a66fa70ab0fa45693465c2bb561f5a4d1970ab0fa616
  | 5, 1, 5 => 0x93465c2ac3e825a4d1970adcfa51693465d6e1561f5a4d1970abd587d693465c2ac44851a4d1975ab0fa16693465c2ac44885a66f570ab14a7d698465c2a83e875a66e1561f48a29699b857eac3e9b1a4d1970adcfa76693465c2ac4d9f5a4d1986ab0fa1d699c15587d36115a66fd70ab0fa456
  | 5, 1, 6 => 0x99b85587d22865a66eb70ab0fa1d6004cdc2ac3e941666e167ab0fa45699ca1c2ac3e875a66e1561f4b41d699bfd587d2d115a672670ab0fa29693465c2ac3e895a4d1970ab0fa1d693491c2ac3e875a4d238cb856e7d6004cdc2ac3e84d666e15625cfa50693465c2ac3e971a66e1561f4661d6
  | 5, 1, 7 => 0x9346624a63e875a66e1561f4d245699b85b4ac3e9b1a66e1689f4d845699b85587d37115a4d1970ab1047d693485c2ac3c075a4d197bb85587d699bfdc2ac3e901a670c709f4d845693465c2ac3e989a66e1561f4b045693465cce1561f5a4d1e70ab0fa1d699c65c2ac3e8a5a66e1561f43a106
  | 5, 1, 8 => 0x99b85b8ac3e875a66e160ab0fa6c693465ceac3e875a671970ab0fa58699b85587d3a875a671970ab0fa19699b85588e3e9b1a66e156254fa6c693465c8e1561f5a672670ab0fa58693465c2ac3e889a672670ab0fa196004cdc27d0e83164d1970ab0fa34699bfdc2ac3e8e5a66e15625cd8216
  | 5, 1, 9 => 0x9346602ac3e875a66e1561f4d85069cccdc2ac3e875a631970ab0fa1d6
  | 6, 0, 0 => 0x93465c2ac3e87428f268cb85587d10875e4d197d385587d22bc9a32fb70ab0fa45793465c2ac3e87404f268cb85a4ac36115e6f3370ab0fa6c22bce266e1561f4d845793465eae1561f4c0f3383385587d36115e551970ab0fa6c1f3cb632e1561f4d845793465fee15625cfaf268cb8558a53e875e66e1561f4f06c22bc9a32e156224fa457
  | 6, 0, 1 => 0x49a32e1561f426d268cb8558973e941e4d1970ab0fa330eb80266e1561f4d845699c65c2ac3e9143af268cbd5c2ac529f5e4d1970ab0fa4514bc9a32e15fab0fa6c799c99c2ac3e9143af268cc0d587d36115e66e15625cfa6c22bccdc2ac3e9b08a12793465eae1561f4d8f268cb85587d0e85de4d197fb8586ac3ebc9a32e163ab0fa457
  | 6, 0, 2 => 0x9346618e13e9b08af2690385587d36115e4d1970ab0fa5822bc9a32e1561f43a10793465d6e1561f43ae0093465c2ac3e941a4d1970b3d587d22bca24d1970ab0fa1d7004cdc2ac529f48ad3393465c2ac3e875e671970ab12e7d363c9a32e1561f4b41d793465feac3e9688af3370b0d587d36115e66e1561f4f26c22bcce4ce15625cfa6c7
  | 6, 0, 3 => 0x93465c2ac471f4d8f3392b85587d36115e66e1561f4d8451e3cce32e161ab0fa6c70049a32e13e87418d268cbfdc2ac3e8e5e4d1970ab12e6c10bcce4ce161ab0fa6c793465c2da561f4d8f338cb85587d33915e4d256e2b0fa6c22bc9a32e1689f4d845793465c2ac3e9b88af2c8cb85587d32915e672670ab0fa6722bccdc2de561f4d8457
  | 6, 0, 4 => 0x93465c2ac491f4d8f268cb85587d36029e4d1970ab0fa1d0abcce32ff70ab0fa4579346604e1561b08af268cbc5c2ac3e9b1e4d1970ab1407d22bc9a330070ab0d84579accdc2ac3e9b08af33933fdc2ac3e915e4d1f8cb85587d0ebc9a32e1561f4d850799b8558a53e9b08af268cb85b8ac3e875e66e1561f4d845203c9a32e1561f4ea1d7
  | 6, 0, 5 => 0x93465c2ac4e9f48af268cc2dc2ac3e915e55268cb85587d0ebcce32e1561f4d840793465c2ac3e9b08ef3370ab0fa6c22885e4d1970ab0fa6c1fbccdc2ac3e9b08a02799c99c2ac3e9b080f268cb8574ac3e9b1c011970ab0fa1d0130024d1970ab1127d693465c2ac3e87422f2b8cb85587d36115e4d1970add587d22bc9a32f570ab0fa1d7
  | 6, 0, 6 => 0x93465c2ac449f4d8e0093465c2ac3e8a5a4d1970ab14a4822bc9a32e1561f4d845793491c2ac3e9b08ae0099c99c2ac3e8758013370ab12e7d3634cdc2ac3e9b08a337004cdc2ac3e9b024d268cb85baac3e875e4d197fb85587d0ebc9a32e1561f4c045798465c2a83e9b08af268cc35587d36115c013370ab0fa450eb4c24d1970ab0fa1d7
  | 6, 0, 7 => 0x4cdc2ac3e91422d2690c65c2ac3e875c013370b0d587d3634cdc2ac3e9b08a1d793465c2ac3e91416f2690b85587836115e4d1970ab0fa6c1ebc9a32e156294fa45793465c2ac3e91462f268cb859eac4b9f5c013370ab0fa6722b49a3ce1561f4d845799b85587d3611420f3370ab0fa6c2d115c01338cb85587d0eb49a32e156228fa6c7
  | 6, 0, 8 => 0x93465c2cb561f48af268cb85587d24075e4d1970b3d86ac3ebc9a32e1561f4c61d793465c2ac3e87408e0093465c2ac3e961a4d197fbd5c2ac3ebc9a32e1679f4a2457934662ce1561f4d8e0099b84fa6c22831a4d1970ab0fa1d043c9a32e1561f48a39793465c2ac3e9bcd8f268cb85587d0e84de4d197aab0fa6c19bc9a3312531f4d8457
  | 6, 0, 9 => 0x99b85587d3619c8af268cb8558a73e875e671f70ab0fa6c22bc9a3301561f4d84579cccdc2ac3e9b08ae0099bfdc2ac3e915a631970ab0fa6c22bccdc2dc561f4d845799c65c2ac3e9b03af268cb85587d360a5e4d1970b0d587d2c3cce4ce1561f4d81d799b85587d3a9b08af268fb85587d31915e4d1970ab0fa6c073c9a32e1561f4e66c7
  | 6, 0, 10 => 0x93465c2d6561f43af268cb85587d36161e672a70ab0fa6c22bcbe32e1561f4d84579749a32e1561f43af268cb85587d0e861e4d2370a9cfa6c22b8024d1970ab03a10699b85587d3611422e0099b85587d36101a4d19832b0ee6c22bcca4d1970ab0fa1d799bd5c2ac3e9b08af268cb8558a53e8a5e4d1970ab0fa4507bc9a32e156284fa457
  | 6, 0, 11 => 0x99b85baac3e9b08af268cb8558893e875e66ff70ab0fa6c22bc9a32e1561f48a1d793465c2d0561b08af268cc61c2ac3e875e67197ab85587d363c9a32e1561f4541d799c99eae1561f4d8e0093465c2b7561f5a4d1970b3d587d18bc9a32eb70ab0fa45799cc1c2ac3e9b08af268cb85587d1f075e4d1970ab14c7d0eb8024d19561f43a086
  | 6, 0, 12 => 0x93465c2ac52a5cfaf338cb859eac3e915e59268cb85587d0ebc9a32e1561f4ec1d793465c2b7561f4d8f268cb85587d36019e672670b3d587d22bc9a331270ab0fa1d793471c2ac3e9b08af2691385587d36115e4d1978385587d363c9a32e15625cfa6c793465c2ac3e9c08ae0093465c2ac3e981a4d1970ab0fa770eb800013370ab0fa1d5
  | 6, 0, 13 => 0x93465c2d63b1b08af3370ab0fa6c31915e4d238cb85587d0ebc9a32e15f2b0fa6c799b85587d3611408e0093465c2ac3e8c5a4d1970b0d587d363c9a32e1561f4cc45793465c2ac3e9443af3370ab0fa6c22821e5d1970ab0f26c22bc9a32e1562a0fa1d700499c2ac3e87408d268cc3d587d36115e4d1970ab0fa6722bcce42e1561f4d8457
  | 6, 0, 14 => 0x93465fee1561f48af268cb85587d0e859e66e15629cfa6c22bc9a32e167ab0fa1d793465c2ac3e9943af268cb85587d36181e4d1d8cb85587d0ebc9a32e161ab14a7d70049a32e1561f472d268cb85587d0e831e4d1970b4cfa6c22bcda66e1561f4d845793465c2ac3e9140ef3370ab0fa6c24115c013370ab0fa6c0eb001c2ac3e9b08a006
  | 6, 0, 15 => 0x99b85587d3611454f268cc29c2ac3e9b1c01337ab85587d3634cdc2ac3e9b08a3e799b8558a63e9b08ae0099ab0fa6c22821a66e16b2b0fa6c22bc9a32e1561f4d831793465c2ac3e9908af268cb85587d36101e4d1983385587d0ebcce5ce1561f4d8457004cdc2ac3611420d3399385587d36115e4d1970b29587d22bc9a32e1561f4f01d7
  | 6, 1, 0 => 0x93465c2b7561f43ae0093465c2ac3e875a4d1970ab0fa5022bcca32dd561f4d845793465c2c33e9b054f3370ab0fa7736115c01268cbadc2ac3eb49a32e15625cfa1d793465eae167ab0faf268cc39c27d36115e4d1d70ab0fa6c1e3c9a32e1561f43a1278cb85587d3611406f338c385587d36115e4d1970ab0fa6c1cbc9a32e1561f4e26c7
  | 6, 1, 1 => 0x93465c2ac4c9f48af338cb8558a53e915e4d1970ab1267d363ccdc2ac541f4d845793465c2ac3e9c88af3370ab1527d36115e672670ab14a7d22bcce58e1561f4d845799b85587d3b1b08af268cb8586ac3e875e4d1970ab0fa790ebcce32e1561f4d845799c49c2ac3e9b08ae0099b859eac3e915a672670ab0fa6c22bca632e1561f4d8457
  | 6, 1, 2 => 0x99b85587d3611400f268dc65c2ac3e875e4d1970ab0fa6c0ebccdc2ac3e9b0ca45799b85587d3d1b08af338eb85587d36115e4d258cb85587d0ebc9a32e1561f4781d799b85587d3611418f268cc5dc2ac3e915e4ce1561f4d84500bc9a32eb70ab0fa6c793465c2ac3e9d08af3391b85587d36115e4d1970b6d587d22bccdc2ac3e9b0a2457
  | 6, 1, 3 => 0x4cdc2cf561f4d8457
  | 7, 0, 0 => 0x93465c2ac3e9d8d84589346624e1561f4d84580049a32e167ab0fa45793465c2ac3e9dcd84580000266e1561f4d84569346630e1561f4d845893465c2ac3e9b08a2a80049a32f570ab0fa6c793465c2ac3e9b08a3e893465c2ac531f4d84580049a32ac3e9b08a08793465c2d6561f4d84589749a32e1561f4d84580049a32e1561b08a1079949a32e1561f4d845893465c2ac539f4d8458
  | 7, 0, 1 => 0x93465c2c3561f4d845893465c2ac3e9e4d84580049a32e1561f4d845793465c2ac4b9f4d845893465c2ac3e9b08a128934660ce1561f4d845893465c2ac3e9e0d845893465c2cf561f4d845893465c2ac3e9b0ca4589347632e1561f4d845893465c2ac3e9b08a0c89348e32e1561f4d845893465c2ac3e9b0a245893465c2ac541f4d845800499c2ac3e9b08a0479649a32e1561f4d8458
  | 7, 0, 2 => 0x49a32e1561f48a1170049a32e161ab0fa6c793465c2ac3e9b08a1d893465c2ac3e9b08a10899c9a32e1561f4d845893465c2ac3e9b0b44580049a32e15625cfa6c793465c2ac3e9b08a3380049a32e1561f4d81270049a32e1561f48a1d793465c2ac3e9b08a21893465c2ac3e9b08a02893465c2ac529f4d84589349632e1561f4d845893465c2ac3e9b08a3c80049a32e156294fa457
  | 7, 0, 3 => 0x9348632e1561f4d8458004ce32e1561f4d8457004ce4ce1561f4d8457000024d1970ab0fa1d693465c2dd561f4d845893465fee1561f4d84589849a32e1561f4d84589549a32e1561f4d845800465c2ac3e9b08a02793465c2ac3e9b08a11893465eae1561f4d84589347e32e1561f4d84580049a32ff70ab0fa45793465c2dc561f4d845893465c2ac3e9d4d84580049a32e13e9b08a0c7
  | 7, 0, 4 => 0x93465c2ac3e9b0904580049a32e1561f4d81d793465c2ac3e9b0c645893465c2ac3e9b08a04893465c2ac3e9b08a088
  | 8, 0, 0 => 0x49a32e1561f4d8457
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf01e03c0000000007e0787861e03c07800000000e38ccccc0000000000000001c018181800ffe003fffffffffffffff001ffc000000000000000000000007fffffffffffffffffc00000ffe000000000000000000000003fffffffffffffff
  | 0, 1 => 0xf01e03c07e000078000780061e03c078e38000cc000cc00c00000001c00001800018001ffffffffc003ffffc00003fff01e03c00007e078000007861e03c078000e38cc00000ccc00000000001c01800000181ffffffffc00000003fffffff
  | 0, 2 => 0xe00e00c00000000000000001c0000001c018000000000000003800038000300ffffffff8ff8ff9f8ff9f9f9e1fc3f871c71c7331c7333303f87f0fe07e07e1e07e1e1e7ffffffffffc003fc003fc03
  | 0, 3 => 0x7e07e0787e07878600000000e38e38cce38ccccc00000001c01c0181c01818180000000380380300000000000000000700000007006000000000000000e0000e0000c0000000000000000000000000000000000000000000000000
  | 0, 4 => 0x700700607006060600000000000000000000000000000001c01c0181c0181818000000038038030380303030000000070071c607006060600000000e00e00c0e38c0c0c00000000001c7001c700198000000003fffffffffffffff
  | 0, 5 => 0x700700607006060600000000000000000000000000000001c01c0181c0181818000000038038030380303030000000071c700607006060600000000e3800000e38cc00000000001c01c7181c7181998000000000038e0038e00330
  | 0, 6 => 0x700700607006060600000000000000000000000000000001c01c0181c0181818000000038038030380303030000000071c71c660000000000000000e38e38c0e38ccccc00000001c71c0181c7199818000000038e0000038e33000
  | 0, 7 => 0xf01e00070070060700606061e03c00000000000000000003c0000f1c01c0181c0181818780001e00000000000000000000000071c71c6671c6660600000000e38e38cce38c0ccc00000001c71c7199c0181818000000038e38e3300000000
  | 0, 8 => 0xfe1fc3ff1ff1fe7f1fe7e7e1e03c078fffffffffffffffc3c0780f1c71c7199c7199998780f01e38e38e33000000000f01e03c71c0000071c660001e03c078000e3800e3800cc03c0780f1c01c0181c0181818780f01e0000000000000000
  | 0, 9 => 0x7e0007e00078000000000e00e00c0e00c0c0c0000000000000000000000000000000380380303803030300000000700700607006060600000000e00fc0c0e00c0c0c00000001c01c0181f818181800000000003f0003f0003c0
  | 0, 10 => 0x7e0000007e07800000000000e00e00c0e00c0c0c0000000000000000000000000000000380380303803030300000000700700607006060600000000fc0e00c0e00c0c0c00000001f8000001f81e000000000003803f0303f0303c3
  | 0, 11 => 0x7e07e0780000000000000000e00e00c0e00c0c0c0000000000000000000000000000000380380303803030300000000700700607006060600000000fc0fc0f00000000000000001f81f8181f81e1e1800000003f0380303f03c303
  | 0, 12 => 0xf01e03c00000000000000001e03c0000e00e00c0e00c0c0fc0780000000000000000000780001e03803803038030303f00003c0000000000000000000000000fc0fc0f0fc0f0c0c00000001f81f81e1f8181e1800000003f03f03c38030303
  | 0, 13 => 0xf01e03c71c7fc667fc667e7e1fc3f87fc7fc7f3fc7f3f3fc0780f01ffffffffffffffff80f01e03f03f03c3f03c3c3f01e03c07e07e07800000001e03c0780fc000000fc0f0003c0780f00001f8001f8001e0780f01e03803803038030303
  | 0, 14 => 0x7ff80000000000000000000000000fff00003fc7f8ff1ff1ff1f9ff1f9f9f80f01e03fe3fe3f3f03c3c30f01e03c7fc7fc7e71c66667e03c0780ff8fc0f0ff8fcf0c3c0780f1ff1c7199ff1f999f80f01e03f03fe3c3fe3c3f3
  | 0, 15 => 0x7ffe07ff807fe00000000000fff00fffc0ffc00000000001ffe01ffe01fe000000000003ffc00000000000000000000000007ff8000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 0 => 0x700700607006060600000000000000000000000000000000001ffe01ffe01fe000000003803803038030303000000000007ff807ff807f800000000e00e00c0e00c0c0c00000001c01fff81c01818180000000380380303fff0303
  | 1, 1 => 0x71c7ffe67e0607861e03c078e38fffcce38ccccc00000001c71fff81fff99ff800000000003ffc03ffc03fc0000000071c7e0607ffe67861e03c078e38e38ccfffccccc00000001c01fff81fff81ff800000000003ffc03ffc03fc
  | 1, 2 => 0xf01e03c71c7ffe67ffe67fe1e03c078000fff00fff00ff03c0780f1c71c7199c7199998780f01e00000000000000000f01e03c71c71c6671c666661e03c078e38e38cce38ccccc00000001c71fff99fff81ff800000000003ffc03ffc03fc
  | 1, 3 => 0x7e07fff87ffe07fe00000000000fff00fff00ff3c0780f01f81fffe1f81e1e1800000003f03fffc38e30333000000007e07ffe07fff87fe00000000000fff00fff00ff3c0780f01f81f81e1fffe1e1800000003f038e303fffc333
  | 1, 4 => 0xfff0000000000003c0780f01f81fffe1fffe1fff80f01e00003ffc03ffc03fcf01e03c07e07e0787e078787e03c07800000000000000003c0780f01f81f81e1f81e1e1f80f01e03f03f03c3f03c3c3
  | 1, 5 => 0x7fff00607006060600000000fff000c0fffff00c00000001ffe00001fffff81800000003ffc00003ffffc00000000007ff80000000000000000000000000000fff0000000000000000000000000000000000000000000000000000
  | 1, 6 => 0x7fff00607ffffe0600000000fff00000fffff00000000001c01c0181c018181800000000000000000000000000000007ff800007ffff80000000000e00e00c0e00c0c0c00000001ffe00001ffffe00000000003803803038030303
  | 1, 7 => 0xf01e03c71c71c6671c666661e03c078e38e38cce38ccccc00000001fffc7199fffff81800000003ffc00003ffffc00000000007fff1c667e0786061e03c078fffe38cce38ccccc00000001fffc7181fffff99800000003ffc00003ffffc00
  | 1, 8 => 0xf01e03c07fffe0787e07878600000000ffffc0f0e38ccc0c00000001ffff8181fffffe1800000003ffc00003ffffc000f01e03c7fff1c667ffffe661e03c078fff00000fffff0003c0780f1c71c7199c7199998780f01e0000000000000000
  | 1, 9 => 0xf01e03c07fffe0787fffff87e03c0780fff00000fffff003c0780f01f81f81e1f81e1e1f80f01e00000000000000000f01e03c07e07e0787e078787e03c0780fc0fc0f0fc0f0f0c00000001ffff81e1fffff81800000003ffc00003ffffc00
  | 1, 10 => 0x7ff807ff807f800000000ffffff00fffffff000000001ffe00001ffffe00000000000003ffc03ffc03fc000000007ff800007ffff80000000000000fff00fff00ff000000001ffe00001ffffe00000000000003ffc03ffc03fc
  | 1, 11 => 0x7ff800000000000000000000000000000000000000000000000000000000000000000000000000000000f01e03c07ffffff87ffffffe1e03c078ffffffccfffffffc00000001ffffff81fffffff800000003ffc00003ffffc00
  | 1, 12 => 0x7fffffff8000000000000000e00e00c0e00c0c0c00000001fffffffe0000000000000003803803038030303000000007fffffff8006000600000000ffffffff00000c0c00000001fffffffe0000000000000003ffc000000000000
  | 1, 13 => 0x7ffffffff1c6660600000000ffffffff0000000000000001ffffffffc718199800000003fffffffc0000000000000007ffffffff006060600000000ffffffff0000000000000001c01c0181c018181800000000000000000000000
  | 1, 14 => 0x7ffffffffe06078600000000ffffffff000000003c0780f1ffffffffc7199998780f01e3fffffffc00000000f01e03c71c71c6671c666661e03c07800000000000000003c0780f1c71c7199c7199998780f01e38e38e3338e33333
  | 1, 15 => 0xf01e03c07ffffffffe078787e03c0780ffffffff00000003c0780f01f81f81e1f81e1e1f80f01e00000000000000000f01e03c07e07e0787e078787e03c0780fc0fc0f0fc0f0f0c00000001fffffffff81e181800000003fffffffc0000000
  | 2, 0 => 0x7ff807ff807f800000000fffffffffff00ff000000001fffffffe0000000000000000003ffc03ffc03fc000000007fffffff8000000000000000000fff00fff00ff000000001fffffffe0000000000000000003ffc03ffc03fc
  | 2, 1 => 0x7fffffff8000000000000000fff00000fffff00000000001fffffffe0000000000000003ffc00003ffffc00f01e03c07fffffffffff87fe1e03c078fffffffffffccffc00000001fffffffffff81ff800000003fffffffc0000000
  | 2, 2 => 0xf01e03c07fffffffffffff861e03c078fffffffffffffccc00000001fffffffffffff81800000003fffffffc0000000000000007ff800007ffff80000000000fffffffffffff00000000001fffffffe0000000000000003ffc00003ffffc00
  | 2, 3 => 0xfffe03fffe07e0787e078787fffc07ff0000000000000003ff878fffc71c7199c719999fff0f1ffc000000000000000ffe003fff007006070060607ffc007ff0000000000000003ff800ffe0000000000000007ff000000000000000000000
  | 2, 4 => 0xfffffc000000000000000001fffff8000000000000000003ff800ffffffffffe00000007ff001ffc000000000000000ffe003fffff800007ffff801ffc007ff0000000000000003ff800ffe001ffe01ffe01fe7ff001ffc000000000000000
  | 2, 5 => 0xfffffc000000000000000001fffff800000fff00fff00ff3fffff0000000000000000007fffffe03f03f03c3f03c3c3ffffffc00000000000000001fffff878e38e38cce38ccccffffff0f00000000000000007ffffe003803803038030303
  | 2, 6 => 0xffffffff8007ff807ff807f9fffffffffc0fc0f0fc0f0f0fffffffffc71c7199c719999fffffffff803803038030303ffffffff8000000000000001fffff800ffffffff00000003fffff0000000000000000007ffffe003ffc00003ffffc00
  | 2, 7 => 0x3fffffffffffffffe00000007ffffffffffc00003ffffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x710e21c4000000006c0787862e05c0b800000000c30ccccc44088110000000018018181800ffe002db6db6aadb6aaaa001ffc004924925549255554000007ff6db6db556db5555400000ffe924924aa924aaaa800000000924924009240000
  | 0, 1 => 0xd11a23446c000078000780063a0740e8c30000cc000cc00c44088111800001800018001dddbbb7740036dbfc00003ffb11622c40006c078000007863606c0d8000c30cc00000ccc44088110001801800000181bbb776eec000000036dbffff
  | 0, 2 => 0x11000044200200202002020200000000e00e00c02000000000000001c0040001c018000000000000803800038000300eefddfbb8ff8ff9f8ff9f9f9c1f83f071c71c7331c7333303b8770ee07e07e1e07e1e1e6eedddbbb6d8003fc003fc03
  | 0, 3 => 0x11022044720720607206060622044088e08e08c0e08c0c0c44088111c01c0181c01818188811022380380303803030311022044700700607006060622044088e00e00c0e00c0c0c44088111801801818018181888110002002002020020202
  | 0, 4 => 0x1302604c70071860718606662604c098c00c30c0c30c0ccc4c098111c01c4181c4181918981102638038430384303131102204470471c607046060622044088e08e08c0e38c0c0c08010020411c7001c700198088110223927927039270303
  | 0, 5 => 0x1502a05471870060718666062a0540a8c30c00c0c30ccc0c540a8111c41c0181c4191818a81102a38438030384313031102204471c704607046060608010020e3820800e38cc0004c098131c11c7181c7181998981302638238e3038e30333
  | 0, 6 => 0x190320647187186670060606320640c8c30c30ccc00c0c0c640c8111c41c4191c0181818c81103238438431380303030801002071c71c66104000002e05c0b8e38e38c0e38ccccc540a8151c71c1181c7199818a81502a38e3823038e33303
  | 0, 7 => 0x1f03e04471071064710646463e07c00082082088820888887c0881f1c21c2189c2189898f80003e10410411104111111d03a07471c71c6671c666063606c0d8e38e38cce38c0ccc640c8191c71c7199c1181818c81903238e38e3338230303
  | 0, 8 => 0x1fe3fc7ff1ff1fe7f1fe7e7e3e07c0f8e79e79cce79ccccc7c0f81f1c71c7199c7199998f81f03e38e38e3338e333331f03e07c71c71c6671c666663e07c0f8e38e38cce38ccccc7c0f81f1c61c6199c6199998f81f03e30c30c3330c33333
  | 0, 9 => 0x310620c47207e0607e060786620c4188e00f80c0f80c0f0cc4188311801b0181b0181e1988310223803c0303c030383310220c4700740607406068622044088e40fc0c0e40c0c0c44088111c81c8181f818181900200400903f0003f0003c0
  | 0, 10 => 0x510a21447e0720607e078606a2144288f80e00c0f80f0c0d44288511b0180181b01e181a88510223c0380303c03830351022144740700607406860622044088fc0e40c0e40c0c0d00200401f8048001f81e000188310623903f0303f0303c3
  | 0, 11 => 0x911222447e07e0787206060722244488f80f80f0e00c0c0e44488911b01b01e18018181c88910223c03c0383803030391022244740740687006060700200400fc0fc0f024000001c4388711f81f8181f81e1e1a88510a23f0390303f03c303
  | 0, 12 => 0xf11e23c46c06c0786c078787e23c4088f00f00e0f00e0e0fc4788001201201412014141788111e23a03a0343a034343f10003c42402402824028283a2344688fc0fc0f0fc0f0c0ec4588b11f81f81e1f8181e1c88911223f03f03c39030303
  | 0, 13 => 0x3f07e0fc73c7fc667fc667e7e3fc7f8ffc7fc7f3fc7f3f3fc4788f11f93f93e1f93e1e1f88f11e23f03f03c3f03c3c3f11e23c47e07e0787e078787e23c4788fc0fc0f0fc0f0f0fc4788f11f81f81e1f81e1e1f88f11e23e03e03c3e03c3c3
  | 0, 14 => 0x124fff80124800000000000024924900fff00003fc7f8ff1ff1ff1f9ff1f9f9fc8f91f23fe3fe3f3f23c3c39f13e27c7fc7fc7e73c66667ea3d47a8ff8fc8f0ff8fcf0d7c2f85f1ff1cf199ff1f999f98f31e63f23fe3c3fe3c3f3
  | 0, 15 => 0x332664cc924fffe07ff807fe664cc999249fff00fffc0ffc88911222493ffe01ffe01fe111222444927ffc03ffc03fc22244488924fff807ff807f844488911000db600db600ff088911000001248012480154111000444001248012480154
  | 1, 0 => 0x332664ccf007db607db607fe664cc999c00db6c0db6c0ffccc999223493fff01fff01ff199332223803c9303c9303ab332444ccb24fffa07ffa07fa66444199e00e92c0e92c0d5c44088111c93fff81c93818188811022392792703fff0303
  | 1, 1 => 0x390720e473cfffe67e4e07863e07c0f8e79fffcce79cccccdc9b9373cf3fff81fff99ff9b93726e79e7fff03fff33ff3506a0d473cfe4e07ffe67863e07c0f8e79e79ccfffccccccc999333c93fff81fff81ff999332667927fff03fff03ff
  | 1, 2 => 0x3f27e4fcf3cfffe67ffe67fe7e4fc9f9e79fffccfffccffcfc9f93f3c71f7d99f7d99ff9f93f27e70c36db336db33ff3f27e47c71c79e6679e667767e47c1f9e38ebaccebaccddcec9d93b3cf3fff99fff81ff9d93b27679e7fff33fff03ff
  | 1, 3 => 0xb33666ccfe4ffff87ffe07ff666ccd99fc9ffff0fffc0fffc4788f11f93fffe1f93e1e1c98931263f27fffc39e70333732e65ccfe4fffe07fff87fee65ccb99fc9fffc0ffff0fffc4788f11f93f93e1fffe1e1a98530a63f279e703fffc333
  | 1, 4 => 0x44400111249000002492a80000000000fff2490024900003ccf99f33f93fffe1fffe1fff99f33e67f27fffc3fffc3fff33e67ccfe07fb787fb787ffe67ccf99d80db6f0db6f0fffccf99f11f81fc9e1fc9e1f5f99f11e67f03f4bc3f4bc3d7
  | 1, 5 => 0x110220447fff24e0724e0606aa9552aafff249c0fffff00d552aa555ffe49201fffff81a2244488bffc92403ffffc00444889117ff924807ffff80088911222fff24900fffff00111222445b6c00001b6dfe0022244400249000002492a800
  | 1, 6 => 0x554aa9557fff24e07ffffe06aa9552aafffe49c0fffffc0d552aa555f6dc0181f6dff81aaa554aab6db003036dbff03554aa9117ffd24c07ffffc04aa955088f24e00c0f24eac0d55222555ffec9281ffffe80aaa110aaba4b80303a4b5703
  | 1, 7 => 0x5f4be87c79e71c6679e77666be87c2faebae38ccebaddccd752ea5d5fffcf399fffff81aea5d4babfff9e733fffff03590b21647fff3ce67e4f86063e07c0f8fffe79cce79ccccd5d2ba575fffcf381fffff99aba574aebfff9e703fffff33
  | 1, 8 => 0xf11e23c47fffe4f87e4f87872a2544a8ffffc9f0e79ccc0dd53aa755ffff9381fffffe1baa754eabffff2703fffffc35f4be97d7fff3ce67ffffe66be97d2fafffe79ccfffffccd7d2fa5f5f7dc7199f7dff99afa5f4beb6db0c3336dbff33
  | 1, 9 => 0xf55eabd57fffe4f87fffff87eabd57aaffffc9f0ffffff0fd57aaf55fedf81e1fedffe1faaf55eab6db603c36dbffc3f55eabc47f27e0787f27d787eabc47aafd2fc0f0fd2f5f0f556aad55ffff93e1fffff81eaad55aabffff27c3fffff03
  | 1, 10 => 0x776eedddffffffe07ffffffeccd99b33ffffff00fffffff199b33667fffffe01ffffffe333666ccffffffc03ffffffc666ccd117ffdb6807ffffd50ccd99911b6dfff00fffaaff199a22667ffedb601ffffeaa333222ccdb6fffc03ffd57fc
  | 1, 11 => 0x889112227fffffff9248000111222444db6db6ff0000000222444001249249540000000444001111249249540000000f77eefddfffffff87ffffffefedfdbfbffffffccfffffffdddbbb777ffffff81fffffffbbb776eefffffff03fffffff
  | 1, 12 => 0x999332227fffffffd24c040533266088f24f24eae00c0c0e66444999fffffffec928080ccc111333a4ba4b578030303999332667fffffff924e0007332664ccffffffff24900c0e22444889fffffffe4920000444889113fffffffc9240000
  | 1, 13 => 0x9d93b2767ffffffff3ce66073b2764ecffffffffe79ccc0e6e4dc9b9ffffffffcf38199cdc9b9373ffffffff9e70333999332667ffffffff24e0607332664ccffffffffe49c0c0e664cc999f6df6dffc018181ccc9993336db6dbff0030303
  | 1, 14 => 0xb99732e67ffffffffe4e0787732e65ccfffffffffc9c0f0e7e4fc9f9ffffffffcf39999cfc9f93f3ffffffff9e733339f93f27e7df7df7ff1c666673f27e4fcdb6db6ffc30cccce7e4fc1f1e79e79ddc719999cfc1f13f3aebaeb778e33333
  | 1, 15 => 0xf99f33e67ffffffffe4f8787f33e67ccfffffffffc9f0f0fe67ccf99fedfedfff81e1e1fccf99f336db6dbff603c3c3f99f33c47f27f27d7e078787f33c47ccfd2fd2f5fc0f0f0f666ccd99fffffffff93e181eccd99b33fffffffff27c303
  | 2, 0 => 0xbbb776eefffffffffffe07ff556aad55fffffffffff00ff2aad55aabffffffffffe01fe555aab557ffffffffffc03fcaab556227fffffffdb680551556aa911b6dfffaafff00ff2aac44aabfffffffedb600aa555223555b6fffd57ffc03fc
  | 2, 1 => 0xccd99a227fffffffdb6d500199b33222fffb6daafffff00333444ccdfffffffedb6aa0066644599bffdb6d57ffffc00fbbf77eeffffffffffff87ff7f6fedfdfffffffffffccffeeedddbbbfffffffffff81ffdddbbb777fffffffffff03ff
  | 2, 2 => 0xfddfbbf77fffffffffffff87bfb7f6fefffffffffffffccf776eedddfffffffffffff81eeedddbbbfffffffffffff03dddbbb777ffffffffffffe0799b33666fffffffffffff00333666ccdffffffffffffe00666ccd99bffffffffffffc00
  | 2, 3 => 0xfffe23fffe97e97afe97afaffffc47ffd92d92f5d92f5f5fff8f8fffd75d75bbd75bbbbfff1f1fff2cb2cb772cb7777ffe223fff497496af496aeafffc447ffc92c92d5c92d5d5fff800ffe924924aa924aaaafff000000000000000000000
  | 2, 4 => 0xfffffc446926927569275757fffff800924924aa924aaaabffc44ffffffffffedb6aaaafff889fff6db6dbfd2495555ffe88bfffffb6daafffffaabffd117ffdb649255db6ff557ff911ffedb7ffeabffeabfefff223ffd24b6d9576d957fd
  | 2, 5 => 0xfffffd116db492556db7fd55fffff911b6dfffaafffaaffbfffff223249b6d55b6d55ff7fffffe23f93f93ebf93ebebffffffc46d26d27d6d27d7d7fffff8f8f3cf3ceef3ceeeeffffff1f1a69a69dda69ddddfffffe223c93c93abc93abab
  | 2, 6 => 0xffffffffffffffffffffffffffffffffff6ff6ffff6ffffffffffffff7df7dfff7dfffffffffffffedbedbffedbffffffffffffedb6db7fedb7fffffffffc44ffffffffb6daaaabfffff889b6db6dff24955557ffffe88bffedb6abffffeaa
  | 2, 7 => 0x3fffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 314 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 314 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 314 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 314 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_1 : ∀ i, 32 ≤ i → i < 42 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 42 → Z 3 i = true := range_split (z3_0) z3_1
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
private theorem z4_6 : ∀ i, 192 ≤ i → i < 207 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 192 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 207 → Z 4 i = true := range_split (range_split (range_split (range_split (range_split (range_split (z4_0) z4_1) z4_2) z4_3) z4_4) z4_5) z4_6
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
private theorem z5_12 : ∀ i, 384 ≤ i → i < 404 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 404 → Z 5 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z5_0) z5_1) z5_2) z5_3) z5_4) z5_5) z5_6) z5_7) z5_8) z5_9) z5_10) z5_11) z5_12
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
private theorem z6_9 : ∀ i, 288 ≤ i → i < 305 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 305 → Z 6 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z6_0) z6_1) z6_2) z6_3) z6_4) z6_5) z6_6) z6_7) z6_8) z6_9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2 : ∀ i, 64 ≤ i → i < 69 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 69 → Z 7 i = true := range_split (range_split (z7_0) z7_1) z7_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_0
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
def RootG (s : Nat) : Bool :=
  scr dom_F goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 6 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_F goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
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
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_F

theorem low_F : Lower dom_F roots_F goal_F 9 := S_F.noCircuit

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_F_bits : ∀ r : Fin 128, roots_F.map (·.testBit r.val) = List.ofFn (ptN r.val) := by decide +kernel
theorem dom_F_lt : ∀ r : Fin 128, dom_F.testBit r.val = true := by decide +kernel
theorem lower_to_circuitN (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (ptN r.val))
    (hncT : ¬ IsConst dom_F T)
    (hlow : Lower dom_F roots_F T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_F, Avail mask256 roots_F v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_F hfan 0 roots_F roots_F rfl hsup0
  set out := (execN C.gates roots_F).getD C.output 0
  have hout : out &&& dom_F = T &&& dom_F := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_F_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_F r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_F_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_F).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_F)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_F.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_F < 2 ^ 128 := by decide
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
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩], 15⟩

def fT : (Fin 7 → Bool) → Bool := (fun x : Fin 7 → Bool => (340282366366341325734397035730660491264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fT 9 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem hTN : ∀ r : Fin 128, goal_F.testBit r.val = fT (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fT t → 9 ≤ t :=
  lower_to_circuitN fT goal_F 9 hTN (by unfold IsConst; decide) low_F

end PEqualNP.Outside.V_meta_106886__k9

theorem PEqualNP.Outside.V_meta_106886__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325734397035730660491264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325734397035730660491264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_106886__k9.upper, PEqualNP.Outside.V_meta_106886__k9.lower⟩
