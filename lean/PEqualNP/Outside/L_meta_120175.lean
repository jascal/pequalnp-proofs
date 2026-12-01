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

namespace PEqualNP.Outside.L_meta_120175_aux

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
def goal_F : Nat := 0x1368c61
def roots_F : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]

namespace S_F
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (1, 6), (1, 10), (1, 11), (1, 15), (1, 17), (1, 18), (1, 20), (1, 21), (1, 24), (2, 0), (2, 5), (2, 6), (2, 10), (2, 11), (2, 15), (2, 17), (2, 18), (2, 20), (2, 21), (2, 24), (3, 0), (3, 5), (3, 6), (3, 10), (3, 11), (3, 15), (3, 17), (3, 18), (3, 20), (3, 21), (3, 24), (4, 0), (4, 5), (4, 6), (4, 10), (4, 11), (4, 15), (4, 17), (4, 18), (4, 20), (4, 21), (4, 24), (7, 0), (7, 5), (7, 6), (7, 10), (7, 11), (7, 15), (7, 17), (7, 18), (7, 20), (7, 21), (7, 24), (8, 0), (8, 5), (8, 6), (8, 10), (8, 11), (8, 15), (8, 17), (8, 18), (8, 20), (8, 21), (8, 24), (9, 0), (9, 5), (9, 6), (9, 10), (9, 11), (9, 15), (9, 17), (9, 18), (9, 20), (9, 21), (9, 24), (12, 0), (12, 5), (12, 6), (12, 10), (12, 11), (12, 15), (12, 17), (12, 18), (12, 20), (12, 21), (12, 24), (13, 0), (13, 5), (13, 6), (13, 10), (13, 11), (13, 15), (13, 17), (13, 18), (13, 20), (13, 21), (13, 24), (14, 0), (14, 5), (14, 6), (14, 10), (14, 11), (14, 15), (14, 17), (14, 18), (14, 20), (14, 21), (14, 24), (16, 0), (16, 5), (16, 6), (16, 10), (16, 11), (16, 15), (16, 17), (16, 18), (16, 20), (16, 21), (16, 24), (19, 0), (19, 5), (19, 6), (19, 10), (19, 11), (19, 15), (19, 17), (19, 18), (19, 20), (19, 21), (19, 24), (22, 0), (22, 5), (22, 6), (22, 10), (22, 11), (22, 15), (22, 17), (22, 18), (22, 20), (22, 21), (22, 24), (23, 0), (23, 5), (23, 6), (23, 10), (23, 11), (23, 15), (23, 17), (23, 18), (23, 20), (23, 21), (23, 24)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23]
def r2sG : List Nat := [0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24, 0, 5, 6, 10, 11, 15, 17, 18, 20, 21, 24]
def mpG : Nat := 0x3ffffffffffffffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_F.map (· &&& dom_F)
def goalM : Nat := goal_F &&& dom_F
def NN : Nat → Nat
  | 2 => 3
  | 3 => 66
  | 4 => 691
  | 5 => 2521
  | 6 => 2539
  | 7 => 689
  | 8 => 39
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9146e5bd5faef6563a44d80d
  | 3, 0 => 0xec266d63eaefc45de7a28085e3f0a551e3450e53df235ef6de192877ddde2ea4da1d8531d521c6d5cdd28447cdd1d45cc40e8015c320d38bc1039ca3beb077dabc6abe31b7a96ba1b3f9dc3ab236cb13ad50441eac813910ac006048a29d09cfa1c69d2c932e4d0b903495c08f0551e38a875ad88a6f23ca87dcfbd6838e54c882a03d6f7f432f45724eef0b6fc70cb368ac73026363079b5f7a7cec5cf37c31599358b255cbda0c4a2a4c53403b836e3dd4eff73c29938d3b1320b1383613cd35da995b2ed00c142e70f22e292e9eea26a2ffca25d9655a2489927f2339ac361e2f4e351cabaeb71719f50014e3a3fe138cce4813503f5a115fa0b10cd5eb71
  | 3, 1 => 0xf86453afedfe20fc
  | 4, 0 => 0x12ec6e0412c2e215129b63711261380712279c2f12071ccc11ef1817112a480710e0c2cf1092ba4f1065411e0fd250000fa922590f7e9d580f23dbcb0ec0cbaa0e92d4800e62268d0e141ef50e1119a90dd5df5d0dc355050d1db0150ce2e04b0c632ab30b6617b70b040a6c0aaecd830a871de80a64347c09bd1dc0097969520909d67408fe327708f84ba708b8e70f08b077d607bad0830777aa6007641d4207147415066d7a6b0618829605c2e6d20563ad7f052a1935051a0969049ec37e047bae5b044d8346036d3b8c030dc5d502cc783e02c75a2a025218c9021322840208f70001fe217501ec19c7016150c900cc1ef40083e09e002339c2000868af
  | 4, 1 => 0x2df458d72d03cae92c8b0e122c868ef72c6f09582c5c9c0f2c4e80db2c246c162c1d9c482c14621c2c0c282e2bf5a1b02acfeb0f2ab0715e2aacd4ee2aac56502a9101982a29a4932a28ee002a054c5b297fb92f292e7bb2291dae5c28f25c9a28b0a8ec28126138280826092771486e272fefdb260762f22561126c24943b8a248a5f26246e3d7a2463c4812360e08121f4098f21a5cbe021907fb220e9f5e620c3970c20c224412014c4071fe7bc831fb067f21f6f4edf1f5179361f3398791d15dc171d11ade81d095e571c6c01b41b8a5ce31b3a9e391a9806e81961dfee194c9436178fd91315d4e2db156ae7da150923aa14c8190313ff4ca913542b3f
  | 4, 2 => 0x44e0026f44d5fd1d44bdf2a44468f9ba4422f21e4313136542fb83f442bedd51422a01c94138d6e9413823a9406170cc4054578d3f88d5343f5c8ef23ede5c283edb35f23eccf47e3e30d3413d4609ec3d2f61503cfeedfb3bfa2f5c3bc532753b6c53323ad063b63abb17fe3ab6f6573a83ee143a439b7239d7b65739c841383994533438a1ed09385a7b3538452f7d3819b1433805431d37e5fa7b36ed233e36bfc093369118dd363e618236310e4535e5433135bc104c35a3d99e354a3cb3354175e5352e38c93518d1c135009bc234c4d25c34a34336348282b93420c1ee33f106f832673165308666a83080edee302065152fedbe932ea6861c2e6b47e6
  | 4, 3 => 0x5fdea5785f9dac6d5f977aae5f00bff55efe55285e7ba4cf5e31e36b5e24fa055e05f8795d68069b5ca51ede5c9e68f35c7c2edd5c2534705c20d3f85b9b8a265a61a15659e2c34459dc33b159a82e2b59739b1f5899bb5c584f68795819fa6a57f891a157c2c5e2578494725757ba12572742f95644857b561468e15600c2b1558907675531d21f54eb82b354b5c5b553f89dd4520d549251a9e88b4fc12f584fc02bc34e4401dd4e3750f84e067dcc4dd104c44d6c41e04cd3d0764ca932494c88755a4c5d0bc94bd9b0014bbfcb5d4bb8ec334b5a57d14b08013e4a7286554914939848a7100246599a1446391ea94618013f4610b50045caea9945369669
  | 4, 4 => 0x7600e1a475fd36d675cc9c0a75bc9ebd757d5660751a5ab1747ee761743461c473c3e241739c8a7173679806731d37af73066aa872aba8147258c8e071d451e571c8b5ee715959a971506bde714c6b847148af8b70402acb6efb790d6dda1d7a6cff76ce6cd61af06cca60546bc8f4716b280fdc6b24e4bf6af785306aa1d5d76a7879f969d6326669927dc569743d41694ee5bd68a5673a688bcecd686f7ea267846694661cdedf65caf0e565502daa651e04d264f116e4640191f663ec37ba639396bf6385decc634df4aa62bd92c162a999ef625e49296251aebf61b0c5b8618f9754618c2b186186e9bb605374aa603dbf5e601e7f62601c7a545ff5ae71
  | 4, 5 => 0x8d9bb8268d9732408d0dc6288d09b51e8ca753558c91c99a8c408d908c1dc3038c0b9e928b3e5ed38acd46aa8ab2d3988aafa6c48a74942d8a3de65a8984b54e87f6844d87e5636b87a49cbc8732175c86ddc62786d6f09c86d32be9869b73e0867ea64f85a256d78576323b840d7b158300691482d1224482b188408287e03f825cec598241b2ea818291d3813c63628125fc8980c4bd4e803c78727fe411f37fe0496b7f3428987da0a8bf7ccd70997c3989007c0f54fd7bdf84f57b96a8987b28d2c179adeb7e79981b92796ee4ad796609fa790bc42d784eff4778293c707705e5e676e582957659535f7658d841764dcf0f7637bad7762397a0761a8ad1
  | 4, 6 => 0xa354574ea2b2efefa27bb2f3a23cfc40a1c15cd4a122ee0ea110445da08bac64a046581fa022bf609fc5c4489f7b57d39ecb38709e9aaf669e41f8579e3268309df5e0109de4eea09d080d0e9ce9893d9cb6cf839b6d1e999ac9a4029a616a389a0fe12f99dda08c99ca388d999cb497991291189904546f987a3b54973d6dca9734009596fc8f0d96ef42da96632b6f957ffe2e954fbc8094c6b28894b2500f94a8d888949c36cd93f018ee938cf53b93756a979363df1192e82c7192b798e9923582579198a31d9174c780916b870191212e2d911c683e909a9b46902c36248fdd5a898f158d588f078f718efb318c8e9306b78ded25368dd5f10a8db11a5e
  | 4, 7 => 0xbd2aa3abbce7d5e7bce270aabc994f6dbc2a1adcbb8adc9ebb535842bb3df14dbb3cd506bb2bf1c6b7d5da1eb7a6934eb79fb053b7283ef1b7176c6cb6e7bf01b6cfc907b698214bb67f5a4db586e53cb574709fb546b789b44c779eb445815bb33d4722b2c304d5b174cb49b16e005fb06ca7d2b0354a55af440acdaf3bd895af26d786aea721dfae96fd96ae4ae68eae23d123ae16a2d2ae073d43addce87aacc6b03bac9a0d1aac1b83ffabdc8bd5abc6302cab71054bab410f1aaad2a7e0aabd610eaab9a083a9d5db7da8c9febea83e16e8a7d123b1a72f9981a6e49312a6511284a6365effa5596cf4a4e5aeeea4e15ffaa407935ea3c8771da376c553
  | 4, 8 => 0xd395f69ed2ba5faad2881f07d27c3763d1e1166cd1bfbca3d02a7e10cf78123ccf728029cf0363e3cedf2da7ced8757ccea87a41ce33cf80cdcc0c0dcdba9f67cd4fac5ecd42da4dccef74c3cc1571ffcc12ded4cb8a9c57cb33b6eecaee42dfca91d3ccca1746d1c9b17555c88b695bc87f63d0c82743b0c7efe94bc7e66813c74c5203c59fb7c6c570e5adc527e241c4894714c410ae5cc40e8015c3d5545ec3b3360bc3814c6ac307eb1cc29171d6c25feb1bc21d49d0c1f94077c1eb8a74c1bf59c0c196d7fbc13e37bcc0aa4a25c03ff4d5c028a1ddc01b8955bfabaf4cbf8844a2bf7427a2bf5af9e9bec88607bea659c9be93de99be12e033bd9790ba
  | 4, 9 => 0xebbf5dfdeb759d2dea35e0a8ea17c0a6e9e41a4de99ff2f1e94e9d3fe7efeaeae6e4ef45e6d58bfbe6878a57e631a073e60e8d9de4562871e40ebd80e37d9d72e36f4edbe3607620e35d00bae33360cae3223efae2e0449ce216733de1f6d839e1ed886de18f443fe0eb6a4de05276b5e049a972dfc450b5dfb4bc7cdf8f118ddebae02ede339153de1d1f76dd39e490dd31abc2dd2da80edd169bb1dd06d87adc5503b1dbd7949ddb1bff7cdaa720cdda0461fdd9ae3a8bd988770dd9812a77d95c9e51d91b050bd816f40bd7f03ac1d7a6c106d75467aad6f7ec46d6862738d63c704bd62152acd51aa64fd518d68ad4af3e90d45553fad441c057d3960d46
  | 4, 10 => 0xffafb2e8ff565df8ff403791ff32d6a1ff29dd5ffdda58fffcb5060bfcb2a88afca2c9cefc189713fbf185f0fb92fa1bfaf36b5bfa9e25e9fa2286d8f9de2509f9af4e2ff99d57eaf934132ef8e00e7df8d6d2faf87efa0cf7c59de5f7b59d08f5da54a3f5cd2383f526fe1cf50c6279f4f716c1f48e86d5f44bea85f41905bbf4143de1f3af2ebbf3757c07f1fd0100f1d505b0f0c93d7ef014c8f7efe11a9defb3829fef6f4c89ef2c53b3eeb9febfee98dfe6ee60d9baedd54175ed3ceb64ecf7e17cec5c5dc8ebd35f69
  | 5, 0 => 0x5e0956805acb2b60589cbe7056a22b305325b350531b481052476180506b3750503a9e804db6b9304d8733004a81cd80491dab60478d608045fd5b4043b6c3d042812f40419995e03f5d25103eea62103e9af2603d8748803aa971f039babd9037bbf4f03505ce603415bd10326d890030352ed02feefd602fab44a02e3abce02d7c15e02d7b2ee02a627bd029f0f8e028821c80238e7bd0235d24e02330a98022f37ec021b351101f6b10e01d6274b019af3d4017dcb960171ebc6016efb9b0160c24b0159d25d011b72f801102b6b010c6dcf00c7d19b00b895ea00aaba1c00a5b1f6009d13530046648e004628c6004573c5002a80d1001777170001fdee
  | 5, 1 => 0xb3c53410b3648430b1d1d720b1bedd50af517060ae42f6c0acce9160ac5dfbe0ab412d20aafdab80aa3de290aa3458b0a9935480a8eeec90a6e48b20a5e6da80a4e4db609fce66509e364a409ba18a109a5fda80999f420097032260930a80c08fc5d9608ca297108b784c90888a3950844caa6084274aa08259afc080a53ad0802ac5f0801145507f3da8207d6d23d07c7e91607bc4c1507b38d9c078ffc2c078e3c93078b05900766c1f00751c0e1074a52d207439f1007338ecd072c37de0726e8a7070c69b2070c530a070715de070053d106f47f3506c5d4fa0687d68506747fe70648d4f906476ad00643d55c060adfbf0605296b0601b2d205e3bbee
  | 5, 2 => 0x12a5a26a128e49dc1271fa8012591d97124328671208472f11d95ac6117c9919116d84b2114db4fb10fcc4d710e0c2cf10d7189410a7068d109b1c8f1092d727107a76781079ddda10615deb10538f24104faabd102448540fd2db440fd250000fa922590f9eddb10f611d240f26eabe0f25353f0effec470eec4b7c0ec0cbaa0ebdcd2e0e9b5b580e75c8dc0e5b589f0e1345100e107a760e0676920dec5d550dd38d240dd2590b0dcb25f30db8be310d92f5b70d459ac10d45778b0c8c83f20c8410400c80bad90c632ab30c62b9b80c5a875c0c5784af0c466a5c0c3cb9450c039e9f0bee30650b885f860b8074180b7215470b6621530b5b1d3a0b41cf9f
  | 5, 3 => 0x1a269a3d1a21ef1819e002e919c29e2219a85f3d18e5218e18a13be7189029b9185cdf111853c07018204fb0181274c0180b52061805f9a817c125ca17af10eb17aed89e179f53bd175da3db174943e0174234201724b51f17241fba1722d1c2171a31ae16f4033d16d35d2616cb858316c7693e16b23edf16a7b873168daec016715f7b165f6a191608d91715dd59b015d5469a15cdba9615c3dbbb156ee3e61556bd641534736a151ba4281517268d1516a71014f9866a14f6cf3114bbe6f1149e3b271489a00614407c941426ebf11418703a140a5c911400234c13e0552013e03e7813b5c5f9137f19671367be61136458e91343c5711301504212f67812
  | 5, 4 => 0x214501a12139f5212125874321131a0f210ed2ac210cfe7b2109949b20ec9bdd20b9b71320a26572206d00db2027b209201467721fd2ba341f906aec1f8ca2641f7223a61f65555a1f4f2c221f43d1181f39a5941f35ba691f2ed0091f00c32d1ed275a11eb359261e91ff5d1e89249d1e4438f81dc6bedf1d8e1d121d7bb8701d6499ab1d4e61e61d2f016d1d2300d41d090da11cb329321cae4f2a1c88d72e1c8803bc1c7e8cd21c7067071c6159bc1c5e18e61c2a05bf1c0ba3921c0a4e131be968211bd3d7b51b9a740a1b8930eb1b7abcfb1b700d3b1b2beb751b1741911b06123a1b04add91aee02291ab895921aa8e2961a9e6b7f1a63cab71a59c99c
  | 5, 5 => 0x277c56052779638727772e05276238ab274cfabd274a55742706f5c926fb4c2026f66b5926e3f03c26e05f5c26aeff3626aae3f9267a15c32664ca0b263f4857262f5b10262ee10b25faf24c25e5455625d2fdf325bdfce425bbfb1025b99dcf25966f2b2587a9522567033b2564152725614a8d255c6e98251ce2052505b63225037b062493a0fd249093da2426aa64241e475623f07c1123dd6c2e23ca2f0023a748942396230f237d754123705766235ea04c23524e2c234f5f19233132782306743022fad1e422f3956622caa1d222c4f32f22bf49cb22bf42292295f5da228f75152286fdc3224af36821ee0be321ece90921a8647021827c41214b9de1
  | 5, 6 => 0x2e76141e2e6cff7c2e6b47e62e65af732e4694862e30d4572e107d182de5d08b2dd73a812da8bcfb2d9dfa392d95de2b2d8d67672d1bec2c2cf6128a2ceee58f2cc8e6612c8165ef2c68ce0f2c6154472c611ea52c4d2f662c3bc81c2c0f5e852c0b95fd2bf15a932bf086ea2b92d5212b44cd892aef62302aed09c12ad808b22a6c45fb2a6208802a357e5f2a19d67f2a0c274a2a03b35029ef09bd295cc29c2938d8b2291d86ed291c16bb2906a05428de398128cae7fe28bb0539289f415728825661287a67bb285a1d92284c89fe28313268280525bd2803c49c27f3296127ef22ef27e54a4927e342a227e0776527d2104d27c4a43227a6149927801690
  | 5, 7 => 0x33ca1c0a33bc858733afa0133390bc953380d5ce3376aa4a3370167e336bd4bf3359cd11333f4f85331ea96e3304d53c32ff55ee32f9095c32f05ddc32e3bda432e0d05732dce9da32cf0413329fa04e329b6607328b13e132548132323aeea9322201fc32096d0b31fbec3e31f193e831d7667431d3fa64319ce60e319c5c213191dfb03190ed0c31761bf9315e30493158836631557453314816c6309f27d33089b47c3076c22b30419195302f4374301ed7c43011f58f2ff481b42fcb23f22fa600f02fa483c52f9599ff2f93b2ff2f9294662f84aa122f79c57d2f6d77382f565b982f046bfd2f034af12ef40ad42edf06e62eaed87f2e996cad2e7be192
  | 5, 8 => 0x39f8ffc639d5984639ca243639b4d87e39a002cf3980a071394581c73935d08839211ad438fc3ffa38e55daa38d7b7c538a697c438a284e138a0034e389361de389065d53882afd23881516f386d67a638477490380733b637ec932c37eb266a37c6051d37b1040e37abd7e037946a7b377eaf5b376102eb3745ee60373c0dca37309a1c36ee063236ea036036da8cbc36b1e5a13697cc7f365feeda365fe98e3648f6cd3642d4aa3623eb913620dff9361b4cee35fad52b35e0893d35da8bc235cd157735c5caff35bb369035bb089c358ef23535663ebb3523638034de6cd334dc226334b9c68a34b377d434988fa034913f9734735e75341ec32d340bd19d
  | 5, 9 => 0x3fcaa09e3fac30953fa020553f81d23f3f6cf09b3f404bf63f31084f3f1fa5df3efe3e1f3efb6b8f3edd904b3ecf43ba3eb9f8023e820f423e7dc9ea3e7791693e70478f3e5f6c183e245f3f3e22c8443e21ce213e1890b03e0166873e00ed3e3dfcf92a3de645ca3dd348ec3da6c8203d8fdfd03d7313413d6cffa73d6aa4653d4609ec3d43a50a3d3ac1b83d1e1b6c3ce7baa93caf798f3c9a78803c85c5593c4446ad3c36dd243c144ba93c0295963c01a8e83bba82593ba8b34b3b91cedf3b79b3ba3b782e1b3b56941b3b3558bc3b206c723ae050c93ab388253aa7842f3aa59ed03a6be5c13a4a5b693a4200c83a2bff653a1e2b203a1871c83a0fdcd8
  | 5, 10 => 0x46367b53460655e84605174345b2513745a915b4456cfff3455eef39454ca7c945424092454219524507995544c10f6d44b0e597449863574497e09f4486274f446ea8d7446c482a4430955f44150926440916bb43db9d8a43d9c2ef43c7018e43b7fed24374d016435fbf1342cec09942ac975d429f663d4299b66d42980c384271ca0e423a34ba422cad9e421f310e4211df2d41d29a6841cf34c041c575dd4190f36e4180fab1416f57274167c5c74166977741620344412f72764104f78b40e8146b40c335aa40bd6cf440bc62694099f655407f6f18404401ec4030c532402e7ef4401b86563ff892573ff294dc3fe1f1653fd9871f3fcfd9d73fcbc55e
  | 5, 11 => 0x4d5dd94d4d1e6d274d13739c4cb8780a4c656adc4c3ac7be4c0cbe3f4c05ba324bf3914d4bee43ec4be6751d4bdd17bb4bb9bdd94baffbe84ba0f68d4b61e1ca4b6080034b5a9b834b3d979c4af685024aec79584aac9bb94aa43f064a9784494a8167634a7dddff4a2763354a2717944a1790784a0869dd49c8e5bf49c298a3498906f24975a696493f8d0e4922fd8e491647394912b4a84911bd0648fe7d9848ead9cd48dee27348d5945648ce444d48783bca48653cd54856e201481b717e480e541847c9769d47b3a8dd478f31cc4789b034477068a3473bd3af46f2dd0346e3c84646b067c3468bc3154674f14c466cd270465bd24c46508d87463a5605
  | 5, 12 => 0x52f1f8a952eac55052e7f4ad52e411be52c3e174528f5385527e1be8524efbf3523f1c2c523b52765235f03952314a5652081caf51fce80e51f580f051e10b3351df5ec751dd5bd151dc528151c63a205199c1d9511fc6005115fa0b50fee12750f7959f50f3a2eb50ed966a50eb3bc350dd022950cace2b50b8b11c50b772de5097a85e50924f7f5091614650880a545076bbbe5025ca0f5022d515501f9c6b50184fd54ff7870f4ff3c3af4fef553a4fecb29b4f6ee5ba4f694df34f245b834f0b87384ef63b804eeefa6d4ec225094e9443094e7f41fa4e6d2d344e26ef454e25416d4e191ac74df506c14de8187a4ddef9d94dbc32da4d975f224d8f11a4
  | 5, 13 => 0x59d9513359bd6c2759a7eb745973575f591b25f1590a729858e8d4af58e732ee58b4a5b9589098105884adcb58700dc9586e4a7e5853695d583ebb5a582e7c6657e4240f579ac36f5781103d5751c96d574d07a85746abd55718c22b570de8db56f65e4f56c5f04b56bd30a6568f607a56862c2556786b6155f860c555d289e055b5c65055af1acf558b29c95586831855811cd05575de11554892575541b2b5552f2df154e9f68a54e187be5498bd58548d133d5477c785547618b2546b18335465475e54365ffc54227a9653e0eed953af863553adf9ec53ac0400539473e15376442b535e18ef5348dcba533fd1e153144c4e53137f2a530c52dd52ffa982
  | 5, 14 => 0x6054184e6050a21a6045a0fe6032045d6029eb5460266df960123d076010af3c6005d3e15feb53895fc084625fbeb0be5fbb6e995fab766e5f9ac8825f4a98345f3e525f5f337ac15ee9a06f5ee560325edc92045ed95f865ed5574b5eb03def5e9f9df55e9cb1f65e717e335e68d23d5e298d795df8c15c5df615995df442415d9f4a6c5d9eb9995d93c3315d6818435ce685525c8cd51a5c7bbe8f5c51c70f5c50e0125c2876ce5be9dcd85ba0de4f5b9f89985b9d0a205b9824e75b9757dd5b7d95b05b46b7d75b4118a25aed6c795ae347125ae33b9c5ad608f05aaed9b15aa5e2de5a9c2efc5a953f7a5a5307395a24aabc5a17d50359f916e559f42618
  | 5, 15 => 0x682a7c1367fd395b67bab79167b469ef67ac14cc67abcc4b67792ead676f53306747b448674363ae66f8962a66b09d1a667fa8726677c0a6666e4f0c663285a6661426b365dd8dd1654cd7f7650b9c3c650204b464f7ff1864e6c70664c4f7a664ac1d6d643ab499640f3add640f35f56407cfcf6401bdfc63d39a4163cf59ab63cb58aa63cada9063becbbd63914611638000ee636df1ca6322451a62d1431f62a999ef62a7259562a6e73462a1d09b62983f67628b08e56250638b623d2a9462320b776228f4376213231261db7e1d6189f0fd618219416176fdb8616f851f616583b4615b71dd6118ddf3611050d360dbb40a60bb2df060b8271d60872e70
  | 5, 16 => 0x6dbc38a06da94b866d8c128b6d8a96d46d632a8f6d5b172d6d5453b16d4300226d1ab6a96d1987516d07a4af6cda067c6cd79d456cc2328b6cbefd9b6cb9ff3d6ca5ff076c6eb3f06c5ec9456c5661516c4453986c091df56be87c256bbe14f36bb14ebc6baddbc76b8a597f6b74b0716b6f72f86b6d48ab6b5c56e76b4569a16b372c606b3363056b1f9f606b1f043e6b0433566af559b56aefb0516a9b3c096a97f6f76a77b4f56a6e89856a120ae66a09d9646a01284e69e5e2aa69dba11169d0e19b69c82e7f69b2e2c7699e2b386987648d698466c469326cb8691f0216690fa7b468fb3ad068d5c20e689deeef689292e76882137f68766237686c09c0
  | 5, 17 => 0x758cb98b7532ae617509528374e4a3f274bb33467480c6af747fb5617478528a74717e5d74438b28743f0acf7402329573f748a573d9a72973d7cd3873cf332d73cb664173c0476f73acc8bc7375340f73719f2173585e2c7355d1b17350eeb9734517757331f67873271af5731b19397305db4b7305ae4672d9a5ac72b28a2472a68a3372a5d6f37269ce0a7251925e7216f82f71da094a716f86d271506bde713664a771255243710ea00770f6887e70dbbb3d70ca423c707ce7e970754a677072aab2704829847043c1616f708bc86f39eb4b6f34df416f1fb11b6f0a127d6f04ad5a6eb0ff106e72753c6e6f84856e6a01906e515ffc6e5107fc6dcc888e
  | 5, 18 => 0x7df106f47de8e2c17dd6dbc17dcf598d7d8302be7d4696207d3f240f7d38034b7cf2a7cf7cd450967cc0cbc17c87628f7c7261807c68d3107c4477367be435007bd47ab47bbb07597bb7fb377b5c75517b3d8aa07b36a70d7aff57f27ae8f5297ae4b3357ad2b0aa7abe3dae7a9d97977a3ef1907a2b792c7a0460ea79ed7add79e4a59279cc5d7379aeb85f798161d579755e0c796ae8427961c6fc795d50cc7903277078f6aed078d09341787ad65678750fb378372da478323fb37832365e7817f986776f2777776344527760db6b7734c2a9771c17b376ffafd576eb064276e0710d76b860ba763fd0277634e6b376114ce075eff11675e6df1b75a39537
  | 5, 19 => 0x84de77eb84d9080e84d785d7847b4e4d846e23c1844d10ea84483d19842a83948416fc07840c604583fadc1383ee16bd83bf65f883aa1a40839e77fd8381a8c78335737082fc1f0782e7b75c82c64f51828fd30c82676079825234ea82007b8381fd3d1581e56d9b81e3b5df81aebf4e818f1eb4818bd4c08145f2e18132408a812d8c0d811038c880ef53ef80ee82b180de093280b288c580abb8a6805b7bd98016653680108eb0800ca86e7ffed1c67fda48837fd07b577fb1b5277fa504427f8b6b397f7431167f7427917f57842c7f500c6d7f3eb80e7f3351297f317dbd7f1e6cb87ec379877ea316817e911a307e511f467e2e2efa7e2c5e007e1b35f2
  | 5, 20 => 0x8c1a99e38bf768148bb09ee28bacedd58b83812c8b7d7b468b78901c8b6587688b5f3e618b25d1298b068bcb8b0315fb8afaf0de8ad82b7f8abcce2f8aad9bba8aad46f28aa412f28a9fff6b8a42bc8a8a21e5c18a184ca68a0beeb98a0847cb8a0300ee89fcda5289d130b5898db157896644eb8937889c8925e0358902246088d7a5b688d6669888c56d5c8897752f88885f0088810ad8884bb53588425e748830c3958814770887f4fd8387da4f7287d3436087c6bfee87c16d6587b238c58789391187821c2b87718305875630ce86f98ee486c8c98586a47227869a83f2867f9d308669755e865935fd864cd8508631cd0d85bb01298539f7448521d796
  | 5, 21 => 0x932bdcce92e46e3792d37b7492a58c609243718c92300103920395da91ddb29591d4d10e91b2452991a83fd791a4066e9175dc5091750801916361bb9121b5ce90fde7d890fd46b290d6ddd490cb8f8f90c2022b906c0872904114e2903efe74900fe4c98fee8c378fe958198fd5302c8fd4ed108fc2e09f8f73abc38f3c5ca88f300b3a8ecc829f8eb1dde28eb1cd998e9c7e598e4de47c8dff42d48dfc0a468df8a3d98de688618dd7fdc28dcf04b18dbe668b8db9442e8d90c15f8d88cc088d8333908d7ca9f58d7a9b538d67a8e68d33b3868ce093dc8cd9e7368cd583a48cd501328cd2bd348ccfb18a8ca453c58c9532838c8fe4b28c4152da8c2ed1ac
  | 5, 22 => 0x99b4775799a0b3a99969eeba99129118990df3cc990bd3fa98d476a298c4ace598abf2bb9896a703988b2eed9866d4ff985c7c88982c9a8b981d476397da43f897cedc4c97c00d6997a6f5e7976f552f975abc6a9744c90f9738a42f96ed0a4c96bc77aa96633a35964b71b796213c989606d75b95f7821895e6d65295b5314095b08b5795a38b8b958e3fd39576700e956f454095541ac3954c0448953d4abf95311c6b94fd1b7394f3921694f220a694f120ac94cbd7059492085494683d5d94376bb0943281229427eb5f94174d3993f554e193f471c293f018ee93eed98893c50f2093c4a3d093c39ba193b80b5f9392d6c09370edd1935e8ac7932de7e0
  | 5, 23 => 0x9fd190da9fca3cfa9fa71c009fa6b6e29fa28c1e9f8981f89f6bfe9d9f66da7a9f401ab19f37f5949eeb22dc9eb926c59eb71bb39e80f6a19e7c2b459e6d2a189e48f36f9e43ce3a9e38139e9e28c74b9e1832439e11f6909df3fb9a9deed6659dc4f8f09da4c7f79d8225e89d45f0fa9d3e51e89d3372ea9d000af99cfe3f369ca1d52f9c9792829c9372129c7701db9c684bb29c2594cb9c1048169baceaa89b9335849b6a9aa29b43e5b09b38c2c89b0993b29afac3009af447fa9ae414ff9abc99079aabe9309aa8259d9a9b20649a7d2ce69a7be0289a66e2d69a66df199a4924a89a2bf34499fd06b799f5cbc299dd656799d17d0599ccf62699cbadfe
  | 5, 24 => 0xa64e4d36a61fa742a5f7e29da5e8a12da5d979eda5cb8a32a595842aa5932478a5920801a588ae19a54c54f3a54306fda52e4db1a519326ba5089445a4be3e7ea4b472e8a4b39c70a4ab3bb9a450adcba449fd06a443c267a41f2eeca41a6689a415a3aca3fdaea5a3dff80ba3cbfda4a3c67c2aa342052fa3416181a339668ca334e7f5a30f0f4ca3062eb6a2fb6b02a2f3c16da2e5a639a2d3056ba2ca1874a2c5a600a2bb9174a2ba1ecea2b4c1a6a2a59591a295803ca2906125a27b6016a26a79b6a23d4967a22afb55a1e25f0ca1c4c605a17285afa1518982a10cf607a10b48cea0ff1d39a0e077efa095e5cba0842607a066c22ea011b6dc9ffd74f6
  | 5, 25 => 0xaceebd0eac7c688fac6fef27ac699f41ac3de6fcac26c39eac060ab3abd9970fabd5ce87abd003b5ab81508baaf2195faad978a1aab9a083aa8fbfb6aa7858caaa2925ddaa2740b4a9dc5654a9d7a2fea9cf51b4a9b328ada9b1930aa995f790a9825beda96db329a957eeeca94e7197a94dc394a9494479a940ffbba9337b25a9165fafa90ae3cfa8f7772aa8eb9476a8b8afaca89f6cc5a893d9bea890b71da86dcce0a8404df7a83e8610a8203bf5a812291da7fdf53ea7ceae6ea7a6a953a792a091a7914aeaa76f0bd2a7659ae9a73a3eada73778c6a733e410a718134ca6f0229da6eba382a6e49312a6cae431a6c83b11a6b505fea69fba46a67cdc99
  | 5, 26 => 0xb35a6e5fb34d8369b3447d37b33d4722b31425b7b313ff48b2f0451db2bc8c9bb2aa8504b29154bab24f49a7b2108a7bb2042b67b1f27821b1c52628b1c3599eb18b613bb18787deb18609feb14dfcb5b136fa5db13091dfb1286a25b11b1372b0c4a4b7b0b547feb0b40691b0af93a8b0786e00b077f627b07337a7b06ca7d2b0629981b05eeba4b0582186b0203764afc94ea7afb84effafb05fc2af8c7acfaf793428af6f8f99af6c8fdfaf4a269faf391267af2aba74af29e6e7aedf652eae96fd96ae915d96ae79bcc5ae67f4dfae62e535ae3b23e3ae373806adcd0f2badb63a3aad876d5ead56e5f1ad25b764ad1a9cdead009b77acf960bfacf0c21c
  | 5, 27 => 0xb9fc1b12b9e2aa52b9913d42b985fe83b96a0463b9464e17b92f2d0db90e994cb8e892dab8e65d18b8a84e05b887e7f7b862cea6b84cd7abb7fa5296b7ec5999b7c9c7eab79761c4b7876283b77d6f52b76df802b74c4438b7100a21b6ea01acb6b2cc75b6a8a0f1b69dcb66b6857e78b65d8bd2b6488ac3b63ce5bbb627e4acb62566a6b6123accb600fabab5fcef14b5ee6c76b5da0f08b5bda730b5ad0011b564a28bb53ecf2fb529ce20b51fce5bb51a288bb514cb57b4f935e0b4eef5b1b4d8737bb4c7f89fb4a7c8d0b490672eb48bf4a3b480ea2db47d4e96b46ffcb5b44f9eb8b44cc671b4439ffeb438afe1b4267111b40e2a1bb3c98750b3af6634
  | 5, 28 => 0xc02e59cdc021d985c0172326c01715bec00911b1bfef7a69bfeddff5bfe09250bfa78ec0bf98ca2dbf8813bbbf7e7072bf623e15bef756cbbed1ad4bbec843d7beb02fb6beaec028be789133be32cbf1be2b9c63be22ae98be202ca2be1745a1be15069fbe0d302fbe075235bdfc5593bde79f20bdd200febdc2f1e8bd9ddc68bd8b764dbd7991e8bd77c77ebd7146ecbd551b36bd518b69bd50650dbd4d7274bd406fbabd3b2936bd09b7dfbd025c8ebcbd5a57bcaad196bc95ed4cbc837031bc743418bc65044cbc416f50bc3af9f4bc0c39f1bbcdbbc7bbbe3f9bbbac63b4bb96e52abb8faa00bb70e8c6bb6dee0ebafd34b6baba177cba888bd3ba6290c3
  | 5, 29 => 0xc6aab4e4c69051dac6412767c612b098c5de06e7c5b3bbebc5aebc5cc5a5f31fc59239b3c5871e2ac539aaf5c5089654c4974852c4940027c48f20e5c44a15a7c4254c33c4237367c3de1f22c3d0545ec3b51698c3858b2bc3670d93c352526cc33a7d76c338cb8dc32b1afbc310d129c309fd91c301d07ec2fbd01ac2ea01abc2e27acac2c545f8c2c490ddc2b3c8e6c2ac8fdbc28ee177c28be9c4c286378bc265209fc25e8843c24f991ac23de22cc232251ec212389dc200c443c1f17d2fc1e9c167c1c1b254c1b4e64ec196d7fbc18dd338c18b3256c17c47b6c141264bc13fcba0c117f8a4c0a8c541c09a67fdc09624fbc04adf29c048faedc02fa1f5
  | 5, 30 => 0xcd22fb97ccb654adcca7433fcca1ab1acc97e80fcc49f75ecc37574ccc348386cc2ff953cc2f8304cc1f0e12cbaafa51cb9f0b0acb8a543acb7c1419cb3b22afcb32dd13cb16cceecb06b75fcae58f75cad13486caaf0b6fca7c5a15ca784f7bca72eb79ca4d7d56ca2ef762ca2cc8a5ca0e28e3c9f8e0f7c9c1efcdc9aded7dc9a8cd9bc9a82701c991b23bc97cde3ec96ec9d4c95e45ffc94c3293c948b24bc93dd417c9345a62c8e8dc42c8e197b7c8b1c7afc8a1b3dfc89c480bc89380e0c88ee66bc86d5f1ac83d8e17c83d0ef4c81ff99dc81f5b4fc81a9aa7c8088291c7efdc5fc7cde1ddc7a811ddc748f4cfc70a1393c6eb1154c6d68953c6d0dd8b
  | 5, 31 => 0xd3ffcf71d3d71b94d3c7e0d2d3b84a5ad3b008e1d3aaaf8ad3a56ea3d36571e3d361bec7d3592024d35667abd349c5c1d334e2a3d3164389d313543bd2e8969ed2e74026d2bbf7cfd2a32700d268a119d24874f5d24297d0d232af84d1a90a60d19072aad159c45dd1013cbed0f8c6b4d0b8c586d0a3df9fd0795ac7d0746723d027044fcfbdfc39cfb72cadcf9cf309cf8c7681cf83cafacf63935acf5fd532cf5a22f9cf3fd832cf30e0bacf13f5a4cf11cd9acf0e88fcceffd0c3cef8ea5bcebb7eefceba93d4ce8a499dce6e9b51ce695928ce2482cdce1bb9d0cdf83f43cdf4aa42cde30957cdd9add2cd9cea7ccd8b5590cd523e1ccd362ea3cd2d9000
  | 5, 32 => 0xdb1ee8e9db0b512cdb033262dae88d21dae7af87dac8812cdabf67f0daa37666da966163da835d18da82f947da7fb3f2da6dfae0da65003ada2abc1dd9fa3448d9eab71bd9a46872d9a0e14dd97c35c4d976b286d938aa73d912d04ad91021efd910002ad9036e72d8f6b758d8d854fdd8bc3557d8a33680d85e3fa8d8518265d826bcb2d801d4b0d8008a72d7a41249d7855481d7681fb1d7470247d746d6e7d736cc38d72e2d95d71327dcd6ff2b26d6cc9558d6c4f34cd6862738d68397e1d66bf8cad6536294d62ea00cd5fa1b6fd5f20f5fd5aba851d585f6f2d575b908d54210fdd51cf120d510fa62d4c8c707d4b46df8d44aec88d4292696d41ce03d
  | 5, 33 => 0xdfa9b044dfa62fa0df91846ddf8f118ddf86bb03df7b9db4df5fe25ddf4d99b2df4c0041df3c8c98df07c511df06a400df01d9f7defd1c99defc2ca2dec604d3dea600d1de870414de657809de5199b2de5148d2de4ee09ade4ad2c2de4a5f0ade346385de1f6320de02d17eddbf144edda96713dd893749dd78f2d0dd68f223dd6250dedd4c37e9dd2da80edd25ca92dd1dd9fadceecc65dcdeb895dcd785bddcb7c676dc7e5af2dc7843f1dc6061efdc4e215ddc4a78cddc405b2adc3a89c7dc24cd13dbfdbd9ddbe871e5dbe7d012dbe2746adbcd7446dbc37577dbb52a30dbb24334dba8cda7db8668f5db80dc51db718b6edb6da121db654971db426b92
  | 5, 34 => 0xe5e5aa5be5e4d3d2e5de79e1e5dcfe83e5c978d2e56e9fd8e5599ec9e5462aace5263448e50626c7e5049c16e4fbea90e4d71599e4b380ace48d6884e47662e6e47121eae45e88d7e45c20dbe4442e42e430b81fe41f16fbe419e9c9e4001f40e3d3c00ce3c18594e3c0cfb0e3a482f4e35d00bae34b8db2e3356e29e2f534bce2d35402e2ce06dde2c5facde28da667e26ef302e22b4b40e228dc3ce1cb16eae1c358a4e1bf353ae1b5624ae18492c9e180fec9e168c9d4e14823bde123e7e4e0e381afe0aa2a4ae0a873b9e0a52252e09e3a65e07ae660e06e212be05abce0e055a104e04ccd8fe047ad51e029e465e029a323dfe5ab3edfe14dc5dfda1e31
  | 5, 35 => 0xeb8451fceb8201e1eb6c94aaeb5aef82eb160cbfeae46ba2ead8f3deead0b836eaceef68eaca0898eab50789eab3571eeaac8354ea7cba1fea619ffbea41ed7fea33afcfea202357e9febd64e9da4fc8e9c22c50e9ab17a0e9a57e60e9a045b3e998d072e98d15d6e96dbffee9647c4de9438d68e92792a9e9144698e90f3baae8ee9593e8bf4ec3e886e2d7e86bb4c3e85fdb4ce856f7cae8421d62e83f6153e805d495e7f2d457e7f07f07e7ed0d97e7ba3ab2e79815c2e78225fbe7648b59e73b2f7be737a7e1e733acf2e71df604e719136de706db56e6f1a356e6e223e9e6c7a65de6b3a38ee695972ce66ef751e660d327e6408167e60d5c56e5ece6e8
  | 5, 36 => 0xf0a7ab7af09ab9d7f07f82a0f0721e5bf06a8191f049080df03fc349f0269a08f024d4c8f01f7920f0171a03efca814befc9202aefaaa5d7efa6a7e4ef8532a9ef519108ef4df5adef4d4d4bef3a953eef116797ef0addd9ef054404eeb4e037eead431feea3df49ee5023f4ee4a0a83ee2910e8ee1c0f2bee132160ee0f2106ee04ee85edfb2c1fedecc79cede28717ede07a45edcd3b5fed9a696eed5def1eed4fd500ed43dd33ed420c99ed30e282ed2ea84eed189ad9ed05d999ecfa2526eceffd9fece4d96eece3910beccee035eccc5f12ec980702ec896004ec7a1b0eec6f9097ec62d6ffec19c22aebe53f2cebd4bc57ebcb6ff1ebb1800feb9d7b2a
  | 5, 37 => 0xf60dabfdf5d7cd9af5c28101f5828cf7f56bfbd0f561e6e0f5506c29f54749a3f53c7eacf51059a2f5011abdf4e57608f4b970e5f4a3666bf49d39e3f4907e33f4759e66f46b6512f463d054f443c4abf42d35cbf420a691f3c89b68f3b6d5ccf3b262a3f38cc7d0f38afd1af3878efcf3557b69f31159e0f30d4a9ff2fb6545f2ef3328f2dfc6c0f2cba228f2c8a2cef2b2654ff29d6440f27ce23bf276aa53f26865d8f25dbf34f23ee273f232144bf22d7deaf1f1370bf1df7652f1cf0b41f1bda3e1f1967ecbf1893c9ff18471f8f17f0437f17012b7f16f9c49f166b7c7f123374cf11e5fe4f1056a02f0f9ab2af0f5f7ecf0d9d618f0c025f3f0a994cc
  | 5, 38 => 0xfccea499fcce86a9fca6c775fca3c861fc99c21dfc90a8e7fc887754fc807f11fc800349fc5bf629fc26b6f9fc189713fbbb4fa4fba9d417fba64e95fb916c1cfb796499fb694050fb4438dafb2a71fbfb1f289ffb125793fb12070cfb049bbefabc10befabc0e57fa6a0219fa4c36b5f9fe9babf9f58c4ef9f349c8f9cec899f9c9f911f9c9e160f9ba9352f9a04a80f9978e72f9737f62f9692642f95d9c95f948ad9ef8d20a7ff8c0beb0f8b3902cf8b3679cf8aece8ff7f225d0f7eb8843f7e187aaf7cf4b56f7a4ea9af78fa3c8f757746df7431217f7190ca1f711e678f6dee91ff6cb0509f6c1c41cf6ba7131f6a63b0bf6808919f65ad114f60f0ca2
  | 5, 39 => 0xffc430e0ffc31e96ff4214b1ff12cde1ff04686cff016958feda4d6cfec122adfebe309efebd5fa8feb361c0fe5d280dfe470e03fe083038fde7d2cefdbb108dfdb5ff9afda5859efd80921efd74eb85fd6e15fafd3eea8cfd31f93ffd136e5ffcfe72c7
  | 6, 0 => 0x658413d061afabb05b89fd2058ae5b40563a7fd055a2ab105571ccf054ed2da0544cede0535941c0534dad0050513f604d72c8a04c41af504b7b30504973100048df885046e618804169a4703bc4466039babd9038b88ee037a9f7003491d51033b79230326d890030f8dd2030f2875030e5d1a02fa276602f4828f0284d056026ef008025a120e0249025e021111e901fcacc601fc10da01ec6b4501e70e1101e5a7bd01cb789a01b7b6db01a12d6d019a3b59017a0b8a0175d01b015cdf3701532ce70152dd95014f91500130d943011f092b010f7dea010af29b00f11d3a00e06cd500cf15c700445e490039d05f002cb119002932390020803300177717
  | 6, 1 => 0xd1f849c0d009c870cf41c3f0ce132790cdb546b0c865c960c7a88130c7898690c291b030bc999850bb86c1c0b88460a0b8102e20b78bf7a0b62fc630b4ad3ed0b0e40820ae465d00ac9a6800aae2def0aa2e64e0a4672280a4389a60a3d50d50a29e8a10a275df00a23ce230a07820d099839260997b6b409836c5b096bf88e0957d5fa09574efb0955b2eb094676d20930a80c0913b20a08e39c7b08de89ed08de7cab08908255088ed8b8087a63ef086fa67e086927e4085584f1084030c807f3da8207e886ab07ddf70107cf777007883c13076ffc740762b4ed075ace8d06e49b4306e3411b06ce5dcc06b4ed0c06afc4470663915e06637ffc065a05fd
  | 6, 2 => 0x130e273912bcba2912737905126f173812647c6d125960e4120bedaf11dcf46311dbd47511daf5eb11dad90e11d95ac611a8d766118ece49116d1cc111698b0c1128ad6810fcc4d710fa213210e950fe10a7cab5109b021a108759521087249e107ac0e1106871af1057cde5104250e9102cfb60100f93a51008ee750ff4b75e0ff09d620fe313e30fce12d40fbc44650f9a37e20f9788b20f8d166a0f68e5460f5e2c7e0f3763590f1024e60f02997c0ef6a6b40eede3a10ee47b570edc7d680ed6a56d0ec3bfe90ea4f6ce0ea240770e9b5b580e8729080e81ad980e6015f20e3891d20e120e5a0dc09d5a0da392080da34c6a0d7b07fb0d396bd70d31a819
  | 6, 3 => 0x196c0fa6196a2ac91964a197195a4804191aa2961906c64018f150cc18ef873a18da5e8a18a779c0189e15c6188b71cd187246fc18714dc4186fa02a185c96f4184e56d318301b39182a177417ecbf5217b7d22f17a37740179e549917957367178adc2f17814e29174c2d2b174a9235174943e017372c1c171a5d9616f4033d16eea8c616d35d2616d1b56816cb23b116b4268816a8dc3a16943287166f0139164f20f815fb1bce15d5469a15b94386159de85b159b037c15417356152e804d152c24ce1517268d14f23c5714f19e0914a02497147a5497140f191413fb59b113e3796013a8cc0d13894a601364e912133a19271335c95c132eb7e013231594
  | 6, 4 => 0x1efffee91ef935ba1eedb0d71ec5580c1eb409f01eafbfe31e951a9c1e67d8701e63b0cd1e61ace91e5ac80e1e528cb81e3a125c1e2c07171dd70b281dcb096e1d7bb8701d79f7141d7622591d756bff1d6617f31d5b100c1d5097081d3bfa111d332a531cef7c971cc8a2cc1c903ef31c88ac061c792c491c73aaf71c68a3a71c5eb93b1c3217ec1c0339151be410541bd7bce11bd2137d1bc752341b9e5fcf1b7bdc471b700d3b1b62f3b11b3c9f741b2fdf9a1b0df8fd1b0683bc1afac9201adae7c51ad22f971ac2a23e1ab18be71a9545f31a7d37c21a6f2d361a67ffc21a3eb68f1a08715d19ffd2ba19dae00b19c2c07b197985f91973edd419714498
  | 6, 5 => 0x2489ef84247afde9246fde9324695ed52457973b2436e37b242b603324201899240b178a23d6192223d48d6823d16de023cb20c423b61fb523b2225c23a7489423a2d135239b31342381214d2350a901234d299c2304015722d8f6af22c4521922c40d7022ba981f22a404f4226b5c07225839ac22155ec42205bc7f2200103c21ed671521e8cc2d21df036721c066ef213adfa62118592120e3048220e1e46e20bb6ee720a8c7e620a73eee2077212420737bb220667712205dbee420340181202b62de2028aa65201c087b1fe596f51fd30cf61fd1c4ce1fba8e271fa2092d1f96c4321f8e3a891f7cd4501f684b131f4e2d8f1f41cc5d1f1e54331f04f23e
  | 6, 6 => 0x2bfcbe392be72d012bd41cb12b99f8bb2b78438b2b5946ce2b1d8eaa2b0dfdca2b0bd0a12b086be92ae6c4162ac8c5412ab3f3e92a78efbc2a3493982a2143762a1bba7c2a03b35029f80d4c29ef09bd298a09302932a4a9291d8b9e290abb2228fba5d728e2583c28d7b00f28d6d0e028b0c5612889a87728777729286b103228531f0b282f7766279c2e23279ac3e6277c5605275fdf84274580e4273beb3026fb4c2026ebdb5f26cc770226c41aa326732407265b22412658ad12260aed2d2603b53d25f33ea725dd368a25c4fc3425ae49f8257b652e2575793a256d5c812546326a253b04c125308262251b9f0724d4176a24c0aac024ba939724a39825
  | 6, 7 => 0x33341c96332b7acc3312c42132e9980032df9f1032c72a1532bb5a1632b121f8329cc48a32805cb23222acaf32186d6631d61a8531c72ea831b3270f317a9acc315e2f3a31491ece314364a4312e6395311670fc30fff0b230a91df7307e3f4930721bb6306f1ca2305381013045d27c302f43743021150a301d23e1301a24cd3010bdad2fcc1d352f983d872f4135bc2efd8dfa2efb1ef62eb8f7f22e9177f42e804fa62e77059f2e3ba52c2e1a66772df9afdf2df62a9e2db5c4692d974cba2d72492a2d505db82d40557d2d2902ee2d27e3be2d1401df2cd0fb012cac60eb2c999baa2c97dba62c6154472c58fdbd2c3be9aa2c29c4082c2678252c0cdc21
  | 6, 8 => 0x39c2405939b5d3c539b27df039a122ef39800fd9397806f7396d8718395c6b56394a4802393afca73935d0883929ff5f39188f4338fdaf7638f3762238ecbadb38ec04e438b8061c38af330738a8b7a138a53a1738949bf1385694b6382d323c37d84ba937ab3698379c4b5237874a43374efcd9371430393704b91a36d3b3e336b34c0a36a0370f368e3f15362b7eb13609039935f1593335cf914535c0d84d35abdaa335a3973b3591917d355a4f47354b6297353df77d34e57bfe34c2c1c134af0f1b34ae6aff34948bda348c7d6c3482ca3b3471063734686794345a174634515f18341c0e623413db0734136fbf33f5d51233ab0eb333a0dd3d33808aac
  | 6, 9 => 0x4084a55d4059fec64058e4774032c3b1402e7ef4402d4562401fcabf4014cdbb3fe39c9a3fe357f13fd9871f3fb8debb3fa7b62c3f5768753f48ed0d3f400c553f38d93d3f34074d3f3001ee3f26717b3f0457053efb6b8f3ed179a63ece38293ec379c53d9268ad3d7bd7863d7151e93d4461153d1c5dd13cfc086f3cf257773cd9d8a83cd9cb403c78ea9e3c6a44423c51e2b63c513eb93c38e94f3c23d3c23c21c61c3bea8b883bdd20933bc911ad3bba0c4d3bb487093b9462cd3b896b2c3b8722f13b7f85d93b72e5383b71d7393b31517f3b0c393e3aef4b7a3aee51e53ae5641a3acf10fc3ac0af3e3aba98c53a94b6803a1440eb3a03253c39fe32f1
  | 6, 10 => 0x46d5c9fb46d0de65469c3bcb4674f14c4670a2ff465f74014620fb81461af0584614b1f2460ee815460eb6224605174345a44d394596c1aa458623844585d2e6458100024514477b4507995544ee924e44c4688a449cbe2b4490975f446c482a44698e50441355b443eb4f5b43dc069943d8a48843b6aae643ac2e7543a45dba439d47c34397fe3443873778436d6a664352cbd3432831ef43278a374312892842dfeeb742bb684542b4487b4294c3bb4276716d425e107c42576b2d4234299a4229fe03420ec16641fc607741d35d7741d29a6841c33fb241b8933141ae01c4418bb39f4156b5a94136130e413369d24116076541137f734105dfdf40d0d508
  | 6, 11 => 0x4d2eb0a94cf6e4354ce9b9d14caaaa4d4c9e25cc4c79e22f4c699f114c56a93e4c2648dc4c13a3ee4bd6ab264bac90264b69ca424b6080034b5368354b5222b44b3aaa8d4b3150d34b17f1e64b1612874ac0e6894a5f9ffe4a472e3f4a402e9e4a0eef314a0b50b349fddd0349f8e42549f0458249e5b11949cb52d349b394e749790a2f49790550492fbefa492ed91449240d7b48f8f9b348ead9cd48dffa0248cd19d048b6f72a48b2a6ab4894fed248920094488d925e487afd5d4878914f486345924856ded8481097c247fcb4b547e49a4d47df12c547d44efe47a2fc6a47949aac4793ea08478bb85b47657e99474e5dda473b04fd4714118946f2dd03
  | 6, 12 => 0x53150dfa5303885652f3537f52e89d6052de947552d76c2552c5888e52bc7f3c52b2b4eb5293a58b5289a14652835e77527ef5705271dfef526e2089525c0ea1525a4f275250fdb9523ac7d45204c67f51f6b8d251ddd9dd51adae4d5174272d51641d70513145325126f04d5119033c5115fa0b50ebdc1850eb3bc350dfd82250d5b0c550c0e8db50aff207508a9654504028eb503cdb6d5032df754fe9dec94fd8f90b4fd475524fc9e0af4fb1ec424fa9f5a84fa725884f8833e94f768e404f65dc824f3aca554f3a5bde4f36d84c4f2b569b4f2886a84f0b2a774f0815084f054d524ed65ec64eb4c7454e6bbfe24e1c79df4de8187a4de26e254d78015d
  | 6, 13 => 0x59ec2e7159cdf7a259a83e36595346615952fd93593af9735932577c5916fd9d590efbff58fe05be58d5e15958d2cb0458ce66fa58c0731f58b9ef8e58b808be58ab27675874f8b6583440f0580e95fb5805211457c759c057950620578621db57821d7257408b6c5730b0625700d03356dbed9856d55d5456d1c87156cd16a156c6ec8956b5c67c56895655567cd09c567840625673697c56712e505645f6aa564274e055a1053e556c84f05565ec0255620e9f555ae64f54ed3b5654dc966754b0518d54a00026548e8ecf5458736e5446fc635442360f543904aa5424039b53dfc4a253d79f8553d2968b53a8092c538acccd536fd9325348dcba53161816
  | 6, 14 => 0x605a385c604cba30603a011b60369ba35ff7c25b5fe994dc5fdab2c65fd392fc5fc8bacc5f9973fc5f5383d55f428dc15f31a8845f2c2bcf5ef04ac75ed942c05e48129b5e1ff7b55db038cb5d93c3315d7949475d74ea485d6b293b5d6519e15d60efe75d5ecbbb5d4cb9325d3d9be25d25fd4f5d174f025cec99e75ce0d4935cb1d30e5ca860c05ca403475c720f9a5c5abd0b5c51c70f5c4653445c45bbfc5c335fde5c30dfdb5c2297df5c0eb5c35c0b91b15c05c5365bf777f95bf0c4275bc256be5badad2b5ba37f235b9d81c75b332ecb5b0d88445ac357295aa5cfde5aa466b15a6538715a4beccb5a3ba8525a25066059f6f4f659f4261859efddbf
  | 6, 15 => 0x662731cf6612e926660642ea65d1f12c65d1ba9c65b14b1565aa5d9a659eea6f6553b082652a38d16526032a651f8a1e6502437264e4b77a64cedfd264990a2d648153a56472ed17642fe695641476da63f6627463f5147c63e0ab8663c990d863c2347c63a59fe063963978638138696379fb2d634519be6333fc736331acd3632af1a1631c5d5c630a9958630a0f6b6301fab562f021e962dcea0962d011d862af9c6a62a789546242d70161ede6e261e8e9ca61d60e5961c911eb61aee47761843cfb617fa8d9615be2c0615a4c06611cd450611456a56112bf4e61094932610047b060fb511a60e3230860dc9f4b60db2a8260c2d4c2609990bf608808b3
  | 6, 16 => 0x6d6f5c326ce6aa2c6ca30c066c9c7ff36c6888756c4e14316c4e04136c3798146c295c176bd305e76bd2776e6bcd935b6bb9a3646bafb4126ba13dd66b7d90226b79ddf46b6485766b4f9bc06af473f66aebc66a6aaf7d1e6a8e16676a605fcc6a4dfb2a6a38881e6a20a4a06a1562e96a144b0e69db505b69cb6a0169bf5339698091e4696b462c695fc82c695a46766950cf8c693abaca69169b87690fa6a668c5dd9168c52e7768b13c3468a9c114688e2573686c09c0685bb97c6854c93f68071a396806c1a767fd395b67abcc4b679ba96067974297677b25506770ae39676f38d66763fc47672e2f1267243c9366e26f5766df524066dd895366b245a3
  | 6, 17 => 0x72bfd69372a5d51e72962d1e7268b1e5724d967b723945f5722eb152722b203e722b178b721a70cb72193bd9721321ab71ed226271dad32771cb07ec71b6901c71a92c6a71a82b8a71982a8d7189bde8718939a07182f3877179359b715333b5714a7b87713853e8712e1a947120df8e710e35a170f6ea0670f0fe4e70e35c1370daa3e570ba0efd70798b4e706865c97030e306701bb031701092b76ff048ca6fe53d816fddfad96fcfad506fad90d96f9735e96f9184e36f38bd906f30dec56f1d36226e32c8396e210eac6e1de09b6e17445b6e0f00f36dfb8d2c6de842136de115666ddf41356dc81f846da5371d6d91f7df6d883ccb6d81fef36d760e7d
  | 6, 18 => 0x79aeb85f79915a1b7988e82a7971499779535e697942b8cb7933aa1879215c27791f7220790e0ad678e3a7f778e1a13f78c2c9a478b180717873d0557854219e78517b90783394ba7809da3a77fc83bb77e45b5877e2a49677c4c1c677c3bab177344b3a7727e04e76f2d3fe76c63cc376c14c77762aeb98761bf1a7760616a175efc9a775d93a0f759f0f9575718411757172ca75428d0c74c62ae874c56c1b7496e6ec7452594a744d24f8744970bf7438741e74347b657405bf8273de6ca873d3f6ea73bafcbf73b6b7b973acc8bc73a0803e73913dd67390309d737f9277737d26b3731e4d3e731b19397305db4b73019dca72d275e272cfb68e72cd3506
  | 6, 19 => 0x8190885f818f7733816b632d816ad25a815a65e581290b8d812602f880d7013d808aed16806d4ca1804259387ff8dc557ff0ec287fda48837fa6bbe87fa661507f4eaa277f2ac6117f0d31637eed27477ee48c677ecf1fb87ece2ef87eb966907e5da9567e34a1487e323a337e3073037e27b70d7e08b1817e082d397deb3fc67dc4e9bc7dc1231f7d9187cf7d5bf7367d1f23717d0ea9d77cc10be27cae36387c8f86507c86e6627c63e24c7c04ca337beb30607be89ec07bd6aeb77bca16167bb879fd7b9afca17b5a3d0a7b42957c7b3f42367b3d8aa07b2ea5427b0088867aebc09c7aad40587aa97d3b7a5faa217a4347a079ee4fcb79d22eb879c12849
  | 6, 20 => 0x87b293838783e2668781f23b876693ab8765fb0d875fe92d8745ced78734d6948711033887084b0a86fe421f86f53dfe86eab48286af65ff86a61a2686764aab867605ee8669755e865ca9a2865a6e2a85f35d8e85ce82b485c41655859d3da9857a96548574c79b857246088554f28c8519b74a8517aea08507802884b69004849847d7848346c8847e1a9a8461982f8450f21583ebdf5183dc9ce983b6c86683accf768398944c83763b4a836de37b8365f3e3835b28e0833e7fc8831d54508305e83d82e5422682da8f9082d49d7982a9df318294543382850a3a82767f51824c8b5c8238817581f5a63a81ee395981e72b9a81e46f08819b28b28195da9a
  | 6, 21 => 0x8e92ffb28e8cb0458e8327fd8e3f4e9b8e303a348e106a7d8e0f7bf88ddbb2d78dbf7a598d25be5a8d1644a68ccad5118cc4d7968cb4341f8c9e08188c85fe4e8c5f311b8c4f13f68c43bc3a8c07c9a28bf1e8998be6ac388bcdae498bb2d1cd8bb2c9868b8df48f8b83812c8b500ca48b2b1f718b25d1298b0625a18af50afe8ad32ff88ab12dcc8a950e8d8a790ada8a7825e28a184ca68a136bcc8a0300ee89e8f9b789daeacf89d32959898d9d708981bc49897f092b896cbb3a896500248933ef1a8925e03589256f3a89091fde88d3eba288bc8a2e8886757588641199884a70d588376d968828d6d58813be77880f19c48804852187f0043587e1749f
  | 6, 22 => 0x94b5600d94870fc49486ad3f9485552f947f5dee947d3e38942df0de9427eb5f941b47a594174d3993c6070293a560eb93979aa7938e3b059374f461935e05cf934a36199349f15c933f152a932de7e09318ef74930d3120930c98bf9309ef8392f53e4492f143a392f0b55292d336fe92a74a5f929070189286913d923199689228e13a9225da679210440091f728ec91d9dc0f918e765691852787917e6286915906d3912d6b66910d471890e74be090ae528e90ac05a9909944489046acc59041cee9903dc0e9900331868fb92d948f52669f8f4757508f440cc88f345fee8f3256418f0c6ce38f0b33518ef4c00d8ef173c88eb7750e8eb160628ea1777a
  | 6, 23 => 0x9a7e23d29a6922c39a61545e9a2aad2e99e5b65699c20daa99bbdcc9998abac49975deb4996a6fb9994ab93e994a675a99331c8999240f3e98ecbb4198c5d40798bec0ec98b8b7d79899ebf598733947986079a1985ec64b985c7c88984be66d983b54129832c2bd982279d9980fda5697eb37a397c8c7bc97ab48409794dead9758ed2e9753aa1d96f9b87296f9a5ef96cdfc1b965b49ac9647e950964740da9632aaf096314acc961598509600eebd95e889f395dc52f795daf67695d0caf295d0c05295cc159795c5f56795b1252d95a867e395a7d7109582b8ba9552df3b954a7e8495414d8b95371437952924bb94edb43894e3053294e096d294dba514
  | 6, 24 => 0xa0235109a012149b9ff47eb39fde95979f8fa64b9f81f7ab9f66da7a9f61963f9f58ab5c9f522a979f2175629f0d95309ef9c5d59ef058f99ecf2ac89eb0c1659eaf9e8b9e812ffe9e5f53269e0e53639e0d69ef9de83cc59dd5cf919dcc7c8f9dc73c9a9dc4149b9dc1bd849db1761d9d8af3d69d7784ba9d651af49d6492399d45f0fa9d1487a49cf80cc99cde56cf9cdafbf59cd71cf49cc606699cbef5559ca1164f9c8d52aa9c8cb7889c8604209c53206e9c4c1e7a9c4128749c38dee39c37bfb39c23ddd49c20989b9c08ef539bfdb5d49bf86feb9b965b599b7fbe309b6685c39b5184b49b4853c19b2ac65b9ae77d129ab3b1529ab13c939a959304
  | 6, 25 => 0xa73d0e31a7132710a6cd27dba6c668d2a67f2043a67c37b7a62be414a628e690a6234571a5ed68aba56b6c2aa547b588a5408d38a5403711a525ac17a50f3f80a500bf20a4f66547a4df6d3aa4ddb9e4a4d9bca7a4c47eb9a4bf2311a4a32ce7a49fa9c2a494c5cfa46d0629a46a2b3ca468ca1ba44a4fc8a424ee2da3fdaea5a3c9ab4ba3be01a2a38f7360a2dc5cd1a2bb3a9da2b19e89a2b19444a2815d89a27c5351a274404da250075ba240eb11a229fa7fa2275b7ca21cc874a1ef7ef1a1e05dfca1dbf2e7a1cd65dda1ca48c6a1855bd8a16e7153a153495ca11dabbfa101dc4ca0fe5187a0b33193a0ace477a0a021b0a0794c59a0305ba9a02eed4f
  | 6, 26 => 0xae6e728aae5f5195ae492166ae1829d5ae132953ade47f68adb82b8cada1130bad96b9e7ad53118dad265b08ad17e3b8ad044717ad02d8bdacfc2e0eacf73c77acd8b1bdacd8169bacb17eaaacade0e8ac81319bac812ddeac7db928ac6d0b3cac52667fac4063f4ac19111aabeb6c1fabba88deabaed4beaba25059ab992c76ab764f62ab6ef4b0ab6d5bcdab2864f5ab0d508faad09ec6aa760c41aa5c33b1aa5893adaa23b416aa21f9d4aa0ac6a1a9e87312a9e49f53a9e256f0a9b8c80ca96934aca95f17d4a92409c9a8f9f779a8dcdac1a8c0407ea8b41015a887e2eca86a67a1a84e2457a839db54a818fa91a7bb6880a7b589cca7678234a7520f40
  | 6, 27 => 0xb4af48aeb495aedbb48dbdd7b48cfa4bb47e0f05b419f702b3a11349b3530bb1b351eb2cb3502325b33802fbb32ef290b3229f10b304c203b2fcd1feb2a7da29b2a33ebfb2877cbfb286d64cb27dec12b271bbf9b262a7c8b251a7b7b228f43db2203c0fb216fc43b207769cb1d4476eb1c52628b198ebf1b1864d62b15fae55b1437252b12c55b1b11e9d5bb1197e55b0e178afb0d400b6b0a19c65b08c2002b07e2d2ab0441ca0b037282db02d8392aff487d4afbed290afb91871afa385d9af9f9f5caf9be244af8f498daf8c7acfaf5eba3eaf5bbaafaf5a25f7af4524e8af448f0baf2aba74af1f71ebaf05694eaef0b608aed6db48aeb4496aaeadc0d7
  | 6, 28 => 0xbabfaeacbaa8fb4cba9f7e57ba529552ba2d59e7ba1ace93b9f9fd7ab9ee6196b9d20526b9c39c21b9b9687fb9914055b9722f11b962b0cdb95d2e02b95572ecb940f6aab8d15a18b8c54b18b82818ccb818200fb7d67610b7c79c6fb7a2fcdeb7a272f1b79a5e3bb7763da7b7726503b76d7ec3b76a39b1b749f7afb736419fb7200896b6eeb4e7b6984dc8b68f8ae0b66c1ad5b656a97eb64355f3b63a9dc5b60bc312b5ff454cb5fcf187b5f8860ab5c4640fb5b4891db5ac17c0b599c9cfb59836deb57a138fb55bca07b5455be7b54406f1b5401d7db53cbd44b537c79eb50fddccb50a8224b5082168b4fcbecdb4e5d3ccb4e51db6b4d1094db4cf7c15
  | 6, 29 => 0xc1e938a5c1e44b04c1e3c93ac1d99d1ac1d05601c1ce28dbc1a0a202c183c4efc143c117c0d5ff0ec0b57901c0abe9e3c0aa0ff2c0928a29c07f0b76c05abafac00a31a3c0094deabfbb97c6bfad907bbfa274f2bf8813bbbf6f7b06bf5ac1babf34eba3bee93ae9bedb620abea1d32abe9a56e4be6cd131be41c98cbe29764ebe22ae98be0efc38be08a761bdf0dec3bdd3ca35bd478d21bd42249abd27df0bbd1aa11fbcfd20c3bcf13476bcd97b1bbc9c3ca1bc938473bc861f38bc5cb0fcbc366e27bc2fa61dbc1ad5ddbc140213bbd6f014bbcbe1cfbbc69298bbc1a45cbba92a00bb64a873bb5b2268bb50abdebae714c1bae57dc6bae483a3bac41c09
  | 6, 30 => 0xc7ec9545c7c742d4c78eefe2c76fda51c76d34f4c7441ce5c739f80dc722e48ac6eeba01c6e9cd16c6dfff6bc6d4e733c6b6e84cc6b38ed6c69ecfb5c695589ac685fcd8c659e894c649d7e0c6385c18c61be8ccc6060b18c5e68ecdc5d5f0a7c5d56a2ac5c1331ac5976ae1c576c285c5732b82c54d1910c504826dc4ec8b4ec4dea11bc4cc3e11c48c2c1fc4765e5fc4416a31c4331e25c430218dc42cb0e3c4241c2cc3ef1155c3ee5a6dc3e2bdd5c3bd48fcc3b59285c39db44dc37e82cbc3483111c346f511c318f10fc31212e1c2fe71b7c2ebf0b7c2e38f9ac2d71b08c2c783ffc26ce8c1c26b9b22c265209fc25efc45c247fc51c22fb575c1f90728
  | 6, 31 => 0xcec88070ceb83672ceaf1f34cea21449ce93e8face6c5875ce69af39ce4d1c74ce377f4fce18359bce150333cdffcec7cdf827a6cde7fdd0cde27b82cdc196a9cdba4b21cdb04beccd8d83adcd84cb7fcd7dfb60cd7b669ecd2fd3aacd29038bcce8a7f0ccdee386cccec997ccb20abccc224f27cc0d036fcc0a4a5bcba59c8bcb84da8bcb75593bcb637f0ccb3aa970cb2fe2b6caed78accae5b19bcabb257bca8605ccca7c5a15ca798744ca324dd6ca1d4cc7ca1b1ff6ca1166c9c9a69350c9a5a831c991b23bc8c86fb4c8a92a9fc8a6bd6ec8a41432c89fcd3dc88ca64ec87c735bc863ac0fc862d988c8423371c83283c8c82eb80bc824974cc81ec358
  | 6, 32 => 0xd5401550d5310000d51df7efd5161edfd4fff79bd4eccfa8d4e3d7f4d47deec0d4475aabd443c5bfd438823bd42a9debd40f1e5bd4096157d3fe146fd3e91360d3be907cd3bdb14bd3a8d2a1d3a3ae5dd35e2fcdd35b17bad31f1b0ad3081b16d2efd43ad2c056f8d2953f62d278fc18d243d252d2046837d1ab4ac8d181c3d9d15d94b4d132dfd6d1257de8d100aa72d0fdc2d7d0d8ede0d0b4ae54d0a9f804d070bab7d06daf40d027044fd0220abdd01ca7e6d01ae07fd0068311d0000b57cfecdc7dcfdb388bcfce61c1cfb9fa16cfb7efc8cfb72cadcfa6c740cf9e42efcf9b6f6dcf97e4a8cf53a3a2cf1ef6d6cf11b175cf049468ceea8ebbcec8c46d
  | 6, 33 => 0xdb5de008db4ea927db455648db23fb19db19f71ddb0e6974daec42fbdad1858edace4d00dabb76dedab8cb1bdab6f7c3daaa407cdaa1476bda8b86e8da7a9cd1da667f09da61ffeeda5947c0da4eecafda39eba0da03bf18d9ac29f0d9a324f7d98dedced93c80bed938f5f9d9303dcbd92625a2d923cad4d9139594d905c052d8eb2c50d8e788e9d8dca3bfd8c9aaced86a226bd84ad2d6d82d53b9d7d8ce85d7a61e21d79a7bd5d78f10e9d7865b01d77655acd7718f33d7565477d7472d37d6f87addd6f66163d6edc2c0d6da8a85d6d1a172d69c00fbd686e5b5d681dc7ad68151dfd6334a47d6222632d6214fbad5cd281ad5bc5213d5a9e870d5534d92
  | 6, 34 => 0xe303f117e2f53b28e2f4acd9e2a04353e28f1dcee279cdb9e24833cde21e4702e20f8d79e20bd5cfe1fa55e6e1f27430e1ce51bee19e19bfe14b1e3de0fa2e19e0e95de2e0e9526ce0c6b47ce08e0e2ce081813fe08076ede07d0808e0780e8de077fd2be06806f9e0676b06e065197ae053fb93e04d1878dfff10e0dfbeadbcdfb6b0f1dfa4eb50df7fbc55df2cfe39df17c04bdf15b446ded5d894deaff54fdeacf64ade44cec3de2cb4feddd02a92ddb31f40dda63123dd7de372dd7adb83dd62dabcdd49e3f2dd4381d1dd1dd9fadd16cdd0dd13579cdcec33efdce22783dcc92485dca72fcadbf2e244dbacdf07db9c6bdedb830aa2db72899bdb637a85
  | 6, 35 => 0xe869c5fbe83765f3e82ffe2de82bd2a0e8207fbfe816543be80b7eb0e806c39ae7e254e2e7c6e8d8e79007cde77e2beae77a6857e76eae04e75c1fc0e74f6fa0e74e22e2e73b0ff8e73921d3e72b5a7ae71b6762e71a4bd1e70e95b2e6f66b0ce6f1a356e6d662a5e6cf4971e6b3a38ee69df0b8e6771065e65ca8fbe64fe920e63c3174e5f11ec5e5efb814e5e4d3d2e5de16b4e5d25d36e5c09d5fe5b4d6d7e584b3ebe53d7d2fe53917b9e52ebf42e4e8855ae4e22899e4dcc659e4d64694e4cf3d20e4cd20c4e47938a1e468cf01e42a3fe5e4196f6ee40d2129e3f30698e3e1b91ae3d54810e3c620d0e3bf4d06e383c996e378ba47e36c5329e31b8b83
  | 6, 36 => 0xefa07f3bef9c5b2eef97e8baef8dd42eef67c2f6ef2c838cef0f8c21ef0b8fb2eee74532eeb4a1c6eeaf86c9eeab7760ee98a9b7ee7f271cee5d43f9ee44c869ee23cc3cee132160ee10167eee03a096edf91a29edb2baa9ed71ccd2ed4b8749ed3b5674ed3904e8ed01f2c9ece17f7aece060cfeccc0c11eca6dda7ec856cfeec7e0479ec78f99cec498ba2ec3e4157ec23dee9ebec2d83ebe36ac4ebd0440debce69b5eb702bbbeb00a06ceaca0898eab50789eaa4a6d3ea973baaea86fad0ea1833b4ea0c596dea05b5a4e9dc3cd3e9d081f0e9cb180de99a52c7e984e80de97417e9e94b82eee8eb229ce8dbab4ce898ed4ae8962ac7e881b06de880ca75
  | 6, 37 => 0xf55a9ee5f53d8bd8f537c535f51290b1f4e4f400f4daaf08f4c61f0bf4a1d7dff47f6bcbf46f83c8f436d528f42c71eef426c88af423c40df4217c30f40c8167f3c26557f3c1af94f3b6d5ccf39d26ebf3878efcf378343cf34f1f53f34170b3f339ec7ef3138e8ff2e9fb00f2d40262f27b5a5ef271135af1eb7525f1e34efbf1d1dd3bf1cdcc6bf1b0b1c7f19d553ff1908138f189b4caf188e399f157ccbcf1485d6af146b729f141a004f134b17ff1056a02f0e7e666f0cff15ff0cdf5a6f0ccd419f0c55703f0b9fe27f0b6cc26f0a5ebc9f0a152d9f09f516af0797a86f06a41daf0650a15f01c7372f0188733f013a43befe15206efddcebbefbbffd3
  | 6, 38 => 0xfc2bb9bffc1f72d4fbfcfd2efbbb30a0fb837237fb694050fb6638cbfb5055a9fb4bff7ffb149b3dfb125793fb097ac0fad85279fab66595fa8fbbd6fa616dc0fa59b018fa45b840f9db1264f9ab4161f956498cf9380d48f92b8892f925d140f90bf21bf90a1ce3f8c044dff8bec0bbf8abd9c9f8ab0744f8a2466ff8973036f861b34ef8539345f8326ecdf81f2ad3f7e46735f7e3c797f7c965e8f7b7b59cf795662cf773ed8ef747a782f737b629f7190ca1f6d5cc04f6cb0509f6b1891ef682feb9f6766fa0f6716de1f65c487bf64c4963f63ba264f62e06e4f62a31a6f6288303f620064ef614e5eef605bddff5db1e75f5ca7687f5a37299f59348c3
  | 6, 39 => 0xffd89eacffcbab53ffbed489ffbc5343ff56eec5ff3fcce0ff1d62beff17a769ff095271fecffd0cfec4badbfebff166feb938eefeb73a69fea66b61fe7174d0fe624294fe4ab2e7fe0575fbfe02d499fded562cfde9683dfde3573dfd96e771fd878ab8fd81d662fd753e47fd6dee3efd4a38e1fd457a61fd3eea8cfce3fdaefccf564efcac4c48fca72477fca43004fc9b9161fc9b670bfc8f85e4fc7a84d5fc746aa9fc41d253fc3afd83
  | 7, 0 => 0x1535eec91514762b1504c68214893ecd141bc73a14165f9f13fcd118133a1927132011f0130a9ed212d84dd212b8d187129375d4128e1cb712456e3c114ad6b011480ab110c1540f0ff09d620fcfe6a20f3763590eeb96bc0eabdfd40e969ee70e94d39a0c7c1cbe0b7415e40b7172620b1c7a8d0b10d8410aa27b660a917e1e07e886ab07b7c0800792fd70073adb6406ab731606a4306e0695dedb064471cb0641bead062f70bc0627b5a6058ae5b404741f4304698aa00444a7bd0422d8d50408845903cb008c03c0f7a1037608b703721b81031d23ac0286cbd7025ff32b0217ab4e01da642201d50b05018893c9016b75b80134bc1201339bf40001354a
  | 7, 1 => 0x29e9108a299b673f29517ae12903197628ae21a128a56973287e1699283022c22830114f281f3c68274cdf8b273beb302738c1c326cac17c262967d925f60d8e24ba939723cabd9723541f342353949923058d0122e4b12a220f0623220a6b0a220342ba21e86199219c72292108326620efb2a820e1611520900567208ff405207bc4b1201d3a131f6208251f36f5cf1edf801c1eb50cda1e5406931dbe27fd1cd24e111c7085a91c25e65c1bd6d7221bbcd1751b700d3b1b3bf1f31a67ffc21a4da95819a10c51199db1771950082c1948b9a218fb10571877df4517e4c3af178fcbda177666d4175848861704909016ef8f8116ed62b0157b6d59157ad473
  | 7, 2 => 0x3f2f9e433f2e50a43eabee273d9f16d33d782e833d7395933d3c84943d261f663c8e428d3bf0c05b3bd480853b2f86b33b15f49c3af11fa53aec2bd03ae5641a3acb5ce33ac746eb39c3383b396e4066395639f53901422038f621a338f0c88638d6b795380d8d6c379c4b5237874a433724b42b3625664f35d06e7a34992b9234948bda33ec8e8b32fd534732c3617f32c1face32a85b7232871991323cc91131a8894e31a17fda313b11bb30d64ad7303e95e32fc6ef932f6f4b7c2ee2f1912ecc98a02e8df9bc2e4853522dbba09c2cf125812c9c2dac2c96f5e72c90f0762c824e872c51ff0f2c4e5f442be2276d2bb36b8a2b5e73b52ac8c5412aa5c092
  | 7, 3 => 0x55a1863d559dfb78554c8e6855441ba8552cd7ed54ce97405140c0405140a44250ebc86b50e886ee50b2f8f4506663df5020e54f4fe1d08c4df595584dc35ff44d3064c24d2eb0a94d0c13194ce9b9d14cdafe034c9dee0d4c9117434c8e95fd4c79e22f4befa5784b8b7ba84b6080034ad7b8b54ad254e14abadd284a4811d44a47810149f2892c49b6406849a19908496da9c5491f07df48cd9acf48b6f72a47e9e00a47e49a4d4794e8354770133e462da9a7456972f04566c9b44514477b44f8bc9544f16d8d44e178da4489f85643eb4f5b439d47c34392964a4348b25a430de51e420fce9241af40d0419861c541137f7340feb4a840f606c73fa6451c
  | 7, 4 => 0x707513ef6fd644116e600ac16e0b12ec6dc81f846d7981a86d27bf976cafd2806ca407886bd241a36b35f3876b298c696ab1e6196a4dfb2a6a2d52c66a0e3ccb69a434fc695aeec06945edb168e13b4e680ee22e67675c556726803d66ea377966532f48663e526065ff584665ece550651dd71b646b4c7e6458c262641ed54263ee0ffc63c9dd6d63a59fe06399182763905ff962a78954628352e16200c30761a282ae614d8ad960b5bc1a5d5967585d25fd4f5c8768af5befb3bb5b7aea8b5a92e0145a75d4c259f1c75659dfe10259aee97158353f1d5751487a574ae9d4571bfd4256d9c4c756c7056d56793705562a18b4562991b555f2f34d55b5df35
  | 7, 5 => 0x8ac0f9ab888c4f0787f7099f8781f23b877341d186e683a58679e4c2865ba5f3862eae1085fd3ea585e47cf5858175c184ba8a7084b690048461982f8452f85f83a5f69d837279c9832646e0821da55181f8499e81c8ad7c7eb6ceb87ea85d3f7e6a577c7e38859d7e155fa77dd2336c7d1f23717cef669b7c2e99d37c0282627bd9a1fe7b4948597b35028b7a448be47a12983779a33dbb79a15a13797e4b0c78cf00f377e69f0277e2a496779b07fb76edfd3676d2eae976c14c7775a9f2c9759b872e755beb317549b9e375245e3073fa6bab73dbbf0c73988186734371a672d222e171ede1c1719ccab471966c0e7175dadf7142214d7084651670798b4e
  | 7, 6 => 0xa3992f43a394f621a386ef23a2382ebca21176c3a1cd6904a17242e0a14ca506a12ab628a0a670daa02fff2f9fe750b49f8ec1f69f86c2f29f4422a99eb01c979e6ac1fe9deb45f69d71c91a9d2074669ccb7c919c5979b49c0c9e989c0481df9bfbc9b19b8709ff9aeebc99993be1cb9832c2bd9794e519973fed449731e2b896daaa4196cb26df96c2883c969d958d95b23cbc9564434e9560cb4894662cc29437c153940d47b793e65443934dd0309331b6bb92b868639269046491e68a3591d9dc0f9162da1991150f3a904c88f89001d5a38ee4a0bd8ecea3318dbf7a598da317c28d2b27318d05066b8cc2a1278c79f8e68c2b9ac88bcdae498b3baaec
  | 7, 7 => 0xbc02c1d7bbadca02b94095a9b8fb9ed1b8b64438b89fd615b88bc72fb84c20aeb836c830b81a4961b7b767dfb7726503b70acad8b6a4fbeeb6753372b6500419b6203b9db60cfd84b5f8860ab4cf7c15b4c8dc2ab47e0f05b46dec1ab4014982b3f67f4db3502325b2e52be0b28d87c9b2838dcfb1a35e9cb1668f9fb114149ab0bf1cc5b0867db4b05ada91b005e2bcaffd345bafaf2cc3afac4d82afa25492af2ed669aee56231ad6bd379ad256473ad03ea9dac4728c4ac03eb3eabfe9221aa8da461a9a14804a92409c9a8ddd46ba87fefe5a7e0442ca789a4f1a776a96ba6f7491aa6c668d2a67c37b7a5a50dbea5246b03a440292ca3be01a2a3ae3052
  | 7, 8 => 0xd90908c6d8bfc28ad8aac17bd8850c40d8743759d86acab5d8603749d855c9a6d83adb25d7ecd38dd65fe02ad62969e2d5d9b31fd5b80312d57ca510d4eccfa8d406c33bd330e64ed308ac2ccfb784e0cfacd24acf4c56c8cf4613f9cf34efe4ceb96e54ccdee386cc3dfe8acc351d58cbebd71ccbd6d60dc9f1662bc9b999b7c98078f2c94be5f4c937e24fc86d3f5bc83283c8c82c7fc4c8161db7c814d836c6c09285c588faefc4b69e12c4a8ef72c4970480c42cb0e3c3987f7dc346a476c3354b2ac26ce8c1c243b584c15f73adc0a639a4c07f0b76c0627357bff08ff8bf7e1dc7beecb385bde58338bde0785bbd8c51b7bcf13476bc9c3ca1bc938473
  | 7, 9 => 0xed4b8f13ed486192ed3445e2ec543a65eae0961dea1833b4e9a95faee9919633e9310871e922742ce910b028e910263be90b219de9081185e8f6208ee8bbb853e8b319b0e8105af9e7b72978e750cbe9e6e939d8e68e1f83e652d100e63cb273e61cfbf8e6036225e5fdd92be52ebf42e50ec693e4f32af2e4c0befbe4b9cebee46bc726e3f48996e3cbfb2ce3a03ed5e3105625e2d33177e2619ff1e236f6abe1e23fa0e139459be135a299e0fa2e19e0c96df9e077a3a5e00c758ddf798d19dee286bade9926d8dddf89d2ddbd358fdd1003a3dcd57440dc8b704edc379b8cdc15acaedb916760db65426cdae2ad37daadf591da7ce07bd9f80114d9da0484
  | 7, 10 => 0xff17a769fefb36f7fe9d86f4fe58901cfe533ed8fdebc10ffde8b87afccf564efbfcfd2efb1b6420fb149b3dfaea6c8ffad85279fa8fbbd6f9f12736f9d15f59f9d04500f983c164f9537098f90bf21bf88ccb98f7df9349f6f7151ef6831dc6f6716de1f5f65f9af5eb5451f5e411a9f55a25a6f50c1e0ef4b4a85bf42b8c2ff28255bef23daee4f0f730e7f0c87504f0737d2fefddcebbef58e2a0eee175d3eeafd7e4ee9fa897ee5ae00fee579e92ee0d3109edd02266edb83934ed9d5967ed932013
  | 8, 0 => 0xf832403bf09e748ee3acecfbe053157bdffe1da6d37f2a0dc9f1662bc6739ccdc3a52da3b6283dbab5d345e5b5b37e08a959ab69a954524ca5681ef5a5132720989433879832c2bd91e68a357b603c76779b07fb70ee41b149a1990846c369f0435560803f2f9e43395639f53901422036034b2b330a016d32b509982c824e872909de46263615ff18be7f331869875e1504c6820bea93c50444a7bd
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x78000028000010000006000002000000c000004000001
  | 0, 1 => 0x1f800008000003e00001e00000d800005c000024000010
  | 0, 2 => 0x1f0000087c00040000011f000080000027c000100000040
  | 0, 3 => 0x80f80040000017c0000840000400000107c0008000003ff
  | 0, 4 => 0x3def0010f8000843e00420000200f801000000403e002000
  | 0, 5 => 0x400f802000000fffe007fe0003f00001f10000f83e007c00
  | 0, 6 => 0x30000010007c08000002001f010000004007c020004010000
  | 0, 7 => 0x77bde837bdec17bdee08421f042108020007c100000078000
  | 0, 8 => 0x7c00203e000c1f00040f800107c00003def781e00000ef7bf
  | 0, 9 => 0x7c20003e0f801f04000f802007c00f83e00481f00200f8008
  | 0, 10 => 0x8000003ffffc1fffc00ffc0007e10f83f08401f84000fc000
  | 0, 11 => 0x8423084210fc210866108431084211842108420084210001f
  | 0, 12 => 0x87ff0843f084218c4210c4210846308423084210fc2108621
  | 0, 13 => 0xc631886210842f08421684210a421084a1084230846118421
  | 0, 14 => 0xfc3f087e18843f087e1f84330fc21887e108c3f08421f8000
  | 0, 15 => 0x10000108000003ffffe1fffe10ffe1087f18c43f8c421fc421
  | 1, 0 => 0x10842f8842148421094210846108421884210842108020001f
  | 1, 1 => 0x10bff1085f1084294842148421086210842f88421484210862
  | 1, 2 => 0x17ffff8be21085f00042f800014a52f8a52948521084218842
  | 1, 3 => 0x1fc2108c631fc6318c6318c6118c6300c42108610846308421
  | 1, 4 => 0x2109f2108427c84210c42108420000f90000007f18c63f8423
  | 1, 5 => 0x27ffff93e427c9f21084f8000213ff2109f21084a53e425284
  | 1, 6 => 0x40000fa000000c631be6318c62fca5f97e5294a5297e5294a5
  | 1, 7 => 0x423ff4211f42108c63e8463084211f4210847d084214842108
  | 1, 8 => 0x4fd29fa7e94a5294a7e94a52947ffffa3e847d1f42108f8000
  | 1, 9 => 0x6339cfb19ce318c67d8c6319f6318c7318c6314a52bea5294a
  | 1, 10 => 0x6b7bdfb5bdef5ad6b7ed6b5ad6b5ad033ec6318cffd8c67d8c
  | 1, 11 => 0x781ef03bdef79ce73bee739ce739ce0380e739bdef7edef7bd
  | 1, 12 => 0x7bdef23def785ef7bc0f7bc0f7bc0f7bde003def0000f03def
  | 1, 13 => 0x7bfef7bdff781ef7fdef7bfe07bdeffbdef7bdef7bdaf7bde8
  | 1, 14 => 0x80000fc0000420000050000018000003fffffdeffffef7ffef
  | 1, 15 => 0x84010fc20084210003f0800108400014200006100001078000
  | 2, 0 => 0x84210a421084e108425084211842108421080210803f084010
  | 2, 1 => 0x842118421087e10843d08421b84210d421086210842f084216
  | 2, 2 => 0x8421ffc210fc210863f08431084214fc210a421084a108423f
  | 2, 3 => 0x843108421487e10a421084bf08425284212842108c3f084610
  | 2, 4 => 0x84610fc23084210ffff087ff0843f28421f87e10fc2108621f
  | 2, 5 => 0x87e1f843f087e1f84250fc21087c000425087e128425094210
  | 2, 6 => 0x8bc210c4210fe210863108423884210c4000021fffe10ffe10
  | 2, 7 => 0x8c63f8c6318fe318c6718c6318c4210c62000230843f184210
  | 2, 8 => 0x90842048000023f8c7f1fc6338fe318c7e108631ffe318fe31
  | 2, 9 => 0x9484204a4000250843f284212942108484217e4210a5210842
  | 2, 10 => 0x94a52fca5294a5294a1294a4094842fca4214a521087290842
  | 2, 11 => 0x9ce7304e6318e731085318c639884214c2108652fca5294bf2
  | 2, 12 => 0xbdef705c0000294a53f4a5294a108425000002739cff39ce73
  | 2, 13 => 0xdef7bdef7bd836000018c631fc6318c61084230000017bdef7
  | 2, 14 => 0xf0000077bdeffbdef7bdef7a0e80000739ce7f9ce739c6318c
  | 2, 15 => 0xf7fdef7bdef7bdef7b9ef7bc0f43def781ef7bc0f7b9e07bc0
  | 3, 0 => 0xf800107c0007fe00021f00008f800027c0000be00003f00000
  | 3, 1 => 0xf808007c02103e01001f00400f801f07c00403e00101f00040
  | 3, 2 => 0xf840007c1ffffe0fffbf07fe0f83e007c0f7bfe07bc1f02000
  | 3, 3 => 0xf884217c42103e20001f0fffff84630fc210ffe10847f08421
  | 3, 4 => 0xf98c6ffcc631be5294bf2109ff908427c80003e318c7f1085f
  | 3, 5 => 0xfb18cffd8c633ea52bff5294afa5294fd0847fe84211f40000
  | 3, 6 => 0xfc210ffe10843f00001f7bdeffbdef07dce77fee739df6b5ad
  | 3, 7 => 0xffc1ffffe007fff0005ff8000fca5297e318fff18c63f87fff
  | 3, 8 => 0xffd0847fe5297ff2109ff8c63ffc4217fe10ffff0847ff8421
  | 3, 9 => 0xfffff27ffff87ffffc1fffc1fffe318fff087fff8421ffa529
  | 3, 10 => 0x7fffff7ffffe1ffffe8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1ae712a79c4aa0722
  | 3, 0, 0 => 0x33cb44330066258cb300662c34530067aac71300522067230067aaa71300520da0d30055e672e3005ee900d300540ea71300558e23c30055cb453300509220d3006625aca30067eaa71300540e25e3
  | 3, 0, 1 => 0x548e24b3006ceac713003e504723005414c713c0491046c40054174713004dd040d30054cb44b30067eac723005eaa00d30067ea871300358e20d300602ab4330066d9443300540e201300540b6433
  | 3, 0, 2 => 0x67eac74300540e24b30063aac71300544e20d30040db27130053cb443300330b451300736a07130051e067130060252a13003f50e71300548e20d300540b44530056aaf2e30067daa71300646ae5a3
  | 3, 0, 3 => 0x602ad44300712ac75300548ea7130050d240d300558f20d3005d9f27130035cb4433003ed0471300702a075300558e225300662c32e300558f40d300540e20d300662af4530054ce20d3004b9265a3
  | 3, 0, 4 => 0x558e2403003e502713
  | 4, 0, 0 => 0x540b44b21a003310e4e9c500180ab50c96800c05ea1c8740067e069d22a0033303411c900148871c41a800cc61a58ca4006625d0e652003312c652e9001989f27486800cc595944340063aac5a21a00331608710d00198b932886800cc4b198ca4
  | 4, 0, 1 => 0x522067538a00330e56510d001339643904800c055902714006627d2e4120037903409c50019881a748c800c03a50471400574b44306a002a0712d03500150411c41a800cc4b99443400602aa8138a00331034e9150019f81a748c80099a44860d4
  | 4, 0, 2 => 0x602eb03392003312c65299001989632858800d0b30b44340054cb44306a00331439f20900133410e01a98081a08d82c50067e1c9d21a0037986ab2750014895c38b4800d4d5a1c714005da670321a00358cc2d10d001bc7ea08e2800ab50cac0d4
  | 4, 0, 3 => 0x542067106a00331064e90d0019865a0886800d4c150471400701f2823aa00330e5411c50015a8720886800c055a872e400540b44306a0033ecb2d10d0019f8327486800c055a860d40070206823aa0021c82388b50015699cb01a800cc4393a434
  | 4, 0, 4 => 0x52a065a25a0033f036590d001bc92208e2800bf540860d400702a07106a0034ccc2d10d00198a1c390480099c0d02434004ce068725a003819a6520900180a81c41a800a83e4e20d400639945a21a002ac6521835001988733086800d055ce20d4
  | 4, 0, 5 => 0x6b5985a21a0030103411d1001c0cd40d9480099cb1940d400558b44312a00331034f0b100180a1cf93a800c04090271400662ad4306a00178a62d10d0018094b2886800cfb50e20d4006c258ca06a00331036590d001b397208b4800c34b1985a4
  | 4, 0, 6 => 0x63a068238a00331759f10d0019f8727496800a140d044b400662ecca21a003316cb290d0018094a08e2800ab168a20d40050a06f7412002ed0338959001bcc3540b4800a440ce201400539047106a0021cf3439c5001a981a08e4800a440cb6434
  | 4, 0, 7 => 0x6025cd32d200379986620900198bac38e2800cc4393a4b40068ead4306a00389563883500180ab28458800cfd58e25e40061aad4306a003012a4b169001a1cfb3086800bb3e4b4434006f2f50e412001f6822d10d00180bcc0d04800d5c3994434
  | 4, 0, 8 => 0x4ce570e41200290711c835001348720886800cc50d940d400662590e65200286821d8350015c9e10c1a800e05da0671400439265a21a0033f2c87329001bc9e27496800c055a5a5a400540e21706a003312e65035001502d12c1a800c05da06714
  | 4, 0, 9 => 0x602789c21a003017aab439001986520486800cc3290e4b400662e2cc21a003430e411c50019f974393a80081a04e256400602ad4538a003230e4116900198b0cf88680065168862540061aad3c25a0033f716610d001a19f20886800a8274860d4
  | 4, 0, 10 => 0x67dca9d21a002b9338710d001a1ab1c41a800c040d0271400328b45106a0033f76819c50019fab1d4e2800de4390e714006627d2c412001f2812d10d000f94396896800c042104714006b2ac7106a003312e87275001bccc40d9880078208e20d4
  | 4, 0, 11 => 0x3e504712f20030155411c50018096b28b480081a08f40d400602ad3c22a00331618710d001c081a04e2800c040d40824005ea910306a00330e54e90d001cdcc4b194800cfb28e25e400602f50541200330db4110d00198bb40ce28007ebe504714
  | 4, 0, 12 => 0x67eac5a25200301436a0350019f81a04e2800a4330b44340040d047112a0034d5638835001a3bb40ce2800cfae960714005d5f27106a002af2e799690018086a08e2800da330b443400330b44312200364cc2d10d0018068a58b4800ab16886404
  | 4, 0, 13 => 0x6f6068239200362cc2d10d001bccc4f9048007ca08ea714004b1245a06a003672c4116900180aac0ce2800a440d747140072f30ca06a0037998873290019881a04e2800cc381940d40066258ba532002670e4390d001ae96330b4800abd1a5c5a4
  | 4, 0, 14 => 0x67eac7100a0034703409c500103411e41a800a8178b443400328b4432020030156a19790018094a74868007ea08b44b400661988721a00256822d0e90019fab16c86800cc50504434003e1045a06a003312c6512d001c9cc3281a800dbe02ac714
  | 4, 0, 15 => 0x602c3452d2002ad46871c5001bcab27496800cb4ce1c82400662c14306a003313c6610d0019faa96886800a143904434006619496162002b90e4110d001c0bac0cea800e066a069d400602d95638a0029103531c5000cc2d10c7e800ab439e6714
  | 4, 1, 0 => 0x572ac4306a0033124411c50010579a08e2800c0512068240066258ca06a00301564e929001c0bc40d04800d8c0d984340070eac5a25a00291338710d001c481a08ea800cf40d027140060258cb2d200290ea388350019fab1c412800cc4f904754
  | 4, 1, 1 => 0x67ee30e21a00331034f12d00180ab4f486800c05da87034006628b3e41200301564e10d001503890c1a800c055a867540067f2ccc2d200174a82d10d0019887208ce800c05553843400602acda06a002068d3883500198974b194800ab168863c4
  | 4, 1, 2 => 0x602ad45a1a0037956871c5001808721ce2800cc5ea1c82400601d482392001f2822d90d00103411c480800bdbcd040d400662590e4ea00331718710d0019887208ea8005c298b451400602ac710e200301414e90d0010e439c4ac800cfcb21c9d4
  | 4, 1, 3 => 0x67aac5a21a00266cc4110d001c36516896800c04f93c71400541707106a0033f7aab03500180ab2849680079a08da0d40067d88a638a0035356a183500180ab18c868007ca08e20140043994432120033d552d10d00198b943886800db66198434
  | 4, 1, 4 => 0x4ee1c8221a0027c82219090018087274ce800873d1047140055cb4431e20037905411c500180a1c0d0280065168863c4007021c8738a00291032d1150015aab4b01a800da558e20d40040de682392002ac711203500198a2c390480081a08f8754
  | 4, 1, 5 => 0x61a789d25a003310e439c500198a0a081a800d3b30b44340052a067106a6a606ab4b169401a5963281a800cfc390e714006627c8721a0033f562e90d00180aa208e2800cc4f104454006f2a05a25a0021c823890900156a41c41a800e5602ae5a4
  | 4, 1, 6 => 0x602368238a002a05a21805001806518c868005c2a4b443400602ad0538a0030156a1805001bcabc38e28007d208e20d4006f3310e4ea0036f986510d00180ba438e2800a4168863a40055a670e21a00267036610d0019fab2e8e2800a443a06714
  | 4, 1, 7 => 0x61a1c8738a002af2e2d159000d62d10c1a800c05590472400662c12c06a0030156a182500156388fc1a800cc5b194434006f20682392003017b8720900198cb4399480099c1504434d1c0d7e962d28030154819c50019e6516886800e06621cca4
  | 4, 1, 8 => 0x6a6ed0338a003010e411b500198cb4f904800d0d58bc434006627c9e21a002ac5a29035001809e2748a800e06627c824006f30d569e20033f56531c50014281a08ea800e6d22067140040dee8738a003470e439c50017a7ca081a80081a08e23c4
  | 4, 1, 9 => 0x662ad2c2f20033f542d10d000fc411c49680078a08e20d40070d985a21a00301414e8350019fab96896800c039904714c040da2962d2803014482a0900180abcb8b4800d84399443400491047116a0038303411c9001809e2748c800cc4913a434
  | 4, 1, 10 => 0x6621c9e21a0027d334110d00180b2ad4e29ae96208b42c500661b8cc21a001f2ba411c5001986510c38800d04390e71400602ad3e38a0030156819c9001a0ab168968008721ce22c4006f21c8238a60248822d0dd4015799c388680099c3994434
  | 4, 1, 11 => 0x3f1047106a00291037b9c50019f62a90e2800cc4f50443400330b4431da002670341115001a981a04e2800ab438e2564004ce1c8238a003312c660350019e81a08e2800c05faaf2e4003e50e7106a0027892218350014887168969808b208d8285
  | 4, 1, 12 => 0x6061c8238a002670e4110d0019fab1688a800cfb30e25a40041504712b2001f2a6411c500180ab4b0b6800c055a1c7140070206823e200330ca4b12d000ca2d1481a800a44393a43400662af2e2d200291033892d0018072a1ce2800a81c4500d4
  | 4, 1, 13 => 0x602ad435d200206d8388350018082a08e280099a08863a400662069c21a00256912d035001a06516896800c0556585a40066278871620038156871c500198873285880095c39047140067e069c21a003312c651790010e4e90c84800cc33104714
  | 4, 1, 14 => 0x6ae58ca06a00331034399d0019882b2886800dc520b40d400662ad3e21a0021c9d218fd001c082a08e2800af168860d40067d985a21a003313e410b100149819c41a800c35593a4b400522067106a002a0ba2d10d001a0ab96896800c3602ad434
  | 4, 1, 15 => 0x67e0a8238a00206f5411c500198922741a800a8298b4434003f5047106a0030156a1a99001806aa08e280081a08e456400602ad4316200284821c83500198ab438e2800cc40d987140067e06a125a0025c822d0f10018282a08e2800c040d3c674
  | 4, 2, 0 => 0x703310e4ea0030103411c9001b587208e2800cfe5a1c9d40067a069c21a003017abb40d00198652088a800c05593a454006620a8238a003870e411c5001c075208ea800cfdf9984340050a6d03412003010e419c50019f651688a800cc40d0e754
  | 4, 2, 1 => 0x702068239200387563883500180b6324e2800cb540b40d40055a86f306a00300e5411b500000a81c41a78090a08d81750064aac5a06a0034756871c500198cb4393a8007ca08b445400542764306a003312c5c29500180ab2748c800e6e7eac714
  | 4, 2, 2 => 0x662af0e38a002bd50218350019881b288a800d9d58b4434006621cca38a00378e5411c5001a382a08e2800cc55e7c4340067e06ca22a0030503411c9001989f32886800ab51a860d4004ce1c8225a00301036a9c50019896ae14880087208b4534
  | 4, 2, 3 => 0x67f30cc21a003313e411c50019881a08e4800cccf50443400558e23b06a0030165ab1c50019f81a08e480099c393a43400548b44b21a003017a81a0500180ab4b0ba800cc40d3c75400602988238a0021cf9411c50013b4e90c1a800d0330b4434
  | 4, 2, 4 => 0x602ace538a00369434103500180bd43504800c9328b40d40067d989d21a003010b411c50019fab1c496800cc43994434004ce5d0e4120030156971c5001a98721ce2800c055a873e40067daa5a21a002ac6f21835001c0cd4f104800cfd7cb4434
  | 4, 2, 5 => 0x522590e2d20034703411c900180bb3a8e280079a44e20d4004cdca8221a003313e4110d0014299c39048007ea1cb4434006f30d3c4ea002a45a21835001c0ab208ea800e6be50471400661989d21a003312c6500500156a1cc81a800c055942754
  | 4, 2, 6 => 0x6021cd438a00301576f9690019fab1c41a8009a40d04434005da06f338a002905a1c0350018094a58b48007e21cb44b400602ad4387200367572d10d0019892208bc800d9b28b4434006f2a07106a003713341035000ba52168a2800cc43904714
  | 4, 2, 7 => 0x67e1ca121a0029143818350015aab43886800cfae162714004b1045a1e2003014382a0900176b9c0ce2800e055a067540060206a118a00301569e129001809f274e2800cc5da78434006f2eb0e38a003310e4e8b1001bcab4f096800cd66258ca4
  | 4, 2, 8 => 0x40de68138a00276822f10d0019b5c29086800cc3290e2c400602ac823a2001f2823892d001cda816886800dd66194434006620a9d21a0028f032d10d001cdc055a86800cfc392c71400522850306a00300ea409c50019f82a74868009dbf504434
  | 4, 2, 9 => 0x6f2ed0338a0033f573883500180aacf08680081a48e20d4005d6670e21a0036703411c500150521c41a8005ea90b443400662788121a003313c4392d00180abd14b4800cc439944b4006961cca21a002e12c2d03500198b04f886800c041504724
  | 4, 2, 10 => 0x338b44306a00258ca21035001a0ab1c41a800c055a0674400439bc8221a003312c5ca91000f9411c41a8007e208ea71400602eb0538a003313e4112d0018087244e280081b64b443400602ed5638a6ba06962d0b1401522d12c1a800a440ce25e4
  | 4, 2, 11 => 0x2b5578710d00103411d44e800c05865c5a4
  | 5, 0, 0 => 0x602069f4103540180b5b114c435006f3271641169401a987208e20d50067d94c421835401c075208e20d50066606822d90d40198be40d04435006db3eca218354019f75328860d5006f30d03439694018081a78ea5a500662c8ca218354019f81a74860150040de6823883540180abcb8b4175
  | 5, 0, 1 => 0x55e1c5a2b10d40103411c47e0d500661c0b852035400f372a08b443500662069d2180540180ba40ce20d5007370156819c540180a440ce20d50065b00e5411694019f81b30b4435006621c822d0b1401bcc040d025a500439945a2b10d40180642993a435006621c822f10d401a05d290b4435
  | 5, 0, 2 => 0x6027c82389694014681a08e20d5006020682391694018090a08e24b50060a0a822d10d401bcc03f5045a5006f21c822d12d4018681a08b44b5006c1948221835401a366208b4435006f331034e835401989e208860d5006db30ca218354018666208b443500661d4ca21835401bccc43970a45
  | 5, 0, 3 => 0x2e14c5a218914019f81a99047150064f1703411c54017a81a08580d50067f2d0365035401b879a08b40d5006f21c823885d401809ca08b44350067f00cc2d10d4018081a08e204500602f50e4110d40198ab438b44350061a0682388614019881b30b44350072f30b8520354018096311600d5
  | 5, 0, 4 => 0x66258ca2183540180afa08b44350066300cc4110d401809e350860d50061a06ba411c540180bf415044350060242872d0b14019f81a58b44b5006f30d3c81a094015b9e40c860d5007033103650354017381a08e20d50073667034110d40103411c452185006d170a62d10d4016a96290b40d5
  | 5, 0, 5 => 0x68606822f10d40180bdc0d040d5006021cca2d10d4018081a08b6455006a606823a9c54019881a08e22c50040d045a2903540198cb40d940d500439047d2d10d4018090c590e5a50068f0d03411c5401a381ae9047150067f30ba5210d4018081a08e40150040d3a8f218354013365208860d5
  | 5, 0, 6 => 0x6f21c9d4110d4019f82a08b443500602c1568710d401037aa08b44350067dd482388354018087208b42d5006f206823892d40180abc38b4435003f5045a218354017ea440c860d500602acdc218354018681a08e2295006621cca5210d4013e41168ac43500601aa822d10d4019881a9904715
  | 5, 0, 7 => 0x602af0e819c5401805d2d13a43500601989d4110d4018096328b40150040d04711185d40198962e1484b50070206823d85d401bdc040d045a50072730b852035401a381a1ce20d50043904712d159401bc87274b443500601fe822d10d401809e2749643500602ac823892d4018681a1ce20d5
  | 5, 0, 8 => 0x602eb032d90d401809e274e20d5000033f0e4e90d00180a1cb21c825006620a822d10d4019acc40d3a4350070e1c822d10d40103461c42e0d500661d482388354018081a04e20d50052170a62d10d4010341168ac45500601989d2d10d401808720cb44350067d74a44e90d40180872751c435
  | 5, 0, 9 => 0x7373f562d10d401809f208b443500601ca812d10d4018081a08da0d5002e1485a21901401b587208b4435006025f1741169400fc41168960d500602ed03388a140198b7c397043500662590341179401985d2913a435007370102411c5401bcc33a9045a500602ac872d0b1401808ba08b4295
  | 5, 0, 10 => 0x55904712b035401bcab274860d50068206822d12d401a3ab438b4435006c206ca21835401a381b30b44350061a06cc2d10d40000c055a860d4000038103411d500194c040d0e5a500602eb033880540186bf40d044b5006aa068238835400cc41168862c5006627ca44110d40000cc4393a434
  | 5, 0, 11 => 0x66170a44b0b140180ab50e580d50070eac5a218354018092208bc5a500602d8c92d10d401809ec15044350060206822d11540180ab438b44b5006021c822d90d401988729104715006021c823896940000a8168860d40040d946721835401809f40d04715004f13a562183540103411c458185
  | 5, 0, 12 => 0xd4c0d56822d10d80103411c458295006022c82388614018081a08b44650066258ca5c035401a281a08e20d5004ce06ca2183540180afc0cb44350066301036610d401a381a990471500602fd0e6510d401a381a08e22c50061a06a6411c540180ab4f0bc4350040d7482388b140180ab438e2175
  | 5, 0, 13 => 0x6622c822f0a140103439c4580d500601a0962d05d4010361a08e20d5006f2068238835401808721ce2435006021c9d2d0b14018087275042c50067edcb82d10d401808722cb44350067eaca4388354010e41168ac435004ca0682388354018081b54b443500602acb43883540180bf55e1c435
  | 5, 0, 14 => 0x60248872d0b140180bb4f0b443500619d4823883540198962e1480d500602ad033892d401bcc0491045a5006820687388354010e81a08e2565006022e822d0b1401809e274860d500602ac8238835401338720886175006f206823a969401c087208e25a50040d04711583540180bac90b40d5
  | 5, 0, 15 => 0x602fd3e4110d40198abc38b44350040d0471338354013381bdd0443500662c13c218354019887328b4435006625d2c5c291401988732904435006f1ca822d10d401bc7ca08e20d500602ad0e4e90d40103411c47a0d500662429d0b835401a382a08b44350066170a64390d401a375208e20d5
  | 5, 1, 0 => 0x2e14c5a218fd4010366168862c500602ac9d160354019887208c22850060298822d10d4018087208b4435006017ca74b1694013381a089643500439f2822d10d4014881968960d500602aca1388354019881a78860d5006020a823885d4018080208e20d5006020682339794018281a08b4455
  | 5, 1, 1 => 0x602fd034111540156819c4ac0d50067e7c822d10d40175873ccb4435004ce06823883540196c05d61c5a5006020681388a1401c0ab208e20d500602fd0e411c540148819c42e0d5006021cd46510d40180964390e5a50067eacca218354018087208d043500601c4822d10d4019865208580d5
  | 5, 1, 2 => 0x6020c822d10d4010353208e22c50067d985a2185d40186c055a585a500602ad2e8716940180872850443500602ad2c5d1694018381a08e20d5006627e8221835401562d10c760d500602cb562d10d747035fa08b44360066278b85310d401809640d045b50060170b1411c5401808740d04715
  | 5, 1, 3 => 0x6624282388354019f662e8b4435007021c822d10d401808726104435006360682388354018081a08e23a5d1cb170822d0b1801989e208960d5006967882218354017e87208ac4350067e06822d1154018082a74b4435006021cb8581c54018082a75044350067e1c8238969401989f208b4435
  | 5, 1, 4 => 0x67e1d036510d401cdcfb28b443500602ad2e2d10d4019881a08b4455006022c82388b140180aba1cb42c5006021cb8439c5401b8c0439045a500602792c87209401bcc3485045a50060206a3411c54019887208e25a5006a61c872d10d4014881a74860d50060194872d0b1401808725904715
  | 5, 1, 5 => 0x73730ca4110d401cdc05593a4350068e1cca2d10d4018085a08b443500602ed3c8190d4018287208b4435006021c822d11d4019fab1689643500602ad0338835401cd81a08e256500601ca822d0b14018081a1ccc615003a9047116035401a981a08b6435005d6e70e2d10d401c08740d04715
  | 5, 1, 6 => 0x6a606823880540180ab394b4435006022c823895140180bd40d045e50061b014381a0940180a1c0d748250067eac712d0354018087328b44b500601fc82388354019f9e274860d50067eac8238835401988740d9443500602aca1218354019f81a38e20d500602c13e2d10d40198b2c3970435
  | 5, 1, 7 => 0x4ce068221835401cd7ca08b443500602ac963883540196c0439047150067f2cb853169401bccc40d045e5006f3270e4116940180bf4390443500602af0e2d12d4018081a08f00d500602ac9d21809401c365168860d500602068938835401809e204b44350060278872d12d40180a1b11480d5
  | 5, 1, 8 => 0xc040da2822d10d8019f81ae93a4350061a069d2d12d40198c0439944350040d045a258b54018681a75044b50040d3a43210354018081a95047150060198c92d10d401989e274860d50060261224116940180873213a43500439e6823890d40198ab208e20d50043970a4219094018181a08e20d5
  | 5, 1, 9 => 0x70d70a42d12d4018081ae162715d1c0d7c962d05d80180bd5d6060d5003cd225a218354019f87208b4435007370103411c5401c0ab40ce20d5005222c5a218354018081a08e234500602870343835401bcc3559045a50066206ca16035401b7c04b1045a500602ad3c960354012b81a08e20d5
  | 5, 1, 10 => 0x2e1485a218f14019fb22e14c43500439045a218f14019887208b4435006027c822d12d40180aba08e20d5006020682388094019f8740d04715006627d034110d4018087208b44850060206c95d1c540180ab4b14c5a500602ad2c2d0b140180bb3a8b4435006630d034e90d4019881ae93a435
  | 5, 1, 11 => 0x68e06822d115401988740d04715000030176819c50012c873cd045a5006a6ad3c218354018092a08b42c50060258b952169401986e328860d5003e54882388354018081a08e41750067d98a62d10d4018087240b443500602d6ba411c5401bca8168860d5005de1c822d10d4018981a08e20d5
  | 5, 1, 12 => 0x67d88b85310d401cde040d047150061a2c822d12d4019f5d298b4435006627e82218a140196c05da065a5007373f036510d401986525850175006021c9d308a14018081208e20d500602f50e4103540198c04f90443500662c8b85310d40103411dcea2850072b010e411694019865320860d5
  | 5, 1, 13 => 0x60278ba5810d40180b9328b44350060258cc65169401808d208e21750067e06d22183540198c043904715006fb010343969401ae66208b4435006027882389794018090208b4435006021cd42d10d4019fab168860d50060206823d9dd40198b643948435005da06f32d10d4018b90a08b44e5
  | 5, 1, 14 => 0x6f2eb0e2d10d4010e41168ac4b500602caca2d10d401809fa74860d50032904431d835400f341168700d50066206823a9794019fab40ce20d500602870353209401034e90c7e0d50040d7e823883540180b0438b44350073731036510d40180a1c0d042c5006db30b85310d401985d29904435
  | 5, 1, 15 => 0x60258ca5803540198a1cf1040d500602eacc2d10d401a39e274860d50061b012c651694018097439945a50068eac82388354018096329745a5006027c9d2d10d401869e274860d50061aac8238835401809f275044350060244822d12d401809e40d0243500328b4431d835401809e40d0e4b5
  | 5, 2, 0 => 0x60206962d0c5401335c29904435006021c9d3896940180bd40d047550067efd0e4110d4018087275047150067f0156388354019f81a993a4350069658b852035401809e274960d500602af2e8716940198ab40ce20d50055a58f32d0354010341168aa2d5005b61c822d10d40180b2d5cb4435
  | 5, 2, 1 => 0x6025cca2d10d4019881a74862c50067d70b12d10d4018081a1ce25e5c04859a822d10d8018081a74b445500602d6cc2d10d401bcc5c39045a50067ed6ba5210d4018081a7504455006db01434103540176b9c0cb44350060286ea41035401af66208b4435006f3010e43969401bcc355a065a5
  | 5, 2, 2 => 0x602069d41119401cdcfc0d04715005faef0e4110d40180abcb8b4435006024282389854019f651689643500662fd0e4110d4019481a1cb42c50061b0175819c540180bac0d747150040d0471168b1401809145d045a50040d047d38835401bcca40d045a5006f301034116d4019881a993a435
  | 5, 2, 3 => 0x67d94712d0354010e4e968ac43500601d4812d10d401807521cb44b500602ac9d2590d4010e4ea08ac4350060206b3411c54018087208b44b500602af0338835401c581a08e20d500602069d2d1194019f75274860d500662d6ba5210d40103411c4ac4b50048504711603540156a34b0b40d5
  | 5, 2, 4 => 0x40d0e5a2b0b14018081a08e22f5006020683388354019875274860d50050e06f341035401cdcc40d04715006021c822d13d4019f87258b44350060206823e1c54018072b28b44350064a06822d035401b7cc2e148435006021c8238861401809f4b9045a50068e1d03411c5401986520896435
  | 5, 2, 5 => 0x30103409c5001bcc3329045a5c040d045a1b8b1801ae81b31044350050a06f34103540186c043904715006021cba411c5400f941168964350060170a43190d401c381a08e20d50066242822f05d4018087301045a5006619482388354019fbf558860d500602aee52d10d40180ab274e20d5
  | 5, 2, 6 => 0x66206ba5310d40196c040d025a500703310e5c2914018087208e22950067e1ca44e90d401ac5d290b443500602eb0e2d0b1401b581a08e20d5006021cb44e90d4018087208d6435006022c822d1154018081bdd04715006f21c823890d401ae81b30b44350067f2d034e8354018887208b4435
  | 5, 2, 7 => 0x6632d034e835401564e958860d5006022e822d1394018096328b42c5006632d0e5c2914013c4e90c580d500602873e4116940156411c4580d5006f33503411694018081a08e24b50067970a42d10d4010379a04b44350040de6872d12d401c0cc40d3a0d50060206823887d400f9411c4b40d5
  | 5, 2, 8 => 0x6a6f5034103540103411c44e0d500662d8b85210d4018097489045a5004ba1c822d15940198872913a4350068ead033883540180bb484b4435006021c9d2d10d40198642d0860d5006021c873883540186ab40ce20d5003f904710b8354018087275044350060258ca53169401a481a08e20d5
  | 5, 2, 9 => 0x602088238835401bcc055a780d500602c8ba5810d400ed411c4500d50066258ca140354018081a1cb42c5006f22c8238835401a15d290b443500602ad435203540180ab4f0860150060238822d10d401c081a9104755d4c0d4e962d0a1801986e208860d50040d04780b835401a75c298b4435
  | 5, 2, 10 => 0x602cab42d10d4019f65168860d5006020c9d2d10d40180bac0d4c7150060196822d10d40180832750443500601d4823897940180bac0ce22c5006020a822d1154018072a08e25a5006027e9d218a1401af81b30b4435006ce06822d10d4015052168860d5004ce06b85310d401988732886175
  | 5, 2, 11 => 0x601c4822d0354014881978b443500602ac9d21835401bcbb40cb44350067eae5a218354018087330b443500602af2e5c1697530352258b42c600601b8d4218354013381a08960d50040d04712b03540180bf439044b50070206823892d40198652d0860d50040d245a218354019f81b2896435
  | 5, 2, 12 => 0x602eaea388354019f87208b44b5006621cba5210d400e541168ac43500602873c4e8354018087244b443500602ad3c218254018097439045a50066206ca2590d40180bb558b4435007374703411c54019865208860d5007430103411c54019fb0558860d500491045a2a835401cdc340d04715
  | 5, 2, 13 => 0x491047116035401808b43904715006627c822185d401b496208b40d50066a0682388354019d87208b44350040d3a6721835401808729904715003e5045a218354010379a08e25e50066206ca388354012c79b28b40d50040d04711d83540180bac14b443500602cb03411c54018081a78e25e5
  | 5, 2, 14 => 0x60206823883540180b24f17443500602068238955401037ca08e20d50040d046f21835401a0ab168860d50040d047614035401ac81ae948435006f21cb8411c5401a966208b44350040d0471130354019887208b44b5006f30d03651694019a81a08ea5a5006f3050341169401bcc340d94825
  | 5, 2, 15 => 0x602fd03438b140180ab4b8b40d5005d606f338835401809740d0471500602fb034110d4013381a74860d50040d045e2190940180a1c39045a50055a067116035401989e208bc435006021c823895140133872e14843500602fd0e4e90d40180a1cfa06825006621c823885d40180ab438e2435
  | 5, 3, 0 => 0x60242812d10d4018090a1cb44b50069974a42d10d4019f87274b4435006a70d03411c5401a981ae9047150067e1c9d4110d401bc9e208b44b50070206823b8354019f90a74860d50067eac5a258354018072a08b443500601f28238835401808ca08b4435006024896411694019f81a08e24b5
  | 5, 3, 1 => 0x61aeb032d12d4018075208e20750064f1703439694018081b2d0443500662429d21835401808b208e266500662eb3c21835401439940d040d50060206a1411d54019fbf328860d50060206e5411c54018087208b43850066206823892d4019fab1c42e0d50066170a4218714014887168860d5
  | 5, 3, 2 => 0x6ba1cca2d10d401a981a1ce20d500602ad4341035401809640d985a5007030103411794019887274b4435007020682388354010e4ba08b4435006fa1c822d12d401805fa912c5a5006021c9a2d10d4019f81b28860d50060206cb2d10d401988727504435006021c87388a14018096329880d5
  | 5, 3, 3 => 0x64f0d16411694015041168860d50061a58ba521694019fb2439704350066206872d0b1401bc8b208e228500602fd2e872094018087220b44350066206872f10d401cd81a08e22c500602aa812d10d40180ab50cb40d50070206823a9694010e79a08e20d500602ad2c8716940180b940cb4435
  | 5, 3, 4 => 0x64e2c822d0a54018074a08b443500602f503410054018281a08e20d500601d4823a9c540196c0491045a50066242823090d401c07ca08e20d5004ce2c8221835401806a208e20d50066206ca2183540175b9c0ce20d5006020a823890d4018081a78b42c5006020682388854019fb4298b4435
  | 5, 3, 5 => 0x4ad045a1c8354018081a08e214500602ac812d10d4019f97439045a50061a1c822d12d40180ab21cb44b50070d70a62d10d40198b24397043500601b89d2183540148819c4860d5006024b0e411694019fab274860d5006f206812d10d401bc81a1cb44b5005f9f282218354019fb3a90b4435
  | 5, 3, 6 => 0x6625d0e4116940103411c450165006a6ad0e2d10d401a981b30b4435006ae7882218354018087208b449500661949621835401bc90a08b44e500662ac9d2183540180bd40d040c5006fa06823892d401bc7ea08b443500345045a21835401037ba08b44b500602e9032d0b1401a387208b44b5
  | 5, 3, 7 => 0x50a670341035401989fa08500d50060259054116940180bf39504435006024282389794019887208cc1750067da8ca218354018787208b44350040de6823a9c54018f87208b443500602870e81a09747035da58b42860043904711485d40180ab43970715006b574a42d10d40180b3c0d04715
  | 5, 3, 8 => 0x52259032d0354018681a08e24b50067e1d034e90d40180bb328b4435006a606a6411c5401809e3114c4350066170a44b12d4012b873cd045a5006f279034112d40180b6594b4435006a60682388b14018089a08b44350056aac82218354018087218b4435002e1485a290354019f81a08e20d5
  | 5, 3, 9 => 0x6021c9d4112d401988740d3a435006f30d03411694015b81968860d5005de0682388354019f5c2c0e20d50067dca822d10d4019881a08e20d500439045a218b540133872e1044350060278822d90d4018081a08e471500439ea822d10d401a19e208860d50068e06823892d40180bacf8b4435
  | 5, 3, 10 => 0x661d4822f10d401a982a08b443500681945a21835401c081a08ee285006a5d482388354019872a08b443500602eb032d11540180ab50e060d500601dc822d10d401bc81a08e25e5006f300cc41169401cdc055a585a50067f010e4e90d40180bac38e25a5006421c822d10d4018087274b44b5
  | 5, 3, 11 => 0x602d70e411c54016687208b44350074b0103411c54018081b50e20d500602ed03521c5401a0ab968860d5006f30cf94116940198962e1485e5006020ab8411c540198962e14c0d5006873eba5210d4015081968860d500602789d2f10d4018081a090071500602ac8238979401808ba08b44b5
  | 5, 3, 12 => 0x67d945a25835401938b208b4545005d61c5a2b10d4014881ae0e20d5002e14c5a218ed4010e41168962c5006f1d4822d12d401c0c040d0475500662792c410354018097328b40d500662069d160354019fb5d90860d500602af0e3890d40198872e1482c5006f330ba5220940198c04393a435
  | 5, 3, 13 => 0x602ff0e4110d40180ab274960d5006021c822d11540196c04390459500662069e2f10d40198b5d90860d5006fa068238835401bcbac0ce20d500003312c6503500180a8168860d50068170a42d12d401a3ab274860d500602af2e2d035401c0cc40d045e50061aac9d21835401507c968860d5
  | 5, 3, 14 => 0x60206823910d401809643994825006021c842d10d4018087381045a5006023a8238835401cdc050e06825c040da0962d05d8019fcc328860d50067d98b82d10d4019865208960d50040d045a2a92d4016d81a08e20d5006959482218354018081aad04715006632d034117940180bad58e20d5
  | 5, 3, 15 => 0x3e504710b835401a381a08e20d5006f21c8238835401cdcfc0d3a43500602c33e2d10d4018681a08e20d500602429d3090d40180abcb21c5a50040d0471258b1401c281a08e20d50056aad0321835400f941168960d500602d756388354018092208b41850060286ca2d0354018096439945a5
  | 5, 4, 0 => 0x602ad3c5d10d4018065204b44350060194872d12d4019fb7ae8b443500602e2cc2d10d4018081a08e245500602e2cc4110d401bcc35fa068250067ed70e5210d40186c0491045a50067d949d218354018681a08ea5a50067d70a6389694019f81a84860d5006a21c822d10d40180bac38b4435
  | 5, 4, 1 => 0x602ace02d0354019865274860d500662d10e5210d4019882ae148435004390e711405d401808b208e24b500602ae872d12d401985c299047150067e06963883540180bac3a067150060248822d0a5401cdcc40d3a435c040d7ca74b1698019f81a74860250061b01569e10d401bc92208b4435
  | 5, 4, 2 => 0x602069e308a140180ab40ce25e500662069d218094019881a1cc22850060248872d03540180ab4b1940d5006025f2441169401a987328b4435006025d0e4e9694018072a08b44b5006622c823310d401bcc055a1c5a5006ae58b85203540198b5c3948435006025d0e4ea09401bcc040d985a5
  | 5, 4, 3 => 0x60204812d10d400f94e968860d5006f331035d291401809fa74500d50070206823d8354018881a08e20d5003e53a82218354018a87208b44350040d04672f10d401c9c0439045a5006025d1741169401809f4b1045a5006021c9d3305d4010e411c4ac435006160682388354019f6a168860d5
  | 5, 4, 4 => 0x662c0822183540180b2b30b4435004ce06822f10d40180ab208ea71500601d4822d90d7530355258b4176006022a822d10d40180b9330b44350060206a4409c54019f81b28960d5006f206823a9c54018066a58b42850067ec05a21835401564e90c580d5d74b1045a1405d801808b21cb42c5
  | 5, 4, 5 => 0x601ca9d2d10d401cdc04b1945a50065b010e439694018072a750443500601d482388054018690a08b41850060206823883d40000c04390e714006021c8238939401b9cc328860d50066206ca25835401806da08b44350069606ca2183540180bb40ce25a5005aa06a62d10d40180bb40d04715
  | 5, 4, 6 => 0x60206ca218c5401808a208e20d50040d04711603540180ab4b0b44b5004d606822183540180abcb8b4285004b21c822d1594019787208b44350072701562d035401985c2d14c435006f30105411694018087208e24350067d70a62d10d4018081ae10472500439e6872d10d4019f5c290b4455
  | 5, 4, 7 => 0x602ad0e38835401809e4b13a0d500602e33c218354017681968ac4350066170a44111540180b0c38b44350066242822f10d4017599c0c860d5006820682388354014881968860150040de6822d90d4014e41168860d500602fd758710d40180b2a99047150060194823897940196c040d045b5
  | 5, 4, 8 => 0x6021cc45810d4019881ae14c7150063a06822d10d4018081a44e20d50060176aa4b1694010379a08e20150067eeb0e2d10d401cdc05d6067150066280822185d401bc90a08b44b500602d6c83883540180ab4f14c435006021c82389994018094a08b443500602ad3c218b1401a981a08b4455
  | 5, 4, 9 => 0x696068238835400ba521688624500602590e411694015696168ac0d50040dbc82218354018097395045a5004ce1c822183540198bac38b4435006760682388354019fab178b4435007021c823890d401bc87208e22850067e1c9d2185d400b854168860d5006f242823885d4018092208b4545
  | 5, 4, 10 => 0x737010e411c5401c081a08ea1750060206823983540180872b50471500602ed032d10d40180ab258b42c500662ac822f10d4019fb040c860d5006f3313c41035401988727486175006a6789d21835401a9ab208e20d500703350341169401989e208860150060287034112d401b45d290b4435
  | 5, 4, 11 => 0x6627d0e4110d401805d2c10471500662428230835747035c258b42c6006621cca1405d40198b040c860d5006020a8238835401bcab208b44b500540b4430b8354018081a08e23150067e069d2590d40186c05ea0682500602f5035d2094018087258b430500602ad033a9c540180ab50c2e0d5
  | 5, 4, 12 => 0x60170ab4b1694018070328b40d50052174a42d10d401808b274cc435006020682409c540180962e94c5a50055a78f3218354019f81ae14845500662069d2590d40196c055a780d50064f0d03411c54019fbf2e14c435006627cb85210d401989e21c50175002e956822d10d4018881a08e2285
  | 5, 4, 13 => 0x7470103411c54019881a74e20d50040d2e8238835401bcc055e1c5a500602069a3883540198872e1487150060206ca38979401a19e274860d50064e0682388a54014381a08ac0d500602ae822d0b140180ab208b44a500602ad2c2d03540180bd40d0e0d5006f3010e651694018081a04e25a5
  | 5, 4, 14 => 0x55a8d3c2183540180873050471500601d682388354018092a08b40d500601a89d218354018072a08b4385006f30d034e969401482d10c720d5006f30d034ea094019f66168860d5006021c823510d4019f87208e24350066206b8521157012c65208b42c6006a61d03411c540180ab4ba585a5
  | 5, 4, 15 => 0x64e1c822d0b1400f3411c4720d5006861c822d10d4018090a08b64350065a1cf341169401bbcfb28860d5006321c822d10d401989f208501750058e06ba2d10d4019887208e24350066b313c4110d4019866208860d50040d025a2b10d4010343968ac4b5006020682389614019cc0439045a5
  | 5, 5, 0 => 0x60210822d10d401c9c0328b40d5006a6ad0338835401acab168860d5005221cf32d10d40180bf5da064350067d74b05210d400f041168860d50060174b45810d40180a1c0d040d5006f3013e4116940180ab438e228500602eb0e2d12d401339640d040d500602fd2c872094019881a08bc2c5
  | 5, 5, 1 => 0x61e06823883540180bd40d4c8250060282822d10d401bc8721cb443500602f503410b14018f81a08e20d5006622c82388354019f96439045a5006028503410354019387208b4545006621cca5c10d4019fab1c4860d500662ad032f10d4014895c0cb40d500602872e81a094018096328b44b5
  | 5, 5, 2 => 0x6021c822f90d4019381a08e22c500662590e4116940180662d4b4435004ce1c82218a14018081a04b4435006f2ad032d12d4018081a18e20d50060206872d12d401bc81a08b64350067eed032d10d401bcc3459045a50060198872d10d40194c340d045a50067e069d2183540180a1ae1600d5
  | 5, 5, 3 => 0x601fa822d10d40180bac0ce24b5003f5f2822d10d401985d2910e43500662069d218354010e79208b44350062e06823886140180bf55a580d50040d04652183540198872e14843500602af0e38835401a1ab168860d500602ac822d90d40180b6590b44350060206ba581c540180a027486175
  | 5, 5, 4 => 0x68170a62d10d40186c040d0e715006021c822d1114018081ae90e7150067d945e2d10d40180abc0cb42c5006f206823880540180bac393a435006f21c822d15940180ab40cb44a500602f4ea4103540180ab50c5017500601bacc2d10d401925c290b40d50040d04711683540198bb40cb4435
  | 5, 5, 5 => 0x72206823883540180ab274bc435006f3013c4e8354015a81a08860d5006627cb84110d40198962e148015006020a82388a14018bc340d0471500602789d218054019081a08e20d500602ac823880540103411c4bc565004b1945a2b035401cdd4c0d047150060248822d0b575d0341168862c6
  | 5, 5, 6 => 0x6621cb8411c54015ca440c860d5006029a822d10d40198ab4b0b40d50066206cc2183540180b050cb40d50059a0682388354018081a08e40d50060206b7411c5401808b208c44350060278cc2d10d400ba52168863f50052206711403540180ab4fa784350060194962d0b14019865208bc435
  | 5, 5, 7 => 0x6021a822d10d401037b208e20d50067ec09d218354019f6616886285006ab0103411c5401989e2e948435005d606712b0354019a81a08e25e5005ea06f341035400f941178b443500602aa822d10d4018090a74c20d5006621c823310d401bc65208b44b5006027c823a9694018081b1d04715
  | 5, 5, 8 => 0x62e1c822d0b1401569e4c8860d5006020682389794018096328b40d50060206ca3390d401808d208e20d50000301579716900180bacba1c5a5006d27882218354016987208b44350067ed6ca21835401808721cb42c500602ac823882540198bab28860d50067f30b85310d401bcc0439045a5
  | 5, 5, 9 => 0x60250962d03540180bf40d0243500602fd034392d4018092489045a5006025d2c6516940180abcb0b40d5006ba0682388354018081a10e20d500662c09d218354019fa1c0d040d500602488238969401b35c290b4435006f2ad3c218354019fab2e0e20d5006ce1c822d10d4019896329480d5
  | 5, 5, 10 => 0x602ad032d90d401809740d0e5a500601de82388354019f5c2993a435006628703410354019f5d2c0b4435006021c82339694010e411c4ac0d50071a068238835401808737d045a50068e590e4116940198b5b28860d500602c1569603540180b5d94b4435005d5f25a21835401988b208cc0d5
  | 5, 5, 11 => 0x60190c45310d401489e168860d500602dd03411c540000de4390471400491045a2b10d401988b208e2285007030d0341169401bc8b208b45450067e06812d10d4019f81a1cb44b50040d045a21895401a881a08e20d500602eb0338835401a6ab168860d50066b312c5c291401a3bb40cb4435
  | 5, 5, 12 => 0x6028b3e4116940180ab40ce20150060206b5531c5401ab65208860d500602ed033885d40186c03a904715006a658ba5216940180752e9047150040d1c8a38835401bccb439045a50062e0682388b140198b7cb1700d5007020682389794016287208b44350066170a64e90d4018081a990e715
  | 5, 5, 13 => 0x6d1d4823883540180ab4f21c4350052206ba2d10d401a3ab4b0b40d50060279036610d40186ab4b0b40d50066206ca2f10d4018092439045a5006b1945a21835400f366208b443500602069e2d12d4019fcb2e9485a50066206812d10d40196c0331045a50066206872d12d40180bab94b4435
  | 5, 5, 14 => 0x6f206ca2d12d40180b8c38b4435006021c823a96940180ba40cb44b500602590e4ea09401c0bac0ce20d5006f206ca4112d40180b8c390443500601d4873883540103411d4e25650060248822d1394018087208e20d50067eb25a218354018a81a08e20d5006a61c822d12d4018081a08e2675
  | 5, 5, 15 => 0xc040d7ea44b1698018081a7102435004f104432103540116411c4580d500602fd2c650354010341168a20d50040de6ba411c54018092208b443500685945a218354018065208b643500685948221835401bcc05fa1c82500602fd0d4110d4013381a088601500602ab032d10d40180964393a5a5
  | 5, 6, 0 => 0x60218822d10d4018087208e2395006021c822d10540116411c450185006fa06872d12d401809240d04715006020682388294018081a08ee7550066280820b8354018081a08e42850060206823881d400f9411c4860d500602c8cc2d10d40180ab40ce209500602ad3c16035401869e208b44b5
  | 5, 6, 1 => 0x6021cd32d10d40180872910e7150068e870341035401c087208e20d5007120682388354018081a85042c5006df01562d10d4010379a1ce20d5006a606823892d4019f81a08e25e500602f50e4116940186a1c0d040d5006021c823710d40180a5a08e20d5006630d3c4110d401989e2e904435
  | 5, 6, 2 => 0x66170a4438b14019896329040d5004b1045a1d835401c081a08bc4350060279054110d40180ab4b13a0d5006f3310e4116940180b8d58860d500602c8a6411c54018081a08ea7150067d70a52d10d401bacc2e14843500602e50e2d10d401b6c0330b44350065e0682388354018075330b4435
  | 5, 6, 3 => 0x61a06872d12d401489e40c860d500602570e41169401985c2950443500662788721835401bd81a08b4455006021c852d10d4018072a08e24350058e58b82d035401b6cc2e94843500601d8822d10d4018087274cc435006621cca218354019881a08e25e50066258ca2d0354018481a08e20d5
  | 5, 6, 4 => 0x6f2f5034103540180a2c39045a5006ae06ca218354018096330b44350060188a6411c540180bb458b44350067eac5a218054018096c0d045a50067eeb03388354019f81a74960d5000030156871c5001807529904715002f1485a21835401a381a04b44350068e06872d12d4018075208e22c5
  | 5, 6, 5 => 0x696069d21835401cdc055a784350052206a62d10d40198872e1484b5006961cb85210d4018081a58b43250060258d46503540180bd559040d50055a1cf32d10d40100411c4500d50040de6cc2d10d401cdc0491045a5006b206ca2183540196c055a1c5a50065b010366169401808732960435
  | 5, 6, 6 => 0x6021c822d1354018081a78cc17500602ad43388354019881a1ccc175006a6ac9d21835401c081a08ea715004cd74a44110d401a187274b4435006022c9d33035401bcc5c85045a50060206813885d40180b6558b443500662eb03388354019881a74960d5006861c9d4110d40103411c47c0d5
  | 5, 6, 7 => 0x67eac5a21825401869e40d044b50055a8d0e2d10d401a665168860d5004cd04431c8354018096395045a500602069d218c54019f87208e20d5006627c82218354010379a99047150060222823883540180bf49104435006021c822d1314000099c3904434006f30d7581969401aa66208b4435
  | 5, 6, 8 => 0x30105411c5001989e208862c5006aa06ba411c54018081a650443500602068239115401809e208b4455006621c82388354019481a08b42d500602fd0e41105400f95c208e20d5006028b03411c54019e81a04b44350060174b04e90d40103411ecee0d5006da905a218354014875168860d5
  | 5, 6, 9 => 0x61a58ca2d0354019f81ae14a4350066248822d10d4010579a08b4435003cdd482388354013699c0d044350065b0105411694019881a08bc435006f30d0e411694018081a08e22a500686ac9d218354018087208b243500602f50e81a09401a981a08e20d50067e590365035401989e29904435
  | 5, 6, 10 => 0x601d0822d10d401989640d940d50065a91032d035401809f21cb4435004ce1cf34110d4018090a08e2295006f198822d10d401ac81a08e20d50068e068238979401bede40d047150068e58ca2d03540180872c1047150062242822d10d401ab81a08e20d50061a06823897940000a440ce20d4
  | 5, 6, 11 => 0x6021c87411c54018675208b44b500602e2dc2183540000cfb30b443400602b29d21835401a081a1cb44b50060282822d0354019881ae14a43500602ac822e90d4019f81a08ea7150040d0e5a258b14018098491045a5004ce570341035400ef411c42e0d5006f206822d12d4010346968860d5
  | 5, 6, 12 => 0x602809d0b835401a181a08e20d50061aeb03388354019f622c0860d50060206822d129401808fa08e20d500601da823883540198c04b1940d500602ad432183540103449c4500d5006f1f2822d12d4018c81a08e20d50070206823a90d4018081b114c715004b170a421035401808721ce25a5
  | 5, 6, 13 => 0x703313c41035401808b204b443500662cab85210d401808b21cb44b5006621cca218a14018087208c4435006621c9d1405d4018090a08c25e500602f55681835401bcc340d04715006f206ba411c54019f8b274860d50060206bf411c54018081a08e25b50068eeb03388354019881a08ea715
  | 5, 6, 14 => 0x4390e5a2b10d401bcc04393a8250040d047c38835401988b274860d5006632d3c41035401aa81b30b4435006df00ca2d10d4014881bcce20d5006630d2c5c291401989743970a450066258ba5c2914013381ae9484350061b013c4e90d401809e2e93a4350061b0156411c540180ab2e904715
  | 5, 6, 15 => 0x5aa068238835401a387208e20d50061a1c823883540180ab21ce20d50067eb05a2183540180872d1604350040d045b2b10d40180b6320b44350069a06ca218354018081a74e25e5c0459a0822d10d801bc81a1ce20d50066206823390d401b7c055cb443500602ac5a21871401bcc04393a5a5
  | 5, 7, 0 => 0x40d04712f0b14018096350b40d5006022282388a140196c0439945a50040d04712b005401034116886405006024282388b1401cdc05ea068250060206823882d4015c99c0c860d50067d945a218054010379208e20d50060206b1411c5401809e40d044550040dee823883540198972e148435
  | 5, 7, 1 => 0x602d8ca2d10d4019865208860150065b01578716940180bb5d606715006020682388d9401808731148715006f2fd034112d7010366a58b42860067e1c8a2d10d401a1cfb28860d500602ac9d218054018081a08ec0d50062e1c822d1394010e79b28b4435006627c82218a14018090c5904715
  | 5, 7, 2 => 0x6f21c822d1514019890a08e21750063606823885d401bccc329040d5006f2ad0e2d10d401808721cb44350060206ca3383540180ab4f09643500602c12c2d0354018075208da0d5006f206822d155401bc81b30b44350055e1cf32d10d4019f872e13a435006f301564e8354019872ae148435
  | 5, 7, 3 => 0x6021d03439c5401808b208e25e5006021cc86210d40180bac38e243500602ad3c38835400f941168860150060254822d10d401c281a08ea715006021c822d141401a1cc328860d50060206822d90d40180ab40cba4350066206823a90d4019887208e228500653010e4116940180b655cb4435
  | 5, 7, 4 => 0x55e8d0e2d10d401809245d045a50071e06823883540000c040d04724006f206a6411c54018075208b44550066194871405d40180ab50d700d5006f20682388b1401c081ae104755005d6067116035401a381a08ea7150067d88a62d10d4018081a08f67550061a06823a9c540198872e13a435
  | 5, 7, 5 => 0x65b013e411694019fab1c4500d500602ac9d2182540198962e1482c50060278a64e90d401809f278b443500602aca6411c54014887208b443500602068238805401809e274862c500541705a2183540180ab208e22c500522425a218354018081a08e2125006021c8c2d10d401a681a08e20d5
  | 5, 7, 6 => 0x602489d2d10d401569e158860d5004f2668221835401809227504435005a60682388354018081b090471500602ac962d12d4013e79a08b4435004ae06f7411694012441168ac0d5006d2ac5a2183540186c055a0671500558b4431203540198962e14ca4500602ad035d1c5401a4c040d04715
  | 5, 7, 7 => 0x602eb2c871694010379a08b445500439e8822d10d701035daa92c5a6006f20a822d10d4010e79a08e25a500602af2e52169401bcc0395045a500439047116035401bc75208e20d5006021c82389854018081a08e20c5006530103411c5401808732988435004ae06822d12d4018088208b4435
  | 5, 7, 8 => 0x61a42822d12d401989f4f104435006622c9d218a140180aba08b44b50060206823882540103411c4aa0d5007020682388054018281a08b64350067e06ca218054010e411c450185006021482388354019acc32904435006cdca822d10d4019fb8b28860d5006020682388754013381ae904435
  | 5, 7, 9 => 0x63970a42d10d401809ea08b64350060248822d035401cfc040d047150060248822d1554019687208b456500602ad0e2d0b140198b8b28860d500686c05a21835401c35d290b443500686c082218354010e41168864250055a905a2183540180ab4b0bc5a500602069b2d10d40195c040d045a5
  | 5, 7, 10 => 0x6362c822d10d75d034b16850176006f33103650354018281a08e2015006f21ca4411c5401809c208e20d500602ad3c2183540180b24390471500602a8822d10d4019881b2886015004ce068721835401ac5c298b4435004395e822d10d4018081a08e21650058a06823883540180bf4390e435
  | 5, 7, 11 => 0x602ed0e2d10d4019f8721cb4435006024882388b1401cdc040d0e715006df0103411c540103411d4e22c500601945a218714019ac040d0471500602069d3390d401c0cd2e148825006020682388694013c79a74860d50060206823f9c54015679a08e20d50048504711485d40196c04f13a0d5
  | 5, 7, 12 => 0x66258ca0b8354018066320b4435c0459045a1b8a1801c0c0439045a5c040d70ab4b169801806e330b44350067e06822d90d4014a81968860d5c049194822d10d801808f208b44350068570a62d10d401808731104715006022c82331794019881a08bc4b5006db010e411c540180873a904715
  | 5, 7, 13 => 0x439e6822d10d4018072a08e20d50065b010e411694018081a08d24350055a8c82388354019fab2e8b4435006021c9e2d10d40180ab40d4c715005221d032d10d40180ac274860d500602870341179401988721cb443500602ad03388b140186ab208b44b500602ae8738835401036523c860d5
  | 5, 7, 14 => 0x439045a218fd4018081b2174715006021c8233185401bc87328b443500602e90e2d10d40180a4438b44350043a06f3411c540180872b1045a50060258cc2d0354018096439047150066190ba5210d4019f81a08e201500602f5034112d40180b2558e20d50066206822d90d4014281a08e20d5
  | 5, 7, 15 => 0x61a06822d0b540198962e9480d5006621cb85310d400f341168863a500602ad052d10d401809ea08b4435006f2af0e2d10d40180bad0e060d5006db01563883540180ab3a8e20d5006620682388054018081a08e2065004ce06a64110d40180872751443500602d903411c540180bb40ce2435
  | 5, 8, 0 => 0x60188a64e90d4017387208b4435006f2069d4112d40180abcb9045a5006018aa4411c54019381a1cb42c500602068538835400ba52168863b500662790e4110d40180bf491040d500602af032d12d401808da08b44350060252b85210d4019881a74bc4350051a1c822d10d4019acc40d94435
  | 5, 8, 1 => 0x70e06822d12d4010347a08e20d5004ce58b8520354018065258b44b500602ad2c38835401b465168860d500328b4431203540180aa40cb4435006da6682218354013375208860d5006d194822183540182c040d047150060242822d1154017a81a08ac0d500003310e6510d001bc81a74b44b5
  | 5, 8, 2 => 0x601ce822d10d4018068a08b44350073700ea411c540180bb4b2065a500662808221835401809f208e25e500558b4431f835401bc9f208b44350067ead3c21835401c0cd40d70a45006025b05411694018092c91045a50066278821603540180ab439487150055a06f3388354013e99208b4435
  | 5, 8, 3 => 0x69198822d10d4019f87274860d50069970a62d10d4018084a08b44350050a068221835401bc90a08e20d50068e1c872d10d4018081b71984350040d047b3a85d4010341168863c50066248822d0354015c81968860d50061a1c872d10d401bcc0540b40d5005720682218354016381a08e20d5
  | 5, 8, 4 => 0x68e06822d90d4018087204b4435006021c872d12d4019fab298b44350061aad032d12d401cda440cb44350065a6703410354018081b69040d5005fa1cf34110d400bf53208b4435006622c822f10d400f9411c4500d5006f21c823896940198ab4f0860d50040dee872d10d40196c05fa1c825
  | 5, 8, 5 => 0x6021c873885d40180ab208b445500003313e4110d0019acc40d0471500602f503410354014865168860d50060258ca2f169401868b208b4295006025082388354019f5d290e25a5004ce1ca44110d40156a340ce20d5006f206822d1154018091208b418500601988238969401809f4f13a435
  | 5, 8, 6 => 0x73606f3411c5401985d291047150067d72a42d10d7010365258b42c60070206823a8354014899c0c860d50067f2d0e4116970103411b0501760060278872d0b140198bb2e148435006ba58ca2d035401bc8b208b44b5006020695411694018087328b42c5006a6590e411694019887274860d5
  | 5, 8, 7 => 0x6ae069d21835401809221d045a500602069c2d10d40000cc43904714006934703411c540198963285017500703310e41169401a3962e14c5a5006ae1cb85210d4018081a7104435006a6ed032d10d40180a1c0d047550068e0682388054019f81b055a0d50061a58b85316940180abc38b42c5
  | 5, 8, 8 => 0x40d5682388354013c99274860d5006632d0e4116940180b8b50860d5006621c823090d401bec0439045a50066172a44110d400cc41168ac435006020aa4411c5401ac81a74860d500491045a218b5401bcc05d61c5a5006027b034110d40180ab43994435006021cb04e90d40180bb40d70715
  | 5, 8, 9 => 0x702f5034103540180abcba065a50060206c5521c54019881a08ce0d500602430e411c54014881a90e20d50060206b9411c54019f66328b44350060206813890d4018081a08e21c500737313c4110d4018073208b4435006024e822d10d401bc9e274860d5006f2ac823883540180bac0ce25e5
  | 5, 8, 10 => 0x61a0682389594017081a08860d50040d7482389594018090a08e24e5006027c822d0b14019f652c0860d50068a1c822d10d401bc87208b44e50066198ca4110d400fc41168964350067d94ba2d10d401a9ab4b0b40d5000033f56388350018665208b44b5003c5045a21835400ca4110c840d5
  | 5, 8, 11 => 0x60246822d10d401bc87208b4435006630cca4110d4018692208b40d50066194ba4110d40186c05593a43500602acba4e90d40180be40d04715004ca1c822d10d4019a81a08b44b50062e06872d0b14019f66290b44350060198b42d10d4017081968860d5006625cb8520354019fcb558b40d5
  | 5, 8, 12 => 0x67ee303218354018081a08ba435006821c872d10d4019487208b42c50068ead3c218354019f9643970a450067d74a42d10d40180ab4f8b44350061aad3c218354018066208b443500601c2822d0354010e43968862c5006c5945a21835401bec040d04715006021c82389794010e61a08b4435
  | 5, 8, 13 => 0x602ad0e411c54018081b3104715d4cb148822d0b18018089208e20d5006028b4381a09401809640d025a500602ad3c25835400f95d208b443500602068733969401a481b30b4435006f21d03411c54018082b28b44350040d0e712b0354018082b29044350069a06b85310d4019f9640d3a0d5
  | 5, 8, 14 => 0x6a687034103540180ab40cb44550060206823190d40180b2ad4b44350066259034e8354019481a08b4555006025d0e4396940198a1ae1480d500662e303218354019881a08ea0d50052206ca21835401989643970a4500602ad0e38969401986521c860d50060206cc38969401809e4393a435
  | 5, 8, 15 => 0x69206a6411c5401808b208b6435004ed045a218354019881ae9487150060206a14112d4019f81ae548435006f3010e411c5400b852168862550060244822d0b140186c040d047150060206ba411c5401809e40d0e2c500439045a2b0b1401cdc040d027150070b0103411c540180bac38e20d5
  | 5, 9, 0 => 0x6d2068238835401985c2910e4b5006520682388b140103411c4480d5006f330b8532094019e81a08b443500602789d16035401809240d0e5a5004ce42822183540180bac90b44350060206ae411c54013a41168860d5006873eb85310d4019f87274862850067ef50341035400f943968860d5
  | 5, 9, 1 => 0x60244822d1514018092275040d500439e6822d12d401a981a04b443500662429d2185d401a981a1cb44b500602d73c5310d4015687168ac43500328b4431f83540180a0274860d50066206b95210d4019f81a28e20d50040d985a2b10d4013387208b44350070206822d12d401985c29102435
  | 5, 9, 2 => 0x6020e82388354019f62a90b4435004f104431d83540180ab50c500d50070206823a8a14018087208e20050060206873a9694018081ae10271500601d4823892d4017abbc0d040d500602489d2d0354019f81b3194435006621c9d218a1401bcab40ce20d50060206873883540198bd40d040d5
  | 5, 9, 3 => 0x66206cc6510d4018072a1cb4435007030d03411c540103411c4ac2c50070206ba411c5401502d10c500d50067e06ca5d10d400fc41168860d50067d94a62d10d4018681b28b44b50070b8103411c54018681b29044b50040d944321035401989e328860d5006020682388c94014881bdcb4435
  | 5, 9, 4 => 0x602aca64e90d4018080a08b44350060194822d115401807521cb42c5006ba58822d035401bcbf4390443500602ac9d218b14018082a08b64350069a069d218354018d87208b4435006021c822d0b140180bac0cea715006020a82389694014881968964350040d4c82389594018081a08e2235
  | 5, 9, 5 => 0x55a668221835401b181b28860d50052206712d035401569e10c580d5006630d036510d4019881b29744350067efcba5210d4014881a08e20d5006622c9d14035401037bbcd0471500602fccc4110d40180b62e9047150066194a64110d4018081a30e20d5006619482218b1400b852168a20d5
  | 5, 9, 6 => 0x65b010e4e9694018087274c2435007377903411c54018082a08e2015c0485045a1b85d80196c04393a8250070206873883540180ab438b44350040de6823892d4018098c91045a50060258b8529694018081b30b44350060206a4411c94018081b150471500662069e1405d401bcc05da065a5
  | 5, 9, 7 => 0x6ab5303411c5401cdcc4b170a4500602ad0e819c5401cdc04f13a4350067e1c8e2d10d401cdc055904715006021c82381694019f66208b44350060206b4531c54010541168ac4350067d70a4389794010e79a74b4435003a904712b035400f953208b4435006627c822f10d4010e79a7504435
  | 5, 9, 8 => 0x6a658ca2d035401809e274860250066198822d10d4018187208b44350060198962d10d40198b44b1480d50060206a6411c54018092208e243500602ad2c2d0054018081a08e22c50066278822590d4018087224b443500602f103411c540180b22d0e20d500602069d33835401b7c04b9045a5
  | 5, 9, 9 => 0x67d88a4388354015b9e168860d50068ef50341035401bccc40d70a65004ce1d034110d401c0cc329040d50061af503410354018096ae1485a50067e06ba411c540103411c4840d50062e42822d061401989e208e20d50067f2cca2d0354012b87208b4435006a60682389794013b81a08860d5
  | 5, 9, 10 => 0x40db05a218354018082a08b44350062f0d2141169401cec040d04715006027cca2d10d4018075208e20d500602ad439e03540180b6330b4435006632cca410354015679a74860d5004edf2822183540196c05593a0d50040d5e8238835401bcc34f1045a50060206823916d401036510c7e0d5
  | 5, 9, 11 => 0x6021cc44e90d401c081a99047150067e0687388354019f81b294c43500602ad2c2d02540180bf439042c500662eb032f10d401c081a08e22c500602670e4110d40180abcf8b4435006a6eb0338835400007ca08e20d4006630d03411c54012e873cd045a50066206ba411c54018087251045a5
  | 5, 9, 12 => 0x602af0e389694019881b28862c50060206ca2d1154014981968860d50060206ca411154019fb2328860d50060242822f90d40180ab28450175006025924411694018087328e25a5006020b03411c540180a1c0d0401500522065a21835401967ca08b40d500602ed03388354018987208b4435
  | 5, 9, 13 => 0x193c5c39045a50055a67032183540180bf55a1c43500602fd036610d4019881a1ce20d50066206ca5310d40180ab320e20d5006f2eb032d12d40156a3274860d5
  | 6, 0, 0 => 0x6023e822d10c1ac00cc60206822f10d8018076a08b44306b0032d0379a08b40d60040d125a218a01ac00c9e021c822d10d8018c81a08b44306b003538081a08e20d60060206c45316886c00cc40d0471218358019cc040d045a06b0030103411c4bc176006021c874116886c00c04b1945a0b8358018081a08b4290c3000010379a08e20d5
  | 6, 0, 1 => 0x60190ba5216886c00cfc0d94b8218358018066a08b443143003798681a08b443600602fd2c81a081ac00de40d74822d10d8018081afd045a21b00301034116cb443600439e6a44116886c00d1dd6065a218358018081a08f67106b003270341168580d60068606822d10c1ac00c35d6065a2183580196c043948822d300206823010c500d6
  | 6, 0, 2 => 0x602cb035c16886c00c05d606710b8358010365198861706b002910379968860d6000030d034116896a00de60206822d12db011665208b4431438039b8090a08b4176006028703410a02ec000066278822183540180ab40ce22806b0030d80ab208b4436d4c0d54822d10c2ee00c055974822d10d80180bac0cb44b06b00381035c208e20d6
  | 6, 0, 3 => 0x602ac872d10c1ac00c05fa42822185d8018081a74bc5a21b0033f035c290860d600602069d4117886c00de40d0e5a21835801809631170a406b00327808b208b40d60060258ba521681ac00c043970a62d10d8018081a08b64300b0033f2c81a08b40d60064e06822d1501ac00c040d04712d0058019881b29704306b0033f7e5c290860d6
  | 6, 0, 4 => 0x3010e6516886a00cc40d70a4218358018087208b44b06b003010358a08b4436006a6fd034110c1ac00c040d045f21835801989640d045a06b00206f741168860d6004ce0682218a01ac00c0439045a2184d8016a81a08b44306b003470e41168860d600602790e4116886c00c05fa1c82218a18018687208b44306b003013e9e40d04436
  | 6, 0, 5 => 0x6021c823885c1ac00e6e020682388a18018090c59045a21b00206822f168862c60000301578716886a00c0445045a218a18018081a08e21b0bb003012153208b44360040d045a2b10c02c00c0485045a218b1801808c208b44306b0033f0360a90860d6c048570a74116886e00c040d045a2182d8019881a7486280bb00206f241168860d6
  | 6, 0, 6 => 0x60176aa4116886c00c0501045a218358013c9940d044306b0030103411685818600602fd16410a01ac00d4ae14c822d10d80180bb5d6065a21b003010341168880d60060278822d0b01ac00c040d045a218d98018087311485a21b0024282388a02e0d600602eb034e90c1ac00de40d045a2b035801985c2d1044306b0033f0e4116886286
  | 6, 0, 7 => 0x40d04713305c1ac00c043a06872d10d801808b208bc5a21b00206872d1585017600602ad3c2d10c1ac00c055a788221835801a381a08e24306b00300d041168860d60061a06823890c1ac00cc439045a218a1801985c2912c4306b003793c81a08860d60066242822d10c2ec00c0491045a2185d8019f81ae1047106b0031b034116886176
  | 6, 0, 8 => 0x6021c9d2d10c1ac00d340d045a218358018081a08b42c14b60206822d0dc5017700003013e4116886a00e3c0d045a218358018087275044306b003790353208b44360066206823310c1ac00de40d045a218b18019881ae1047106b0030103411c4960d6006020682331782ec00bac0cb443160358018098485045a0bb0030d8081a08b42c6
  | 6, 0, 9 => 0x6f30103411681ac00c3602ad032d10d80180ab40d745a21b003498081a08b443600602d9035216886c00cfd58b4431403580180bb2e1485a21b0030175871685017600602aca64116886c00c040d045a2180580180ab208b443163003798681ae1045a60073301034396850c00c040d90ba5210d8018081a08b443093003017a81a91040d6
  | 6, 0, 10 => 0x602eb162d10c1ac00006021c82389694018b81a08b42c06b003012c6516850176004f13a431405c1ad808b2e154822d10dc016981a08b44306b002ac82388a02e0d60060206872d0b01ac00c5e021c822d10d8018081b09045a21b003010e4116886306006022e822d10c1ac00c040d04753885d801988b208b42806b00300ba52208e25a6
  | 6, 0, 11 => 0x68e5903411681ac00c34b206822d0358018081b055a8206b00379807ca08b40d600439045a218b01ac00de3a9045a218358018087208c25a21b00242f341168860d60060172a44116886c00c040d045a2a0a58018081a08b443063000018081a08b4455d1c0d70822d10c58e00c04b206b85316980196c0485045a06b003298081a08b4436
  | 6, 0, 12 => 0x6022c874116850c0000439045a2b10d4018081a08b44304b00206822d154860d600439045a218a030c00c0429045a21835800ba52208b45621b00301034119cb40d60060206a7411c41ac00c040d045a21875801a05c290b44306b00300b855a08b44360060206872d0a02ec00c5c0d045a14061801809e43a068221b0039b809e208b4436
  | 6, 0, 13 => 0x6f32d03411681ac0000602ac82388354019f5c290b44b06b00301034116886166d4c0d48962d0a02ee00c04f20682160358016281a08b44306b003010e41168861960073f01034116886c00c04b970a42d03580000de40d047106a803178681a08b4286006022c822d10c36c00c04ba1c822d0358018066329045a21b0030175819c450176
  | 6, 0, 14 => 0x485045a218a42ec00c040d045f218a180103411c4862c06b0032d80ab208b40d60060a06822d10c02c00de43948822d10d8018081b29144306b00300ca58208860d60040d045a2712c50c00c04e1045a2183580186c0329045a21b003016487208b443600003312c5c2901aa00c032974822d10d801a981ae14c5a21b00001809e274860d5
  | 6, 0, 15 => 0x68e06b8411c41ac00dbe0206822d10d8019fcc2e1484306b00301569e40c860d60061a06b8411c41ac00cd60206822d10d8018081a08b4430d3003010e41168861560066170a44112c1ac00d2ae14882218358018087208b44b14300300ba5a290b44360060198a44116886c00c040d047f2d10d801809240d045a06b002acf341168860d6
  | 6, 1, 0 => 0x60259034ea081ac00c04b21cb85216980180bf40d044300b003017181a08860d60060194872d10c1ac00c04b21cb8522098018087311045a21b00300ba52208b44360060249164116886c00db6021c822d10d80180873a9045a21b0030175872e0b4436006a606822d12c1ac00c0491045a218b1801cdc040d0e5a21b003278081a1cb4176
  | 6, 1, 1 => 0x55a8c822d10c1ac00c055a06a62d10d80103411ece21706b003015681968862c6006022c823890c1ac00c055d0e5a21835801805da99045a21b00331034117886176006f3017e81a081ac00006021c822d10d401868b208b42806b0035303411c42e0d60060259034e9681ac00c050d70a42d03580180b8c0cb44306b0030103411d4b40d6
  | 6, 1, 2 => 0x3010e81a08e2a00c03a9045a1603580180b2558b44306b0033eb852274860d600602fd034110c18c00ab40ce2280b835801805c2d13a4306b003010351208e20d6006022f0e4116850c00c340d045a1485d8018081ae948712d300300e541168860d60061b010352208e2c00c0439045a2180d8018081ae9488238b003010341168a82c6
  | 6, 1, 3 => 0x6020682388e41ac00c04853a822185d8018081a08b44106b003017e81a1c501760060176a44b16850c00c040d72a42d10d80196c043a06822d300300b852204b44360060206823892c50c0090a08b4560b8358018081ae5488221b00300b85221cb44b6006f300b853208b4c00c04b21c822d10d801bc81a08b44b0bb0033f034116886016
  | 6, 1, 4 => 0x602acea2d10c1ac00cc40d045a218058018081a08b443033003016c81a08b44360066170a44e90c1ac00c040d4887388358018064311484306b0039b809e40d04436006021c9d2d10c50c00c040d90ba2d10d80180bd40d045a06b0030103411b8860d600602429d2d10c2ec00c04393a82218a18018064299045a21b0021d0379a08b4436
  | 6, 1, 5 => 0x6021cf34116886c00c05d62c5a218a18018087a08b44306b003010366329044360060206872d0b050c00c04f1945a21835801035d290b45621b003799881a08b40d6006a6069d2d10c1ac00c055a58b8520358018081a29047106b003998090a08b40d6006028703411c41ac00d4c0d3a8221835801a9872e1485a21b0036d80ab168860d6
  | 6, 1, 6 => 0x7360682388a02ec00c03294c822d10d801808b275042806b0033f035c290960d60060194822d10c58c00c040d0471088358010341184bc4314300300c552208b4436006021ca44116858c00c04ae06822d0358018093208b44306b003012c8b208b40d60060206852d10c1ac00c040d98ca2d10d8018081a74cc4306b003011681a1cb4286
  | 6, 1, 7 => 0x6021cb8411c486c00c040d3c5a1405d80103411c4ac2806b0030103652c0860d600602ad2c2d10c1ac00c0485045a0c0358019881a1cb4280bb0030d8081b28b44360060206ca5d16886c00c04593a5a140358019f65168862806b003058081a08b44360061b01036520886c00c040d94ba4110d8018081ad9047106b0000180ab40ce20d5
  | 6, 1, 8 => 0x686069d4110c1ac00c05f974a44110d8019865208862806b00373985c290860d60066206b85212c1ac00d2c0d70a42183580180ab439485a21b00301564e90c500d60060206cc5216886c00c040d04663090d8015681bccb44306b00206b8411c4580d60040d1e822d10c1ac00cb602ad032d0358018090a08b41706b003010353a08e2286
  | 6, 1, 9 => 0x3e5045a218a01ac00c04f1045a2590d8018081a08b44c06b003792141168860d60000267034110c1aa00c05d2065a1405d801cdc04b170a42d300301035d290b443600003017e8720886a00c040d045a268358016381a08b44306b001a0822d10c2e0d60073700ea4116886c00c04ba1c822d0a1801a181a74b44306b003013e41178b4436
  | 6, 1, 10 => 0x602c8a4411c41ac000067e1c822d10d4019acc40d045a21b00001cdc040d047150060250822d10c1ac00ab51a065a21835b012165208b4430bb803012290a08b44360067d74a44116886c00c04391c822d10d8018081a99488238b00300ba5a208b443600602d12c521681ac00c040d4882388b1801805c29104712f300301035c29086316
  | 6, 1, 11 => 0x6a60682388a02ec005f29d045a21835801a381a08b44300b00301034116c861760073606f34116886c00cc2e948822d10d801809643970822d3003798081ae14c5a60060174a44b16886c00e6e5b01034116980180a1c0d044306b0030103411c4500d60062e1c822d10c2ec00c05fa068220835801808721cb4430bb003013c411c4b40d6
  | 6, 1, 12 => 0x60206b0411c41ac00c0395045a218a18018062291047106b0030d8081a08e25a6006020aa44116886c00c040d7482389698018075291047106b003017681ae0b4436003cd94822d10c1ac00c04590471218a180000cc439045a21a80349a381a08b4436006f30d03411681ac00cb60194822d0358010341168a8290bb003010341164860d6
  | 6, 1, 13 => 0x602cab85316886c00c040d9482218b18018081b15485a21b003012187208b44360052206a42d10c1ac00c040d72822d10d80180b62e9485a21b003010341168861c60060206872d12c86c00c040d04710b8058013c41168ac4306b003795641168860d6004ce06f34110c1ac00c05d6065e2d10d8010355a08b44306b003013c81b28860d6
  | 6, 1, 14 => 0x602c8ca4110c1ac00c055a58b82d0358018681a08b45621b00206ba41168ac4360060242822d13886c00c9e02068238835801a9872e1045a21b0038103411c4500d6006020687389681ac00c040d94a62d10d8019f81b28862806b003017e90a082e0d6000033f562d10c1aa00c040d945a218b18018081a1d047106b00301036529904436
  | 6, 1, 15 => 0x60206822d13830c00c04b22c822d0a1801bec040d045a21b0021c822d12c50176006021c822f16886c00c05fa06ba5210d8018090a08b42c06b00331036510c500d60060206823110c1ac00cc40d3a280b83580198872e148280bb003017c81a08b44360040de6a4411c41ac00c040d045a168b180180b2328b44306b00301214116886106
  | 6, 2, 0 => 0x6f301034e9681ac00c04f206822590d801809e208b44306b00206872d158860d60060194c44110c1ac00db601945a218358018075328b44306b003798081a75040d6006f3010e5c290b4c00db60194822183580180702e1485a06b00300ea65208860d600602069d2d10c02d8081afd48822d10dc018081a75044300b00301218b208b40d6
  | 6, 2, 1 => 0x61974a44116886c00c04f206823883580180ab4f0861706b60258b852208b42c70060206b45810c1ac00c0485045a2a0358019f81ae9485a21b003015687208b44360066242822d05c1ac00c0491045a0b8358018081b31045a21b0030d0352208b44b60060206b8521c4bcc00c0449045a21835801989e291044306b003790e81a08b4436
  | 6, 2, 2 => 0x60206ae4116886c00cfe0174a42d10d80103411c496280bb0032d8081b29040d60060206823897886c00c04b1945a21835801a481a99045a21b00331035d290b44360060287035c2081ac00de6021c822d10d80186c040d045a21b00301035d208b44360073701034096886c00c05d61c5a21835801a35d291045a21b0030103411c4260d6
  | 6, 2, 3 => 0x6d206822d10c1ac00ca40d045a218b18018087329485a21b00206822d10c480d60062e06822d1381ac00c040d4c82389698010379b28b44306b0033f03411c4500d6006021c822d10c6ac00c0559045a1603580000c0439045a25a8030103411c4b42c60040de6ca4110c1ac00cb60206ca2d0358018081b28c24306b003779f5c290860d6
  | 6, 2, 4 => 0x60206b84096886c00c03a9045a2590d801bc81a08b45406b00301035c21cb44b6006022c822d10c02c00c055990a42183580180abc39485a21b003795681968860d60060206872d10c1ac00c04850e822d05d80198c02e9488221b002790341158860d60067e06b84e90c1ac00c040d88a4388358019f81a28b44306b00301034b208b44b6
  | 6, 2, 5 => 0x60206c86210c1ac00c05d60671218358018081a08b443193003010341168a00d60060258b85216896c0081a74cc430b8358010e79a08b4430bb003010741168860d60072700b8521681ac00de6022c822d0358018087208b4430030032d8087208b4176006620682388a01ac00e6e0242822d10d80194c040d045a06b003010e41168861b6
  | 6, 2, 6 => 0x602590341178b4c00c04590e5a1405d801037bbcd045a21b00300ba52274b443600602d8ba4116886c000060206823892d401805d2913a8221b00174a7411688628600602068c2d10c1ac0081a99045a2b10d8018081a08b44311b00300ea411c4b40d60040d045a2b10c58c00d4cb148822d035801bcc340d045a14300331035c274860d6
  | 6, 2, 7 => 0x40de6822d12c86c00c04f948822d10d8018bc040d047106b0030103411c4600d600003010e4e96886a00c02e14e962d0a180180bf4f1044306b0032d8081a08b44b60060206c54116886c00c043a06822d0b180000c04393a8221a802ac9d218a02e0d600602d6b8411c41ad8081af948962d05dc014881a08b44306b003016f872e0b4436
  | 6, 2, 8 => 0x6021cbb4116886c00c040d68a62d10d8018081a08e26106b0033eb852178b44360000301034396858a00c04390471218358018081a08b44e1630033eb853168860d6003a9045a2b10c1ac00c040d94c421835801cdde40d045a21b003799381a08b4176006020a822d10c02c00c04f20682218358018690a08b41706b0039903411c4500d6
  | 6, 2, 9 => 0x60206822d10c58c00c040d48822d1158018681ae9485a21b00301759640cb40d600602c8b42d10c1ac00cfcf1045a2183580186c05fa068221b003017e81ae904436006ab53034116886c00c0439488238969800ba52208b44316300301568740cb44360040de682389681ac00962e1485a2b035801bc65208b44306b0039b80ab208b4436
  | 6, 2, 10 => 0x6021cc84116886c0081a08e2280b8358000081a08e25606a803010341168a84e6006a606822f16886c00de6021cb84116980103411c4501806b000019f65168860d5006024916411681ac00c02e148962d0b18018081a99045a21b00330b852208bc4360068e06ba5216886c00cc2e14c8221835801809e2e1604306b003012441168580d6
  | 6, 2, 11 => 0x43948822d15886c0081abd045a218358019f62290b44306b000019865208860d500602fd034390c1ac00c040d04710c8358019681a08b45606b0033f035d208b4436006f170a44116896c00c055a065a160358018081a08cc5e21b0000180ab274860d50040d045a219081ac00c040d7082389798018096329705a06b003313c41168860d6
  | 6, 2, 12 => 0x67ed6b85210c1ac00c04b21c822d03580198baae1484306b0039d8081a08b443600601d4822d10c1ac00c0459045e2d0a180180bac38b443143003012181a1cb41760066301035d29086c00de40d48823883580180bac84b4430bb0034703411c4500d600602ad3c218a02ec00c05920682388358018681a08e22806b000018097439045a5
  | 6, 2, 13 => 0x67e06872d10c1ac00c04853a5a0b83580180bd40d041706b00300b85321cb443600602429d4105c1ac00d4dd6065a21835800007ca08b44306a8030103411c42a0d600602dcb84116886c00c04b170a42d035801809e2913a4306b00301035c290ce43600602aca4411c41ac00cc61a06822d10d8018081a08ea7121b00331035d208b4436
  | 6, 2, 14 => 0x602af0e4116886c00e060206822d035801808ba08b42806b00301609e168860d600662d6b85210c1ac00c040d8882388358018082c0d045a21b0031703411689c286006025d2c5c290b4c00c02e16aa62d10d8018087329045a21b0036d8081a08e20d60060206ea411c41ac00c05da065a2183580180bac0d707106b00301036518486286
  | 6, 2, 15 => 0x6021ca44116886c00c043904612d0a18010379a08b44306b00379808b208b428600602ac962d0a02ec00cb60206822d0358018081a08e20d01b0039b8081a08b42c600602069e2d10c1ac00c05d62c5a140358019881a1cb44306b003015664168860d6006021c823f16886c00006020682388354018bc0439045a143003010e5a290b4436
  | 6, 3, 0 => 0x6020682331841ac00d5ae1488221835801808740d488238b68e06b84b16850177006f206ca2d10c1ac00c05fa0682218b180180ba40cb44306b0039b80ab40cb44360060291032d10c1ac00de40d94822183580180872e1047106b003010356208b40d6006025903411c41ac0000601ca822d10d401a987208b44306b00300ca41168580d6
  | 6, 3, 1 => 0x60248b84116886c00c0485045a2590d8019881ae1485e21b00331035c298860d6006027e822d10c1ac0090a08b4540b835801ac5c290b44306b0022c822d138500d600602069d4510c1ac00c05599482218358018081b291c4306b003013c5c298b44360040d045a218fc1ac00cfcf2068221835801035d290b443163003017e81a9904436
  | 6, 3, 2 => 0x60278822d12c1ac00c02e954822d10d8018090a08e2430bb003313c81a08860d6006f21c822d10c2ec00c040de682388358018081a08b443023003015741168501760061a06822d10c30c00d1cf1045a21835b010366a08b443143803178081a08e2286000038103411c41aa00a340d045a2183580000cfc0d944306a8030d3c41168860d6
  | 6, 3, 3 => 0x40d0471160a01ac00cfae9485a2185db012c65208b4280bb80379035c290b44b60060206822d12c30c0081a08b443148618018066208b4430bb0030103411c4c2286006024282389681ac00de40d70a44112d8018087208b4290bb003010e411c4862860067e06a64116886c00c040d54823885d8019f5c298b443143003278b81a08b4436
  | 6, 3, 4 => 0x60198ba4116886c00c040d7c823885d8019881a08b4431630030103411c43017600602c8b85810c1ac00c05fa58b852035801a3c340d045a21b00347035d208b44360068570a42d10c1ac00c02e148822d90d8018681ae9045a21b0035303411c4860d60068570a44110c1ac00c05f9d4822183580000cc40d944306a802e70341168860d6
  | 6, 3, 5 => 0x60206ba411c42ec0081a08b4500b8358019881a08bc280bb003010e81b29044360067dd4822d10c1ac00c05961cb82d10d801cdc0329045a21b003270e4116850176006f206822d12c86c00c05ba06b82d10d8018081ae1047538b003015681a90e20d60061b01034116896c00c340d045a218a580198c04f1044306b003310353208b4436
  | 6, 3, 6 => 0x60206872d12c1ac00bf40de68221835801bc81a08e25a06b00301578740cb44360065b017e81a081ac0081a08b4431185d80180b04f2064306b0030103411688a0160068e06872d10c1ac00c0559045a2590d8018681a1cb44306b003012153a08b44360061b0103411c42ec00c040d045a258a5801808740d945a21b00242822d158860d6
  | 6, 3, 7 => 0xc040d76aa4116886e00cc43970a42183580198962e1485a06b003312c5c291040d600602789d2d10c1ac0099c0d48822183580180ab208e25a06b003012c87208b42860040d185a2185c1ac00c04f13a82218358019875208b44306b003010347208e20d6006025921411682ec00c040d025a2183580180bf439488221b003798081a08bc5a6
  | 6, 3, 8 => 0x67e1ca44116886c00e6e0206a4411c58018064ae9485a21b003010e5a208b4436003cd70a64116886c00cfe5a06822d03580196c02e14c822d3003017681968862860062e06823885c1ac00e6e0204822d10d8018081b28b42c06b003532c81a08b40d60060206873885c1ac00c040d94821603580000cfc0d047106a803017a81a0850176
  | 6, 3, 9 => 0x6b206b85210c1ac00c055a06ca218358018081ac13a4306b00300c452274860d60061b01034e96886c000066206823883540180872e160a421b00301035d274b443600602eb032d10c02c00c04f206b85310d801c0cc40d045a06b00357035c290860d60064e0682388a02ec00c3602069d4110d801aa81a08b44306b00301035d27504436
  | 6, 3, 10 => 0x602af032d0a02ec00cc43948822d10d801a39e40d044306b00001bcc340d045a5006027d034116886c00c059278b82183580198cb40d045a06b00206822d10c581860066206823090c1ac00c34f20682218358015641168ac4306b0037d8081a08b40d60060242822d10c1ac00c0439045a1605d801bcc05d6065a06b00278822d10c580d6
  | 6, 3, 11 => 0x40d04662f10c2ec00c059170a62d10d801a381a08b4431630030d0353208b443600602c8b85320886c00c0329905a21835801808740d04712d300206ba41168862c600602ad0e2d10c2ec00c040d985a2185d801806e328b44306b003015696168500d6006024303411c41ac00c045954822d10db5d034116886280bb803013c81a08960d6
  | 6, 3, 12 => 0x60206cc5d16886c00c05b21ca42d10d8010341168862c14b00301165f208b4436006021c822d10c02c00c03314c822d10d801808b208b4430c30034cb852168860d6006027e822d10c50c00cc40d70822f10d801805f299045a21b003450341168860d60060194962d0a02ec00de40d045a27035801a981ae1047106b003470353208b4436
  | 6, 3, 13 => 0x60206a6411c42ec00c031170a64110d801b6c02e14c5a21b00300ba53208b443600601d4b85316886c00e6e0206ca4110d8018081a08e22c0bb0030103411c4bc0d60040d86822d10c1ac00de40d045a21835b01035c2ad045a21b8033f5652168860d6004ca06822d10c1ac00de6021c822d03580180ab2d0b44306b0017ea441168860d6
  | 6, 3, 14 => 0x68dd4822d10c1ac00dfe021c822d05d8018675208b44306b003015681968964360068206872d10c1ac008740d045a2b10d8019481a08b42c06b0033f2c81ae1480d60060206823a978b4c00c0559045a2183580186c0459045a21b00301165d208b44360040d045a218ac1ac00e6e0206ca2d10d801bc81ae1045a25b00206872d10c580d6
  | 6, 3, 15 => 0x66259035c2901ac00c040d04712a05d80180ab40ce25a06b003013c81a74860d6006028703410a01ac00c055a0682388358018075208b44b06b003170e41168501760068e58b8521681ac00c050e78822d035801bc7ca08b44306b003010e43968501760061a58b8521681ac0081a08b4431e8358018081b49044306b003010341168a84b6
  | 6, 4, 0 => 0x40de6b85316886c00c040d3a82218b180000d1c0d047106a800018681a08e20d5006f30103411c41ac00cb60206b8531698018082a08b4430bb003010041168860d60040d045a2b0b01ac00c05d574a42d10d80180962e14c5a21b00300ea411c42e0d60060206823890c02c00c04590e5a218358018087208b45621b002068233968860d6
  | 6, 4, 1 => 0x60206812d10c50c00c040d0e5a258a18013c81a08862c06b003017e87208b443600522065a2185c1ac00c040d04711a835801a3cb40d045a06b0033180962e1480d60064e2c822d10c50c00cb61a06822d03580180bf485044306b003010353274b44360067e069d218a01ac0000602eb0e2d10d4018081a74b44316300301035327504436
  | 6, 4, 2 => 0x60206823886c1ac00c5c0d04711405d801b7c0439045a21b003010e52208b44b600662069d218a01ac0081bcd045a2583580198872e1484314300300b858a08b4436006021d034116886c00dfe0206823885d8015681968ac4306b00206ca4710c2e0d600602d6ba5216886c0099c0d045a21835801a387291045a21b003016b5d29104436
  | 6, 4, 3 => 0x6019482389681ac00c043970b02d10d8018075274b44306b00174aa41168861760060206ca6410c1ac00c03a93a8221835801cdc040d04712d300206a641168862c60040de6823885c1ac00c1c0d045a218358018081b71944306b0030103411c41a0060067e42822d10c1ac00dbe0170a42d10d8018071a08b4430bb00300ca4116896436
  | 6, 4, 4 => 0x60206a34116886c00de5fa0682218358019881a08c243143003010e4b208b44360066242822d10c1ac00c0491045a21835801805c2a92c5a0bb003010366298b44360063606822d10c1ac00c040d045a218e98018081a08b42c06b003010341168aa2c6c040d76a44b16850e00d340d70a4218358018090a08bc5a0bb003012c81a08b4016
  | 6, 4, 5 => 0x65b010e5c290b4c00c040d48823892d80180ab40cb44306b0039b0341168ac436003a9045a218b01ac0081a08ee71140358019f5c290b44300b0030103622e14c436006022ca64116886c00c040d74a62d10d8018098485045a06b0030d034116896176006022c822d10c58c00c043970872d10d801989e208861706b003017eab208860d6
  | 6, 4, 6 => 0x602873c81a081ac0081bcd3a5a2183580180872913a8221b00194822d158860d60060190b42d10c1ac00de40d045a270a180180ab4f0501706b00206f34ea08860d600439e6b85216886c00cb602069d2d0358018081a74c24306b00206822d12c521760045904711405c1ac00c040d70822d90d801bc5c299045a21b0032d8081a75040d6
  | 6, 4, 7 => 0x60206b85219c1ac00c040d047538835801bcc0439045a14300300fe41168860d6006f30121411682ec00cfd59045a218358019f81a38b44306b003016c5c290b4436c040d94822d10c58e00c040d768238835801985c291044300b0030103411c0b40d6006021ca44e96886c00d0e7d70a42183580180b6439045a21b0030175909682e0d6
  | 6, 4, 8 => 0x60206b8411c402c00c040d0460218358019864291044306b0000103411c4580d500602d73c5210c1ac00c040d48872d0b18018081a08e25e143003012c65168500d60060206892d10c1ac0081a3904710b83580000c0439047121a800019f5c298b4435006a606822d10c02c00de66170a441035801806e208b44306b003011641168a8436
  | 6, 4, 9 => 0x60206822d10c68c00c05fa1d034110d801a3962e1045a06b002570341168860d60060206c8411c41ac00c055e1c5a2185d8019681a08b42c06b003010352a08b443600662ac822d10c1ac00c0c0d045a218358018081a8504280bb00301564b168860d60068730b85210c1ac00cb6021c822d10d8018087328b4430bb003010365184500d6
  | 6, 4, 10 => 0x60206ca2d12c86c00cc32948822183580180b2a91045a21b0030103652089643600601d482388a02ec00c0329045a2183580180bac0ce22806b003015652274860d60060206b85896886c00c05ea068238835801bfc0459045a21b00206a4411c4ac0d60073701034116886c00cfb29485a21835801985c2910e280bb00300ca5a168860d6
  | 6, 4, 11 => 0x3012c87208b4a00c040d889d21835801bec340d045a06b0030d2141168860d600602fd03410b01ac00c04ce068221835801808731170a421b003010e5d290b443600602ae822d10c1ac00c040d045a218098011679a08b44306b0033f0e81a08b44360060206c95d16886c00c04ba1ca44116980196c0459045a06b00301034a208b40d6
  | 6, 4, 12 => 0x67edeb82d10c1ac0081a08e24e140358018081a08fc7106b00301035a290e20d6006621d034116886c0000602ed032d10d400be53208b4430bb00301245c208b40d60060242822d12c1ac00c04f9045a2185d800f952208b44306b003016b5d208b44360060206ca389681ac00c040d94823883580180b0559044306b003130341168860d6
  | 6, 4, 13 => 0x6f206b85316886c00cc5bd7082218358018091439045a0bb003013c41178b44360060206a4411c41ac00c043904712d05d8018087208b443073003010e411c4500d60067e06b85210c02c00c9e2e06822d0358018075208b43806b003017eab40c860d600602ad3c5c10c1ac00cd66170a44110d8018081208b44306b0033f8087208b4436
  | 6, 4, 14 => 0x60206dc4110c1ac0066a08b443140358019fab40cb44306b00331035c290860160040d045a2a12c2ec00c0491045a218a1801035fa08b44306b003310341168580d60040d945a2b10c1ac00cc40d045e21835801a95d291045a21b003011a411688617600663010e4116886c0081b290456218358018081b21684306b0030103411688a176
  | 6, 4, 15 => 0x602eb3c2d10c1ac00c04853a822183580180ab208b44b06b003315681968860d60060206823896896c0087208b4562185d80196c043970822d300300b852168861c60067e06b85690c1ac00de40d045a25835801a3ab208b44306b003313c4110c501760061aac822d10c1ac0000602ad2c2d0354018072a91045a21b003799881ae1480d6
  | 6, 5, 0 => 0x602789d2185c1ac00c055904710b8358018081aed0471143003810352208e20d60067e06ca5210c1ad80922e148822d10dc018081b29684306b003016c5c208b443600737017e81a0886c00c04393a822d10d8019fc0558b44306b00301034e98486286006f206823885c1ac00c04853a5a2183580180bd40d044306b0021cf35c208b4436
  | 6, 5, 1 => 0x61b01758196886c00c05d606ba2d10d8010341168862d163003010365208860d60040d047d2d10c1ac00c05ae7882218358018081a1d045a16300206872d12c501760060206872f16886c0081ae1488f218358018bc0485045a21b003017e65208860d60060206823a9c450c00cc4b170a40b835801ccc0439045a21b00301164b208b4286
  | 6, 5, 2 => 0x602d0a64116886c00006028703410354018081a08b42d06b0030164872e10443600602af032d10c1ac00e2c0d045a218358018087208b443113003010e411689c1760060259035d290b4c0081a08b4562590d8012141168862c06b0039b9f81a08b44360060242823096886c00c043954822d10d8019881b29484306b003010365168860d6
  | 6, 5, 3 => 0x73731034116886c00c0321489d218358018087208b4430bb002068238968ac0d6006f2069d2d10c1ac00c05ad88a42183580180872f9045a21b00301036519886176006f2069d4110c1ac00de43970a42d10d8018087208b4430c3003798081a08b40160068e1d034116886c00c05921cb82d10d80180b055a064306b0033eca41168860d6
  | 6, 5, 4 => 0x65b01164116850c000067e069d2183540180a1cb2068206b003870341168860d60066194822d10c1ac00cd66206b85210d8018065258b44306b00301564e968860d60060206822d10c5ec00cfdbe06b8218358018081a0cb44306b003010e81a08b44b600602ac9d4110c1ac00c040d3a8e21835800bb55208b44306b003016752208b4436
  | 6, 5, 5 => 0x6d606822d10c1ac00d4c0d74a44110d80198b7c0d704306b00301037ba08b4436006021c82331682ec000060206812d10d4018681a08b42c06b000018081a1cb44b50060206822d13896c00c04f206822f10d801a3c0439045a21b003010e81a08e21760061b010e4116886c00c043988b84110d80180872e9045a21b003010e41168862e6
  | 6, 5, 6 => 0x601a8ca4110c1ac00c340d045a14061801805c2912c5a25b00368b852168860d600559045a218b01ac005c290b443120358018081a08b44b21b00368b852208860d60067e06a4411c41ac00c040d68823883580000cc40d3a4306a803010341168861f6006027e822d0a01ac00006621cb85210d401a981ae9485a21b003010e4116886296
  | 6, 5, 7 => 0x6a60682388a01ac00c05ea06b84103580180642e14c5a21b003015681968960d60060206822d90c1ac00cc40d48823883580180bacf2064306b00206823897850176006020682389681ac00c048504711405d801a3ab40cb44306b003010e43968860d60061aad032d10c1ac007f208b4430b835801a481a08b44306b0030164ab2e0860d6
  | 6, 5, 8 => 0x602fd036510c1ac00c040d04713305d801805c2c1047106b0030156819c42e0d6006f30d0352208b4c00c360206823890d8018082208b44306b003011641168520d60060206ba411c486c00c043a069d2d10db01035c29d2c5a14380331034117886286003b5045a218a01ac00c043a069d4110d8019387208b443143003791641168860d6
  | 6, 5, 9 => 0x6021cb85216858c00de60174a44116980175819c4501706b003010345968860d60040d045a2b10c1ac00a42e1485a218358018081a85047106b003012c5c290bc5a60060258b8531681ac00de40d045a258a18018081a08e20d00b003017581a98b4436006025f16411681ac00c03a9045e2d10d80180bac0cb44316300170ab41168860d6
  | 6, 5, 10 => 0x67e06ca2d10c1ac00c05a206a62d10d801d0c040d045a21b00001bcc0439045a5c04597ca44116886e00c05fa1c822185d801cdc340d045a21b003278681a08b41760067e06ca4110c1ad8081ae148962d0b1c01938b208b42806b003013c96208b40d6006f20682388a02ec00c040d0e71218358018081a74b42c06b00301034ea08580d6
  | 6, 5, 11 => 0x602cf035216886c00e6e0206822d12d80180b5d91044306b0030156872e1484360068d94822d10c1ac00c9c0d045a1485d8018665208b44306b000018081a08e25e50066258b8520a02ec000060258ca2d035401809e27486280bb0030156411c45017600602d7035316886c0099c0d04430b835801c081a08e25a06b0039ba381a08b4436
  | 6, 5, 12 => 0x6021ca64116886c00c038d045a0b835801809640d74822d300206f341178b44360060194822d12c1ac00cc40d945a218358018087208b443163003310365208860d60040d045a218ec1ac00cb60206822f1698018081a08c25e21b003016581a08b443600602069e2f16886c00c055a069d2183580180baba8b44306b003016bb2168860d6
  | 6, 5, 13 => 0x602fd034112c86c00de43970822d10d8010e411c4501706b00206822d10c4c0d6006020682389581ac0092208b44316035801808b439045a21b003012c62290b40d60067f00ca2d10c1ac00b1c0d705a218358019f87208b4430bb0039b8081a08e21760066a06822d10c1ac00b1c0d70822183580186c04b206822d3003012e8740d045a6
  | 6, 5, 14 => 0x67d70b05210c1ac00c0439045a2a10d801805c2d1604306b003310e41168861760067d74b85216886c00d4cf1045a2183580000c05d6067106a803310341184500d60066300ca4110c1ac00c040d045a2183580180662e1045a21b003010341168aa4360061970a44116896c0081be5045a2183580180b5b11044306b00170a44110c840d6
  | 6, 5, 15 => 0x6630cb85220886c00cc2e970a44110d8019f81a08b44b21b003017587290b4436005d606f32d10c1ac00c0459045a16035801a381a91047106b003012e81a08b44360065b0175819681ac00c340d48823883580180bf40d047106b00206822d150580d60060206d46510c1ac00c04b206872d0358018081a08d04306b002ad032d10c580d6
  | 6, 6, 0 => 0x6020ab85220886c00c040d74b8411c58018bc040d0e5a14300300b853208e25a6006022c822d0a030c00c040d4282218358018081a99047121b0039b8081a74b4436006a70d034116886c00d4c0d74822d10d8018081a08e2431630039b8081a75044360069170a64116886c00c055a1c5a1405d801807ca08b44306b003010e4116886206
  | 6, 6, 1 => 0x3010e411c41aa00c05bd74822d10d801808b208cc5a21b0037f8087208b443600602d70e5216886c00c040d70b0388358018081b95045a21b0033103411689643600601949d2d10c1ac00c05a21ca42d10d8018082ae1485a21b003016b87291044360067e0682389681ac00c03293a82218358019fab168861706b0030d8081ae104716
  | 6, 6, 2 => 0x6a606872d10c1ac00c36022c822d0a180196c0439045a06b00301034b208e20d60052206b85210c1ac00e040d045a218358018081a61044306b00301034e968860260066170a44390c1ac00c040d0e612d0a18018b90a08b4430bb00206823a9c450176006021c872d10c50c00c040d3a82218098017e81a08ac4306b00300ea4116886076
  | 6, 6, 3 => 0x2e14c822d15886c00badce065a21835801808b208b4291430030103411688621600601d4823890c1ac00c040d70873883580000c0491045a21a80379164116886286006e30103411681ac00c04f25903410358018081a08f6710bb0039b0341168862c6006f301035d290b4c00c040d045b218a18010e79a08b44306b0033103411c4b40d6
  | 6, 6, 4 => 0x602c0822d10c1ac00c04b206822d0b18018081a08e22800b003011643968500d60040d4e82388a01ac00c04be2c822d0a1801a381b28b44306b0037f808b208b40d60061a06ca2d10c1ac00d1c0d9482218358018281a08b44306b0030d0365208860d60060206822d11c1ac00c055a06711405d801806a208b44306b00194822d10c580d6
  | 6, 6, 5 => 0x6f32703411681ac00c05fa068221835801be81a08b44b21b003818081a08e20d60073701164116886c00cfe0206ca2183580180b5d59484306b003010341168861460060206ca2d12c1ac00c043970822d0b1801034ea38861706b003270341168a817600602590353208b4c00c040d9482258358010341198c24306b00170a42d10c7e0d6
  | 6, 6, 6 => 0x602cf034116886c00c040d98b82d10d8019f81ae970a421b003533c81a08860d6006021ca4411c486c00cfae14ca42d10d8018681ae1485a25b003010364274860d60060170b45316886c0081bcd047121835801034116886280b30030d035c291044b60040d70a4219081ac00cc4f170a42183580196c040d047106b000018081a08ea715
  | 6, 6, 7 => 0x66206ba5c29086c00c9c0d0e5a1405d801985c299488221b0033f0341168860d60066170a44110c58c00c02e14c822d10d801b6c04b1045a06b00300b852208b44560060258ea411681ac00c0485045e2d10d8010352208e22c06b003010e411689617600439045a218a42ec0081b2914431403580180ab439705a21b003318081b28860d6
  | 6, 6, 8 => 0x2ed4c822d10c50c00cfae1605a218358019881a08b44306b003012441168500d60060206b8531c4b4c00c04852c822d05d8018081a08b44806b00301035c299047160068e06822d12c86c00c0501045a2185d8018081ae104711630030d0341168964360069206b85316886c00d4c0d4c822d10d801a981a08b443163003318681ae148436
  | 6, 6, 9 => 0x60244822d05c1ac00de40d045e2d10d801809643948822d3002590379a08b40d60060206823892c2ec00df6f301034116980180bac39045a21b0034703411c4b40d60060206902d10c1ac00cc4f104280b83580180bac84b44306b0030d03411c4b40d600602df035d16886c00c055a7843140358018068208b4430bb002ef0341168860d6
  | 6, 6, 10 => 0x602d10e4116886c00c041570822d10d8018081a08e20e06b00206ca4110c580d6006a658b8521681ac00c03a97082388358018081a09005a21b003015641178b4436006f3013c411681ac00c04393a5a2185d8018081a74c22806b003010e4ea08861760067f0103411c41ac00d4ba9045a218358019881a08cc430bb003013c4116886016
  | 6, 6, 11 => 0x40d70a4218fc1ac00c05820682218358010345208e22806b003318081a08e20d60070330b8522081ac00c040d0e5a1605d801808b208b454143003178090a08b40d6006022e822d10c2ec00cfe5970a42d03580180b5c39045a21b003a58081a08b44360060206d42d10c1ac0081b28b4431603580180bb40d485a21b00206b853168ac436
  | 6, 6, 12 => 0x40d045a2b12c1ac00c04f10e5a1405d8010e79a08b443143000019881a08bc435006027d0e4116886c00cc65970a441035801bcc360206822d3003798081ae9045a6006024282309681ac00006a606823883540196c0439045a14300300be53a08b4436006021cca2d0a02ec00cb60242822d05d80180b040cb44306b00291035c168860d6
  | 6, 6, 13 => 0x67e06b85329086c00c02e94e822d10d8018081ae168a621b0020682389582e0d6005b606822d10c1ac00c040d56822d10d80180bad58b44306b00301034e968964360067d945a2185c1ac00d4e5a06822d0358018081a75044b21b00301578716850176006fa06822d10c1ac00c04f970a42d10db010365258b4280bb803797581968860d6
  | 6, 6, 14 => 0x6f30103439681ac00cfd9170a4218358019865208861706b00301034e9c4b40d600602d6c85210c1ac00c059170b4218358019fbf40d044306b00301034ea08e20d6006021cb8521c4b4c00c05593a430b83580180bf2e14c8221b003011d41168860d60000379034116896a00c055a58a42d0358010379ae1047106b0030103651982e0d6
  | 6, 6, 15 => 0x662fd034110c1ac00cc4f170822183580103411689a2806b003790e41168860d60061a06822d10c1ac0081a08b44b218b18019881ae14ca421b00331035c290862c600602d7562d10c1ac00c040d70a62d10d8018092485045a21b003998081a08e20d6006f31703411681ac00c04ba1c822d05d8018081ae1485a22b00301035c29104456
  | 6, 7, 0 => 0x6027c822d0a02ec00c043904712d10d8018066208b44306b0036d9f5c290860d6005faef034110c1ac00dfe0206872d05d8019f752e1484306b00301215da08b44360067d70a64116886c00c340d70822d12d8018081aa9047106b001f2822d10c2e0d6006021cc85c16886c00cc59170a4218358018090a08e24306b003470341168860d6
  | 6, 7, 1 => 0x60170a64b16886c00c040d04710c035801034e968ac4306b003010341178b42c60062e06872d0a02ec00c040d045a2290d801034ea08ac4306b0021cb852168ac4360040d04712d0b01ac00c0439045a2b90d8018091439045a21b003010341168960d6006021c822d10c0ac00c040d0471110358019f622e1484306b0033eba52168860d6
  | 6, 7, 2 => 0x602ad032f16886c00de6027903410358018081b01045a06b003014381a91040d60060279034110c02c008721cb4431405d801808b208b44b21b0036d985c290860d60066174a44110c1ac00cc3a970a4218358018081a08b44f06b0030103411c42e0d60066170a64116886c00cfc0d2c5a2183580180bac3a065a21b00301035f208e20d6
  | 6, 7, 3 => 0x60206b44e90c1ac00c040d046b2183580180abc39705a21b0037903411c4860d60062206822d10c1ac00c02e960a44110d8018072a08b4430bb6a658a441168501770067f2d035c2901ac00d1e02068238835801808b208e25a06b0030b0341168860d60061b0103411c41ac00c043994b82d10d8018081ae9047106b0030103411c45c0d6
  | 6, 7, 4 => 0x60244822d0a02ec00cc65a06b852035801809e40d0e280bb0021c822d158501760060206a44096886c0099ae148822183580198962e1484306b00301035221cb44b6006f3010353208b4c00c04b242822d035801bcc040d045a1630030156411c4860d60070331035c2901ac00c040d0471148358019f81a913a4306b003017581968580d6
  | 6, 7, 5 => 0x3010e4396886ba381af9045a2185dc018087208b44e21b003013c4e8a02e0d600459045a2b10c1ac00c05da06822d10d8019881a913a4306b0038103411c42e0d60060174a44396886c00cfc0d94430b8358018081a74b44306b60206b855258b417700602069d4110c1ac00c043970a42d10d80180bd40d042806b00301178b208b4436
  | 6, 7, 6 => 0x6027cb84116886c00c35fa06822183580180962e1485a00b003010e41168580d6006f300ea411681ac000060206822d90d4018081a74cc430bb00331036510c2e0d60060170b04e90c1ac00c03a9045a2180580180bf40d70a621b0032703411c4500d60040d045a270b01ac00c0439045a218418018081a08b44307b003998087208b4286
  | 6, 7, 7 => 0x6021c822d0a030c00c055a58822d0358019f81ae14c5a21b002068238958501760040d045a2a1381ac00d7329045a218358018090a08b4180bb003017e81a08960d60068206822d10c1ac0081a08b44e140618018087208b4430f3003016553208b44360060194822f16886c00c0451045a218358010341168862c06b003477e81a08860d6
  | 6, 7, 8 => 0x60206b8411688ac00cc32904431405d801a35c299045a21b003016b64168860d600601c8822d10c1ac00c03a90e5a1405d8018087208cc5a21b00301564e90c501760061970a64116886c00c0439045a1405d80180872e104712d3000018081a08e201500602ad0e2d10c1ac00c0459045a270358018081b30b44306b003010e81a08e2436
  | 6, 7, 9 => 0x602eaca2d10c1ac00cfe0170a62d10d8019f81a08b44b06b00331035d290860d60066206b85316886c00c040d225a21835801569e10c501706b003011641168860d60061b0121411682ec00e66020682388a18010379a08b44300b003798b81a08b42860073701758196886c00c04ba06822d035801809e2e9485a21b0032d8081a08b4016
  | 6, 7, 10 => 0x43970822d15886c00cfae9485a218a180180b0275044306b003011681a08e20d60060198822d10c50c00cfc0d04710b8358018081a9104712f3003012c65290b40d60067606822d10c1ac00c040d4c82388358018090a08b4290bb00206b85219c860d6006020682388b01ac00de439045a218a1801bc90a08b4430bb003798087291045a6
  | 6, 7, 11 => 0x62e42822d05c1ac00c0439045a218cd80180b5b28b44306b003535641168860d60060242872d05c1ac00de40d70823883580180b5b29044306b003011641198b40d60060206ba5829086c00cc40d045a258358018081ac9047106b00331805c299044360069606822d10c1ac00c040d8c823883580180b0274b44306b00206ca3090c500d6
  | 6, 7, 12 => 0x6f30d03411682ec000060248822d03540180a1c0d045a06b0030103411c4a80d600737010e4116886c00c9e021c822d05d8013381ae1484306b003012c8740d045a600602fd034e90c1ac00cc40d04710b835801809e2e13a4306b00301565c208e20d6006020682388a02ec00c04395a822d10d80180ab40ce24306b003017e872e148436
  | 6, 7, 13 => 0x67e069d2d10c1ac00c9e1a06822d10d80180b7cb1705a06b00300b853274b44360067e069d4110c1ac00c440d045a218a1801805c2993a8221b00300ba58208b4436006020682388801ac0000602ad3c21835401808b208e25a1430030d8081a08e22860060206ba411c450c00c05d606a4388358018082a08b44306b00301034116886316
  | 6, 7, 14 => 0x6fa06822d12c1ac00c040d345a218358019881a75044306b003310e5c290b44360060206ca2f16886c00c040d0e711403580198872e1488221b003010365208bc4360064e06822d10c52c00c043970822d10d801bfc040d047106b003010341168700d60060206824096886c00c040d0e822d12d8017e81a08862c06b0030103411c452286
  | 6, 7, 15 => 0x2e14c822d10c58c00c055a59032d03580196c02e948822d30035d0365168860d600459045a2b10c50c00e6e0206823890d80193c040d04710bb0035d0365208860d600601c6822d10c1ac00d4c3a06822d10d8018087208b443043003a38081a08b443600602fd0e410a02ec00e040d04711405d8019881a74b44306b002069741168860d6
  | 6, 8, 0 => 0x68e06b85316886c00c05be1c822d10d8018087305045a21b00300eb41168860d600602fd164110c1ac000065b010e411694019fb240d704306b002068238984500d60061a06b85316886c00d1c0d70a64110d8010355208e21706b001e6ba52208b44360060206882d10c1ac00c0439488238835801808740d708238b003010341170860d6
  | 6, 8, 1 => 0x602eb036510c1ac00c045a1c822d0a18018092291045a21b003538087208b44360067eacb85210c1ac00c055970b42183580180aca08b44306b00330b852208580d60060206822d16086c00c0439045a160a180000873cd045a21a803010341184bc2860060279035d29086c00cc40d94431405d8018081a08c4430bb0020682388882e0d6
  | 6, 8, 2 => 0x601c8822d10c50c00c340d04710b83580198c040d70a621b003010e41168a8286006621c822d0a02ec00c0485045a2a05d80180ab438b4431430030116411689c2860060206cc2d10c50c00cfc59045a21835801a381a08b44b06b0030140411682e0d60061a06822d12c1ac00cc59206b821835800f341168863906b00206be411c42e0d6
  | 6, 8, 3 => 0xd4c0d4e822d10c50e0081a08e2290b835801988b208b44306b003015681ae0e20d600737012c81a08b4c00c0459045a218a1801bcc0485045a06b003017587168861760060278b04110c1ac00d4d5a065a2183580180b22e9485a21b003012141168860160068e06823885c1ac00c040d045a2483580186c04f1045a21b003013c5d208b4436
  | 6, 8, 4 => 0x6022d03411c450c00db60174a42d10d80180752e9485a21b003010343168860d6005ea06821405c1ac00c0439945a218358018081a08e25e2d30020682388a02a0d60060206a6411c450c00c040d0471160a1801805c2910e5a163003012c65208b40d60066206823305c1ac00c040d48823a9c58018781a08b44306b0031f0341168860d6
  | 6, 8, 5 => 0x4ce06b84110c1ac00c340d3a8221835801bc81a08b4540bb0030175819689643600602fd0e5c20886c00c5c0d045a218618018090a1cb4280bb003015787168860d60067e1d035c29086c00e6e7d70a42d10d8018081ae9605a21b003010341190860d60064e06822d10c58c0095c0de6822d035801805c295045a21b003013c43968860d6
  | 6, 8, 6 => 0x602eb03411c41ac00c040d3a822583580180872e1485a25b0030d8081a1cb44360060206ba4396886c00cc43a06b85210d801bc81a08b44300b0039b985c291044360068e069d2d10c1ac00c340d3a5a21835801a381a75044306b003470e5c290b4436d4c0d48822d10c58e00cc40d04711405d8010341168862d06b0033f6852168860d6
  | 6, 8, 7 => 0x73701035c208e2c00e1ae1485a218358018081a1ccc5a0bb00327808b208b44360060258ba5216886c00cc5a14882218358019fc040d3a4306b003010541168862860062f0d034116886c00c05d606712d0358019081a08b44306b00301034e968960d600602ac822d10c02c0081a08bc5a2b10d801cdd4c0d045a21b00300ea411c4500d6
  | 6, 8, 8 => 0x6024921411681ac00cc602069d21835801809f208b44306b0000180bd40d040d500602d703411c41ac00b340d045a2183580198c043970a421b00301035ba08b443600602d103411c41ac00a440cb443140358010379ae9485a21b00352ca41168860d60040d70a62d10c58c00cb60206ba521698019f872e1045a21b0037980ab208b40d6
  | 6, 8, 9 => 0x40dec822d10c1ac00c043904712d0358010379a08e22806b003010e411c4861760067d70a62d10c2ec00d560206822d10d8017581968ac4306b003350341178b443600602ac872d0a02ec0081a08b44b16035801aa5d291045a21b003310e5c208b4436006021c822d12c86c00e6e022c822d0a18019881ae1482c06b002069d4510c500d6
  | 6, 8, 10 => 0x6a606a4411c41ac00c04f188a421835801808d208b44306b003017f81a08860d60060206822d1141ac0081a08b44b1406180186c04f2068221b003017e8b208862860061a2c822d10c1ac00c04f206ba4110d800cc4116886280bb003015641168860960065b0103411641ac00c04f14c822d10d801809e208b4431630020682388b02e0d6
  | 6, 8, 11 => 0x61a06822d12c50c00c04b206ca2d03580103411c4a81706b003012c81b29040d6006627882218a01ac00c040d047738835801808bc39045a21b0035d0341168860d60060206842d10c1ac00de6021d034116980103411c450180bb003011641168960d60060206e0411681ac00cfd59705a218358019881a91045e21b003010341178b4436
  | 6, 8, 12 => 0x68e0682388a02ec00c02fd48822d10d8018077a08b44306b00206ba411c4501760060206b85296886c00e6e7e06b85210d801985c2912c280bb003010e53a08b44360060244822d10c1ac00c040d70a54110d801809e40d0e4306b0021c822d158860d6006f206a44116896c00c040d04712590d801808b208e21706b00330c85c290860d6
  | 6, 8, 13 => 0x602dd034116886c0081a08e2291405d8018081a08e25706b00001bc87208b4435006622c822d10c50c00cfdae06a4218358018096439045a0bb0030103411c41a0560067ed1035210c1ac0081a74b44316035801a881a08b44306b003017581968860d60040d3a82218b01ac00c0591608221835801bc5d291045a21b0030103642e0e20d6
  | 6, 8, 14 => 0x61b00ea4116886c005c29104431d83580180752e9045a21b003010e4e968501760040d1c8a2d10c1ac00dfc0d04710b83580180b2c39045a21b60242bb52208b4437000033eba5216886a00c04393a821405d8018b81a08b443163000018066208b44350060206a64396886c00e6e6206b85210d8018081a08ea712d3003010343968862c6
  | 6, 8, 15 => 0x60258b8582901ac00de602ad032d03580198b5c0d484306b003530365208860d60061b012c5c290b4c00c04ba1cb85216980180962e970a42d300300c458208860d600662d1035210c1ac0081a1ce2280b835800b852168863b06b003015681968860160060206b55316886c00c059570a42d10d8018087328b44314300301768196886176
  | 6, 9, 0 => 0x6021c822d10c1ac00c04b206822d12d8018a81a08b44306b003938081a08b40d60060206823396886c00c040d9466218358018081a74cc1706b002068238958860d6006d1d4822d10c1ac009e3cd045a21835801808b274b44306b0032d809e208b40d600602af0e2d10c50c00c04593a8221835801808ba08b4280bb003530365168860d6
  | 6, 9, 1 => 0x60279034110c58c008b208b44316035b47035da08b44314380206f35d208b4436006021d03411c41ac00c055a585a0b83580196c360206822d3003012e5c290b44360065b01035d208b4c00c04ba1c822d10d801aa81ae9485a21b0000186c040d047150000301035d208e2a00c043970822d12d801807521cb44306b00206822d154580d6
  | 6, 9, 2 => 0x60206822d10c14c000060206873883540180b24f1044306b003013e4116886286006020682389381ac00c040d045a2181d8019865208501706b003010e51208b44360040d985a218a02ec00c055a065a2182580180ab274501706b003010e582910443600602b0822d10c1ac00c04f206a64110d8019f5c290b44b21b003017e81a08bc436
  | 6, 9, 3 => 0x6f300ca411681ac0081bcd0e5a21835801a981a08b44b21b0033f0341178b44360060296822d10c1ac00cb60206872d0358018087208b4431cb00300e55c290b44360060194822d10c02c008b208b44314061801985c291044b21b003010e72a08b44360067d70a4389681ac00e6ef30103411698018081a08e21006b003012481a08b4436
  | 6, 9, 4 => 0x40d4c82388a02ec00c04f1d4822183580180bf5d6064306b003010e45208b4436006020682388781ac00cc2e14882388358018091485045a0bb00300be52258b41760060206b8411c496c00c043904712d0a18018090a08e25a0bb002590341168ac0d60065e06822d10c1ac00c043948872d10d8018081a08e24306b0030121411c4500d6
  | 6, 9, 5 => 0x40d04642185c1ac00c040d2c822d0b1801bc81ae9485a21b003010e5c274b44360061206822d10c1ac00d4c0d04712d0358018066a08b44306b003016481ae8b4436006021cb84ea0886c00c040d48822d90d8018081a08b445143003013c62208860d600003010e4116858a00c05914c822d10d8018081a08ea5a21b0036d809e208860d6
  | 6, 9, 6 => 0x67eeb032d10c1ac00c04396c822d10d80000c055a1c5a21a80300ea53208b44360000301036616886a00c05d570a62d10d8018075208b44316300301035c21cb42c60060206823b9c450c00c0439045a21845801806521cb4280bb0030103411c4cc0d60060287034105c1ada3962e1045a1405dc019881a08bc5a21b00379865c291045a6
  | 6, 9, 7 => 0x65b013c81a081ac00de40d0471140358019f81a74861706b00200822d10c500d600601ca822d0a02ec00c040d88b021835800ea411c4501706b0030122411688628600439045a2b10c50c00c04b170a6521698012141168ac430bb0030116411c45017600602ae872d0a02ec00c040d48823880580180962e1485a16300300c453208b4436
  | 6, 9, 8 => 0x5aa06a42d10c1ac0081ae104712b035801809640d045a06b003013c4e90c500d60073301214116886c00c05590471140358016a81a91044306b0030103409688617600602d6b85316886c00cc5d6065a218358018081a1cb44b0bb00206822d10c7c0d60067d94b82d10c1ac009e40de6822183580180bf439044306b0038103411c4860d6
  | 6, 9, 9 => 0x6025d0e5c208b4c00c0445045a2183580196c040d4c822d3003010356a08e20d60065b01034116858c00cc32970822183580180974b206822d30030103411c4660d600662069d2185c1ac00c0559709d21835801808bc59045a143003310e5c2908617600003010353208e2a00c04861c822d05d80000c040d0471162803312c5c290500d6
  | 6, 9, 10 => 0x3e570822d10c1ac00cc40d94280b835801809f4f1045a21b00301164e96886286006022c9d4110c50c00cc2e168a4218358018081a58b43006b0033f035c290964360067d70a42d10c1ac00c04b170b02d035b010368208b4430bb8022c822d158500d60067e1c822d10c1ac00c0485045a2705d8010379a99045a21b0039b8081a08e20d6
  | 6, 9, 11 => 0x65b00ea411681ac00de60206ca41035801a981a08b44306b003010365168860160066206b85212c86c00006020a822d10d4018081b29044300b003012452208b40d6006aa06ba4116886c00cc2e148822183580000c03a9047106a803310e41168860d6006021c822d10c50c00c05c5945a218358018090a08b4430bb003017165208860d6
  | 6, 9, 12 => 0x4b1e6b8521681ac00d5c0d045a218358018681a08bc5a21b000014881968860d5006021d03411c450c00c040d70823883580180ab4b0b4280bb0037d86c040d045a6006d9e6822d10c1ac0079ba9045a218358018090c0d04710bb0030d8090a08b44360060242ba4116886c00de60206ca2d0358018081a08b44315300301569e290860d6
  | 6, 9, 13 => 0x60206822f16896c00c040d0471270a1801bcc340d70a42d30030103411a8860d60067e06823890c1ac00de61a06b8522098013c99208b44306b0030103411c41a0860060242822d10c52c00d640d045a218358018072208b42806b60206be53a08b44370068e06822f16886c00df6f206822d10d80180872c1045a21b00331035c290e20d6
  | 6, 9, 14 => 0xc04850e5a2183580180b7c0d047106b003010360a08e20d60040d7682388a01ac00c039570822d10d801bcc0439045a0bb0030103411c450106006022c822d0a01ac00de4f1045a21835801034e984862806b001de822d10c2e0d6
  | 7, 0, 0 => 0x60206be41168860d7006f206b852168860d70060206822d10c300d7006f206b852208860d700602c9035c168860d700602c9035c208860d70060206822d10c440d70060206822d1382e0d70060170a441168580d70060206aa41168860d70060170aa41168861770060206ca2d10c50177c040d76a44116886288002f948822d10c2e0d70060206ca4110c5017700733010341168860d7
  | 7, 0, 1 => 0x331035c290860d60060206822d10c520d7c04b170a44116850178006020682331682e0d7006022ca441168862870060206ba52168862870068f010341168860d70061b010341168860d70060206c45c208860d70060206ba41168860d70060206822d10c5c0d7000033f035c290860d600602acb852208860d70060206b852238860d70060206822d10c2e0d70060242822d0a02e0d7
  | 7, 0, 2 => 0x602ad035c290860d7007330103411688628700003798081a08b40d600602fd034110c2e0d700003010341168860160060206b852168580d70040d045a2b10c501770060206b852208580d70060242b841168860d700602d0a441168860d70064e06822d10c500d7006021d035c290b4437006021d035c291044370073700b852208b443700602ac822d0a02e0d70060206823896850177
  | 7, 0, 3 => 0x66206822d10c2e0d700602acb841168860d70060206822d10c501770060190b852168860d7002e948822d10c50177006f206b841168860d70060278822d10c500d700003010343968501760060206822d13850177006022d0341168860d70067e06822d10c2e0d70060206a441178b44370060206a641168860d70060170a641168861770060206822d10c580d7006021d034116850177
  | 7, 0, 4 => 0x60206872d10c500d7006ff010341168860d700602d70352168860d700602d10352168860d700602d70352208860d700602d10352208860d70060206822d10c522870073701035c290b44370073701035c2910443700602ad032d0a02e0d70060206822d10c400d70061b010341168862870060206ba411688628700602eb0352168860d70060206822d150860d70060170a44b16850177
  | 7, 0, 5 => 0x60279034110c500d70060170a441168964370060206b853168861770060206b841168580d70060194822d0a02e0d70040d70a44710c2e0d70040d7c822d10c2e0d700737010341168501770040d045a218882e0d70040d04612d10c500d70040d54822d10c2e0d7006021ca441168860d7006021d035c208b443700000018087208b44350064f010341168861770000300ba52208b4436
  | 7, 0, 6 => 0x30121411682e0d6006022d0341168862870040d045a218a02a0d70060206a641168862870060206822d10c58287c040d70a741168862880060170a4411c4b40d70060206822d12c2e0d70040d045a218a42e0d700602ad035c168860d70060206a4411c4860d70060206c85c290860d70040d74a42d10c501770068e06822d10c2e0d700602fd034110c501770061a06822d10c2e0d7
  | 7, 0, 7 => 0x602d70341168860d700602d10341168860d70060194b841168860d700602069d2d10c2e0d700602069d4110c2e0d7006021cb852168861770060206b852184500d70073701035c208b443700602590352208b40d70060258b852168500d700601d4822d10c500d70000301035d290b443600602eb0341168860d7c040d70a441168862c8002e148822d158860d70066206822d10c50177
  | 7, 0, 8 => 0x40d045a218a0301770060206b852208e20d7004f1045a218a02e0d7006a606a441168860d70060206b852168964370060206b85220896437006021ca441168862870040d045a218b02e0d70060170a441168860d70040de6822d10c500d70060242a441168861770065b010341168500d70060206ca2d0a02e0d70060206ca410a02e0d7000030103411c4500d60060170b452168860d7
  | 7, 0, 9 => 0x3013c41168860d6006fe06822d10c2e0d70040d70a42d158860d70040d045a218a4501770060206822d15c860d70040d70a441158860d70060206822d10c1a05700602068238968860d70060206c85c168860d70068e06822d10c501770040d74822d10c50177006022ca441168500d7006022c822d10c2e0d70040d045a2a10c2e0d7002ed48822d10c500d70060206b8521c4b40d7
  | 7, 0, 10 => 0x60206822d138860d7004f20682218a02e0d700602069d2d10c5017700602069d4110c501770060206b852168860d70060206b852208860d7006021d0341168860d7006021cb841168861770040d045a2b0a02e0d700602fcb852208860d7000030d8081a08b44360000301035d208b44360060206b85a290860d70060206ca5c168860d70060206ca5c208860d70040d0e5a218a02e0d7
  | 7, 0, 11 => 0x60206822d0a02e0d70060206b8411c4b40d70060206822d0a0300d70040d4c822d10c501770060206822d10c3c0d70066170a441168860d70060206b841168964370060170a44b168860d70060242822d10c500d70060206c152208860d70060206b852198861770060206822d10c200d70067d70a441168860d70060170b441168860d700733010341168500d700003010343968860d6
  | 7, 0, 12 => 0x60206a443968501770060206ad41168860d700602fd035c290860d70060206822d10c660d700003010353208b443600003010341168862c6c040d94822d10c501780040d70822d158860d700602ac822d10c500d7006f206822d10c500d7006f3010352208b40d7003a9045a218a02e0d700003013c81a08860d6006022c822d10c501770060206a4411688601700602068233168860d7
  | 7, 0, 13 => 0x66206b852168860d70066206b852208860d7006021d0341168862870060206b841168860d700602430341168861770068d70a441168860d70061970a441168860d700003012c5c290b40d60067e06b852168860d70000300ea41168860d60067e06b852208860d70060206b85a208860d70065a06822d0a02e0d700737010341168860d70064f0103411682e0d7000020682388a02e0d6
  | 7, 0, 14 => 0x60206822d0b0500d700003010e52208b44360060206822f168861770000206f341168860d60066300b852208860d700602df0341168860d70060206c141168860d70040d76822d10c500d7000032d8081a08b40d60060206822d10c501070060206822d1388628700000018081a08e20d50060206822d10c1a0870067f00b852168860d700602fd03410a02e0d70060170a441168960d7
  | 7, 0, 15 => 0x61a06b852168860d70068e06b852208860d70061a06b852208860d7006020687411685017700602fd035c208860d7002e148822d10c580d70060170a44e968860d700602eb032d10c2e0d70060170a44ea08860d7002e14e822d10c500d7c040d70aa41168861780060206822d150500d70066206822d0a02e0d700602ad032d10c500d7006022d0341168500d7006a7010341168860d7
  | 7, 1, 0 => 0x66206b841168860d70060206822d12c860d70040d04662d10c2e0d70040d70a44510c500d70066301035c290860d70067e06b841168860d70067f01035c290860d70060194822d10c500d70060206b852168960d700485045a218a02e0d70060206b852208960d70060242a4411682e0d7006021c822d10c2e0d700737010341168862870068e06b852168860d70060206822d10c36177
  | 7, 1, 1 => 0x602069d2d0a02e0d70060206ca4110c500d700003015641168860d600602069d410a02e0d7006021cb8521685017700003790341168860d6006025903411682e0d700602eb032d10c501770040d70a42d10c580d70040d70a44110c580d70060206a741168860d700559045a218a02e0d700003012141168860d60060206a4411c4500d70060206823890c2e0d70061a06822d0a02e0d7
  | 7, 1, 2 => 0x60206b052208860d70061b010352208b44370060206ba52208b44370060206b8411c42e0d7006a606822d10c2e0d70060206b841168960d70066170a44110c2e0d7006021c822d10c501770060278a441168860d70068e06b841168860d70060206b8521982e0d70061a06b841168860d70067d70a42d10c2e0d70060170aa41168860d7c040d70a44b168501780060206ca2d10c500d7
  | 7, 1, 3 => 0x73606822d10c501770060206822d10c220d70060206b84e968860d70060206b84ea08860d700003010341168580d600602068a41168860d700602068238968500d70060206823890c501770060206a443968860d70060206822d10c720d70060206822d12c86287006022c822d0a02e0d70040d045a2a0a02e0d700003010e81a08b44360055a065a218a02e0d70060206a241168860d7
  | 7, 1, 4 => 0x6022cb841168860d70060206a441168862c70060170a441178b44370060170a641168860d70066206b85210c2e0d7006021cb84116850177006024303411682e0d7006025903411685017700602790352208860d70040d70822d10c580d70067e06b85210c2e0d700329045a218a02e0d70060206a741168862870040d045a2b10c500d70060206b641168860d700003015681968860d6
  | 7, 1, 5 => 0x602d6b852208860d70060206822d10c2e0170040d70a43090c500d70060206b041168860d70060188a441168860d700601d4a441168860d70060206b8411c45017700602eab852168860d7006a606822d10c501770066170a44110c501770000300ca41168860d60060206822d10c500d700602c8a441168860d70040d4882388a02e0d7000039b8081a08b44360060206a652208b4437
  | 7, 1, 6 => 0x60206822d10c260d700602790341168860d700602fd034110c500d70060206b852178b44370060206b853168860d70060206b852208bc437002e154822d10c2e0d70040de6a441168860d70040d945a218a02e0d70065b010352208b40d70040d9482218a02e0d70064f010341168860d700003010352208e20d600602068741168860d700602d6b852168860d7006f30103411682e0d7
  | 7, 1, 7 => 0x60258b852208b40d70066206822d10c500d70060206822f1685017700003010e41168861760040d04712d0a02e0d70060206c452168860d70060174a44116886177006022cb841168862870067e06822d10c500d700602eb035c290860d70060170a641168862870040d045a2590c501770066206b85210c5017700003010365168860d600003010365208860d6006017ca44116886177
  | 7, 1, 8 => 0x206822d158860d60040d045a218a0300d7006021c822d0a02e0d7006a570a441168860d70040d045a270a02e0d70060242a441168860d700602068230968860d7000030103411c4b40d60073206822d10c500d70062f010341168860d70060206822d10c600d7006f30103411685017700602d6b841168860d700602eb032d0a02e0d70000301034116896436006021cb852168860d7
  | 7, 1, 9 => 0x6020682388a02e0d7006db010341168860d70060206ea41168860d700602eb035c168860d70060206822d10c2a0d700602aca441168860d70060206822d12c500d7006f206a441168860d70068e06822d10c500d700602c90341168860d70061a06822d10c500d70060206ba52168861770060206822d10c320d70060206b853168862870060206b841178b44370040d045a218a02e0d7
  | 7, 1, 10 => 0x60206b852198860d70062f01034116886287005fa0682218a02e0d7006a606b852168860d7006a606b852208860d700602069d2d10c500d7006021d0352208b443700602069d4110c500d7006021cb85216886287006021cb841168860d700602590341168860d70060206822d10c1a03700003010341168860d60060259035c290b40d70060259035c291040d70060206c441168860d7
  | 7, 1, 11 => 0x60206ba4116886177006022c822d10c500d70060170a4411688601700602ad0352168860d70066170a4410a02e0d70060176a441168860d70060206be41168861770060206b8411c4860d70060206822d10c301770060278822d10c2e0d7002e14c822d10c501770040d045a218b0500d700602068230968862870060206a441168580d70060206aa41168861770060206f341168860d7
  | 7, 1, 12 => 0xd4c0d48822d10c501780060194a441168860d700003310341168860d60064e06822d10c5017700737010352208b44370060259035c208b40d70060170a443968501770062e06822d10c2e0d70060206872d10c2e0d7000033f0341168860d60000300b853208b443600602068e41168860d70060190a441168860d7006f300b852208b40d700003017e81a08860d60061b01034116886177
  | 7, 1, 13 => 0x6f301035c291040d7006022cb841168500d70060206b852168860170060206b852208860170060206a641168861770060206822d10c581770040d045a258a02e0d70060206822f168860d700602deb841168860d70066206b8520a02e0d7006a606b841168860d70060279034110c2e0d70040d70a62d10c50177006021cb8411688628700602430341168860d70060242b84116886177
  | 7, 1, 14 => 0x60206ca52208860d70060206822d10c6a0d700003010341168960d600003470341168860d60060258b8521682e0d7000030d0341168860d6006f3010341168860d70060206b856a08860d700601d4822d10c2e0d70000301035c298b44360060206822d150861770060176a4411688628700602ad0341168860d70060206c852208860d70060278822d10c50177006f301035c290b40d7
  | 7, 1, 15 => 0x602df035c168860d700602df035c208860d7006021ca441168861770040de6822d10c2e0d70040d70a43310c2e0d70060206822d10c1a0070065b0103411682e0d70060206822d10c360d70062e06822d10c50177c045970a441168862880060206872d10c50177000030103411c42e0d6006ff010341168861770040d3a5a218a02e0d70060206ca52168860d70040d3a82218a02e0d7
  | 7, 2, 0 => 0x6020696411685017700003010e41168501760060206c841168860d7006f301035c208b40d70060206b841168860170000206822d10c580d60060206822f168862870040d1c822d10c2e0d70060206a4411c4b40d70060206bb41168860d70060279034110c5017700459045a218a02e0d70060206a441168964370000301034e968860d60000301034ea08860d600003010e5c290b4436
  | 7, 2, 1 => 0x6021c822d10c500d70065b010341168501770060242822d10c2e0d70040d045a2710c500d7000030103411c4501760060206823f168860d70062f010341168500d70060206b452168860d70060206ca41168860d70060258b8521685017700601d4822d10c501770060206b8439685017700602eb032d10c500d700003011641168860d60040d48822d158860d70060170a741168860d7
  | 7, 2, 2 => 0x60170a74116886287c040d7ca441168861780064e06822d0a02e0d700602ac822d10c2e0d70060206bb41168862870060206822d0a42e0d70060206823890c500d70060170a443968860d7006f206822d10c2e0d700003010e5c208b44360060206b852228860d70060170b052208860d70061b00b852208b44370060174b852208b44370060206a441168860d700602068230968500d7
  | 7, 2, 3 => 0x60206b858290860d70061b01035c290b44370060206ba5c290b44370067e06a441168860d70067d70a42d10c500d70061b01035c291044370060206b441168860d70060206ba5c291044370060170a652208b44370060170a441168862c7006021d0341168861770060242b8411682e0d700602590341168500d70060278b852168860d700602fd0352208860d70000301164116886286
  | 7, 2, 4 => 0x5d6065a218a02e0d70061b010341168501770060206822d10c1a017c048570a4411688617800602068233168861770060170b041168860d700602ad032d10c2e0d70060206b8411c4500d70060206822d0a0301770060278822d0a02e0d7006a606822d10c500d70066206a441168860d70040d045e2d10c501770066170a44110c500d70060242822d10c501770060206822d0b02e0d7
  | 7, 2, 5 => 0x60206b852208862c70060194822d10c2e0d700439045a218a02e0d70060206822d158860d7d1c0d70822d10c5017800737010341168861770062e06822d0a02e0d70060279035c290860d70060206872d0a02e0d7003cd70a441168860d7006ff0103411682e0d700003010341178b44360065b00b852208b40d700602ac822d10c501770060206822d0a450177006f206822d10c50177
  | 7, 2, 6 => 0x601d4b852208860d7006027903410a02e0d70060206a441168960d70066206b85210c500d7006017ca441168860d70068e06a441168860d700602c8b852168860d70061a06a441168860d700602fd0341168860d70060278b841168860d700602c8b852208860d700003017581968860d60060206b853290b44370067e06b85210c500d70060206b852168862c70060206b85329104437
  | 7, 2, 7 => 0x602ad032d10c501770065b01035c291040d70060258b852168860d70060206b843968860d700602069641168860d700003010e41168860d60060206b858168860d70040d0471218a02e0d70060206a4411c42e0d70060188b852208860d7006db00b852168860d70060174a441168860d70061b01035c208b443700601d4b852168860d70060206ba5c208b4437006db00b852208860d7
  | 7, 2, 8 => 0x40d48822d10c580d70065b010341168860d70060206ca2d10c2e0d70060206ca4110c2e0d7000030103411c4860d6006f3010341168500d700601d4822d0a02e0d70060206a44e968860d70060206822d10c500170060206a44ea08860d70040d4e822d10c500d70040de6b852168860d70060206822d150501770040de6b852208860d70065b01035c290b40d70060206b852184860d7
  | 7, 2, 9 => 0x60206822d10c1c0d700601d4b841168860d7000033eb852168860d60067f010341168860d70060206822d12c86177006f170a441168860d70040d7082388a02e0d700003012c81a08b40d60060206c45c290860d7006022ca441168860d70060206ba52168860d70060206b853208b44370060206b841168862c70060194822d10c50177006021ca441168501770060279035c208860d7
  | 7, 2, 10 => 0x602069d41168860d7006021cb852208b44370040de6b841168860d70060206b852184862870040d045a2b10c2e0d70065b01035c208b40d70000301035c208e20d600003530341168860d60040d14822d10c500d70000330b852208860d600663010341168860d700003010e411688628600003012141168861760060206a4411c450177006020682389682e0d70060174a44116886287
  | 7, 2, 11 => 0x3011641168500d6
  | 8, 0, 0 => 0x60206a44116886280bc00206b84116886280b83600000c040d045a1405c1ae000060206b852168860d70000301035c291044306b803010352208b4430b836001035c290b4431405c1b00081ae14882218a02e0d80000300b852208b44306b80301035c208b44314036000b852208b4431405c1b000c040d70a42d10c500d80060206b852208862806c000018081a08b4431405dc01805c291045a218a01b0000060206822d10c2e0d7
  | 8, 0, 1 => 0x60206b84116886280bc00206a44116886280b8360018081ae1485a218a02f000c040d70a44110c501780060206b841168861706c003010352208b44314036001805c291045a218a02f000c040d70a42d10c2e0d80060206b852208861706c00300b852208b4430b836000000060206822d10c1ac000040d045a218a02e0d70060206b852208b44306c000018081a08b44314035c018081a91045a1405c1b0000060206b841168860d7
  | 8, 0, 2 => 0x60206b852208b4431405e4018081ae1045a1405c1b000c040d045a218a02e0d80060206b852168501706c00301035c29104280b836001805c291045a1405c1b0000060206a441168860d7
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
  | 0, 0 => 0x7fffffffc000000000000000000000000000001ffc007ff0000000000000000000000000000007ff000000000000000000000000000000000000003fffff000000000000000000000000000000000ffe000000000000000000000000000000000000007ff000000000000000000000000000000000001ffc00000000000000000000000000000000000000
  | 0, 1 => 0x3ffffffffffc000000000000000000000000000000000000000000000000000000000000000003ffffffffffc000000000000000000000000000fffffffffff0000000000000000000000000003fffff001ffc000000000000000000000000000ffe003fffff0000000000000000000000000003ff800001ffc000000000000000000000000000ffe00000000
  | 0, 2 => 0x7fffffffc000000000000000000000000000001ffc00000fffffffffff00000000000000000007ff000000000000000000000000000000000000003ff800fffffffffff0000000000000000000000ffe000000000000000000000000000000000000007fffffffffffff0000000000000000000000001ffc0000000000000000000000000000000000000000000000000
  | 0, 3 => 0x3ff800000003ffffffffffc0000000000000000ffe000000000000000000000000000000000000007fffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000001fffffffffffffffffff
  | 0, 4 => 0xfffffffffffffffffffffffffffc00000000003ff800001ffffffff0000000000000000000000ffe000007ff000003ffffffffffc00000000003ff800001ffc000000000000000000000000000ffe00000000000003ffffffffffc00000000003ff800000000000000000000000000000000000001ffc00000000003ffffffffffc00000000000007ff0000000000000000000000
  | 0, 5 => 0x3ffffffffffc0000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffc00000000003ffffffffffffffff0000000000000000000000fffffffffff0000000000000000000000000003fffffffe000000000000000000000000000000ffffffff800000003ffffffffffc00000000003fffffffe0000000000000000000
  | 0, 6 => 0xfffffffffff000000000000000000000000000000000000000000000000000000000000000000fffffffffff00000000000000000000000000000000000000000000001ffc0000000000000000fffffffffff000000007ff0000000000000000000000001ffc00000001ffc000000000000000000000000000
  | 0, 7 => 0x3ff800ffffffffffffffffffffffffe00000000fffffffffff001fffff800fffffc007ff000003fffffffe003fffff001fffff800fffffc00000ffe003ff800001ffc00000fffffffffff000003ff800ffe000007ff000003ff80000000000000ffe0000000000000000000fffffffffff000003ff800000000000000000000000000000000000001ffc000000000000000000000000000
  | 0, 8 => 0x3fffff0000000000000000000000ffe00000000fffffc0000000000000000000000007ff000003fffff0000000000000000000000001ffc00000fffffc000000000000000000000000000000003fffff000000000000000000000000000000000fffffffffffffffffffffffffffffffff000003fffff000000000000000000000000000000000ffe003fffffffffffffffffffffffffff
  | 0, 9 => 0x3fffff000000000000000000000000000000000fffffc00000001ffffffff00000000000000003fffff000000007ff0000000000000000000000fffffc000000000000000000000000000000003fffff00000000000000003ffffffffffc00000fffffc0000000000000000ffe000007ff000003fffff00000000000000003ff80000000000000fffffc0000000000000000001ffc00000
  | 0, 10 => 0xfffffffffffffffffffffffffffffffff000003fffffffffffffffffffffc0000000000000000fffffffffffffe0000000000000000000000003fffffffe000007ff000003ffffffffffc00000ffffffff800001ffc00000ffe00000000000003fffffffe000007ff0000000000000000000000ffffffff8000000000000000000000000
  | 0, 11 => 0xfffffffffff0000000000000000000000000003ff800001ffc000000000000000000000000000ffe00000000000000000000000000000000000000000001ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff
  | 0, 12 => 0xffffffffffffffffc0000000000000000000003fffffffe000000000000000000000000000000ffe000007ff0000000000000000000000000003ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffc000000000000000000000000000001ffc0000000000000000
  | 0, 13 => 0x3ff800ffe000007ff000003ff80000000000000ffe000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff0000000000000000000000001ffc00000001ffc000000000000000000000000000
  | 0, 14 => 0x3fffff000000007fffffffc0000000000000000fffffc00000001ffc0000000000000000000003fffff00000000000000003ffffffffffc00000fffffc0000000000000000ffe000007ff000003fffff00000000000000003ff80000000000000fffffc0000000000000000000000007ff000003fffff000000000000000000000000000000000fffffc000000000000000000000000000
  | 0, 15 => 0x1ffc00000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffc00000ffffffffffffffffffffff00000000000000003fffffffffffff8000000000000000000000000ffffffff800001ffc00000ffe00000000000003fffffffe000007ff0000000000000000000000ffffffff8000000000000000000000000
  | 1, 0 => 0x7ff00000000000000003ffffffffffc00000001ffc0000000000000000ffe000007ff000000007ff00000000000000000007ff001ffc00000001ffc0000000000000000000003fffff000000007ff0000000000000000000000001ffc00000001ffc0000000000000000000000007ff000000007ff0000000000000000000000000000000000000000000000000000000fffffffffff
  | 1, 1 => 0x7ffffffffffffffffffc00000001ffc00000001ffffffffffe00000000000000007ff000000007ffffe000007ff00000000000001ffc00000001fffff80000000000000000000007ff000000007ff0000000000000000000000001ffc00000001ffc00000001ffffffff000000007ff000000007ff000000007ff00000000000001ffc00000001ffc0000000000000000000000007ff
  | 1, 2 => 0x3ffffffffffffffffffffffffffffffffc00000fffffc0000000000000000000000007ff000003fffff0000000000000000000000001ffc00000fffffc000000000000000000000000000000003fffffffe000007ff000003ffffffffffc00000ffffffff800001ffc00000ffe000007ff000003fffff0000000000000000000000001ffc00000001ffc0000000000000000000000007ff
  | 1, 3 => 0x3fffff000000000000000000000000000000000001ffc0000000000000000fffffffffff000000007ff0000000000000000000000001ffc00000001ffc000000000000000000000000000000000007ff000000000000000000000000000000000001ffc0000000000000000000000007ff000000000000000000000000000000000001ffc00000000000000000000000000000000000000
  | 1, 4 => 0x1ffc00000000003ffffffffffc00000ffe000007ff00000000000ffe000007fffffffffffff001ffc00000000003ff800001ffc00000fffffc007ff00000000000ffe000007ff000003ff800001ffc0000000000000000000003ffffffffffc007ff000000000000000000000000000000000000003fffff0000000000000000000000001ffc00000fffffc0000000000000000000000007ff
  | 1, 5 => 0x1fffffffffffffffffffffffffffffffffffc007fffffffc00000ffe000007fffffffffffff001ffffffff000003ff800001ffc00000ffe000007fffffffc000000000000000000000000000001ffc00000ffffffffffffffffc00000ffe000007ff000003fffffffe000007ff000003ff800001ffc00000ffe003fffff001fffffffffffffc007ff000003ff800fffffc007ff000003ff800
  | 1, 6 => 0xffe0000000000000000000000003fffffffffffff800000000000000000000000000000000000001ffc007ff000003ff800001fffffffffffffc007ff001ffc00000ffe000007ff000003fffff001ffffffff000003ff800001fffffffffffffc007fffffffc00000ffe000007ff000003ff800001ffc00000000003ff800001fffffffffffffc007ff00000000000ffe000007ff000003ff800
  | 1, 7 => 0xffe00000000ffffffffffffffffc007ff000003ff800000003fffffffe003ff800001ffc00000ffe00000000fffffc007ffffe003fffffffffffff800000003fffff001fffff800001ffc00000ffe00000000001ffc007fffffffc007ff000003ff800000000007ff000003ff800fffffffffffffe00000000001ffc00000ffe000007ff001fffff800000000007ff000003ff800001ffc00000
  | 1, 8 => 0xffe003fffff001ffc00000ffe003fffffffffffff800fffffc007ff000003ff800001ffc00000ffe00000000001ffc00000ffe003fffffffffffff800000000007ff000003ff800001ffc00000ffe003fffffffffffffffffffffffffffffffffff800fffffc007ff000003ff800fffffffffffffe003fffff001ffc00000ffe000007ff000003ff800fffffc000000000000000000000000000
  | 1, 9 => 0xfffffc00000fffffffffffffffffffffffffffffffff000003ffffffffffffffff001fffff800fffffc00000001fffffffffffffc007ffffe003fffff000000007ffffe003fffffffffffffffffffffc00000001fffff800fffffc007fffffffffffff000000007ffffe003fffff001fffff800ffe000007ff001ffc00000ffe003fffffffffffff800001ffc007ff000003ff800001ffc007ff
  | 1, 10 => 0xfffffc00000fffffffffffffffffffffffffffffffff000003ffffffffffffffffffffffff800fffffc00000001fffff800ffffffffffffffffffffff000000007ffffe003fffff001fffff800fffffc00000001fffff800fffffc00000000003ffffffffffc007ffffe003fffff001fffff800fffffc00000ffffffffffffffffc007ffffe003fffff000003fffffffe003fffff001fffff800
  | 1, 11 => 0xfffffc00000001fffff800fffffc00000000003fffffffffffffffffffffffffffffffffffffffffffc007ff001fffff800ffffffffffffffffffffff001ffc007ffffe003fffff001fffffffffffffc007ff001fffff800fffffc00000000003fffff000000007ffffe003fffff001ffffffffffffffff800fffffffffffffffffffffffffffffffffffe003ffffffffffffffffffffffff800
  | 1, 12 => 0xfffffc007ff001fffff800fffffc00000ffe003fffff001ffc007ffffe003fffff00000000000fffffc007ff001fffff800fffffc00000000003fffff001ffc007ffffe00000000001fffffffffffffc007ff00000000000fffffc007fffffffffffff001ffc0000000000000000001fffffffffffffc007ff0000000000000000000000000003fffff000000007ffffe003fffff001ffffffff
  | 1, 13 => 0xfffffc007ffffffffff800fffffc007fffffffffffff001ffffffffffe003fffff00000000000fffffc007ff001fffffffffffffc007fffffffffffff001ffc007fffffffffffff00000000000fffffc007ff001fffff800ffffffffffffffffffffff001ffc007ffffe003fffff001fffffffffffffc007ff001fffff800fffffc007ffffe003fffff001ffc007ffffe003fffff001ffc00000
  | 1, 14 => 0x3ffffffffffc000000000000000000000000000ffe00000000000000000000000000000000000000000001ffc00000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffc007fffffffffffffffffffffffffffffffffff001fffffffffffffffffff001ffffffff
  | 1, 15 => 0x3ff800000000007ff000003ffffffffffc00000ffe00000000001ffc00000ffe00000000000003ff80000000000000000003ffffffffffc00000ffe0000000000000000000ffe00000000000003ff8000000000000000000000000001ffc00000ffe000000000000000000000000000000000003ff800000000000000000000000000000000000001ffc000000000000000000000000000
  | 2, 0 => 0x3ff800ffe000007ff000003ff800ffe00000000ffe003ff800001ffc00000ffe000007ff000003ff800ffe000007ff000003ff800001ffc00000ffe003ff800001ffc00000ffe00000000000003ff800ffe000007ff000003ff80000000000000ffe003ff800001ffc0000000000000000000003ff800ffe00000000000003ffffffffffc00000ffe003ff80000000000000ffe00000000
  | 2, 1 => 0x3ff800ffe000007ff000003ff80000000000000ffe003ff800001ffc00000fffffffffff000003ff800ffe000007ff000003ffffffffffc00000ffe003ff800001ffc00000fffffc007ff000003ff800ffe000007ff000003fffff001ffc00000ffe003ff800001ffc00000fffffc00000000003ff800ffe000007ff000003ff800fffffc00000ffe003ff800001ffc00000ffe003fffff
  | 2, 2 => 0x3ff800ffe000007ffffffffffffffffffc00000ffe003ff800001ffffffffffe00000000000003ff800ffe000007ffffe003ffffffffffc00000ffe003ff800001fffff800ffe00000000000003ff800ffe000007ff001fffffffffffffc00000ffe003ff800001ffc007ffffe00000000000003ff800ffe000007ff000003ff80000000000000ffe003ff800001ffc00000fffffffffff
  | 2, 3 => 0x3ff800fffffc007ff000003ff80000000000000ffe003ff800fffffc00000fffffffffff000003ff800ffe003fffff000003ff80000000000000ffe003ff800001ffffffffffe00000000000003ff800ffe000007ff000003ff80000000000000ffe003ff800001ffc00000ffe00000000000003ff800ffe000007ff000003ffffffffffc00000ffe003ff800001ffc00000ffe00000000
  | 2, 4 => 0x3ff800ffe000007ff000003ffffffffffc00000ffe003ff800001ffc00000ffe00000000000003ff800fffffffffffffffffffffffffffc00000ffe003ffffffffffffffffffe00000000000003ff800fffffffffff000003ff80000000000000ffe003ffffffffffc00000fffffffffff000003ff800fffffffffff000003ff80000000000000ffe003fffff001ffc00000fffffffffff
  | 2, 5 => 0x3fffffffe000007ffffffffff80000000000000ffffffff800001ffc00000fffffffffff000003fffffffe000007ff000003ff800001ffc00000ffffffff800001ffc00000ffe00000000000003fffff000000000000000000000000000000000ffffffff800001ffc00000fffffffffff000003fffffffe000007ff000003ff800001ffc00000ffffffff800001ffc00000ffe00000000
  | 2, 6 => 0x7ff0000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000003ff800000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffff80000000000000ffffffffffffffffc00000ffe00000000
  | 2, 7 => 0x3ff800ffe000007ffffffffff80000000000000ffe003ff800001ffc00000fffffffffff000003ff800ffe000007ff000003ff800001ffc00000ffe003ff800001ffc00000ffe00000000000003ff800000000000000000000000000000000000ffe000000000000000000000000000000000003ff800ffe000007ff000003ffffffffffc00000ffe003ff800001ffc00000ffe00000000
  | 2, 8 => 0x7ff000000000000000000000000000000000000000000000000000000000000000000000003fffffffe000007ff000003ffffffffffc00000ffffffff800001ffc00000ffe000007ff000003fffffffe000007ff000003ff80000000000000fffffc000000000000000000000000000000003ff800fffffffffffffffffff80000000000000ffe003ffffffffffc00000ffe00000000
  | 2, 9 => 0x3fffff000000000000000000000000000000000fffffc000000000000000000000000000000003ff800ffe000007ff000003ffffffffffc00000ffe003ff800001ffc00000ffe000007ff000003ff800ffe000007ff000003ff80000000000000001ffc0000000000000000fffffffffff000000007ff00000000000000003ff800001ffc00000001ffc0000000000000000000000007ff
  | 2, 10 => 0x3fffffffe000007ff000003ffffffffffc00000ffffffff800001ffc00000ffe000007ff000003fffffffe000007ff000003ff80000000000000ffffffff800001ffc0000000000000000000003fffff00000000000000003ffffffffffc00000fffffc0000000000000000ffe000007ff000003fffff0000000000000000000000001ffc00000fffffc0000000000000000000000007ff
  | 2, 11 => 0x3fffffffe000007ff0000000000000000000000fffffc0000000000000000000000007ff000003fffff0000000000000000000000001ffc00000001ffc0000000000000000000000007ff000000007ff0000000000000000000000001ffc00000000000000000000000000000000000000000003ffffffffffffffff000003ff800001ffc00000ffffffff800001ffffffffffe000007ff
  | 2, 12 => 0x1ffffffffffe003fffff001ffc00000000000007ff000000000000000000000000000000000001fffff800ffe003fffff001fffffffffffffc007ffffe003ff800fffffc007ffffe003ff800001ffc00000000003ff800001ffc00000ffe000007ff000000000000000000000000000000000000003fffffffe000007ff000003ffffffffffc00000ffffffff800001ffc00000ffe000007ff
  | 2, 13 => 0xffe003ffffffffffc007ffffe003fffff001fffff800fffffffffff001fffff80000000000000ffe000000000000000000000000000000000003ff800ffe003fffff001fffff800fffffffffffffe003ff800fffffc007ffffe003fffff000003ff800000000007ff000003ff800001ffc00000ffe000000000000000000000000000000000000007ffffffffff800fffffc007ffffe003fffff
  | 2, 14 => 0xfffffc000000000000000000000000000000003fffffffe003fffffffffffffffffffffffffffffffffff800ffffffffffffffffffffffffe003fffffffe003ffffffffffffffff00000000000fffffc000000000000000000000000000000003fffffffe003fffffffffffffffffffffffffffffffffff800ffffffffffffffffffffffffe003fffff000000007ffffe003fffff001fffff800
  | 2, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe003fffffffffffffffffffffffffff00000000000ffffffff800fffffffffffffffffffffffffffffffff000003ffffffffffffffffffffffffffffffffc00000ffffffffffffffffffffffffe003fffff000003ffffffffffffffff00000000000
  | 3, 0 => 0xfffffc000000000000000000000000000000003fffff0000000000000000000000ffffffffffffffffc0000000000000000000003ff800000003fffff0000000000000000000000001ffc00000fffffc000000000000000000000000000ffe003fffff0000000000000000000000000000007fffffffc000000000000000000000000000000003fffff000000000000000000000000000000000
  | 3, 1 => 0xfffffc00000000003ff80000000000000000003fffff000000000000000000000000000000000fffffc000000000000000000000000000000003fffff000000000000000000000000000000000fffffc00000000000007fffffffc00000000003fffff00000000000000003ff80000000000000fffffc0000000000000000001ffc00000000003fffff000000000000000000000000000000000
  | 3, 2 => 0xfffffc000000000000000000000000000000003fffff000003ffffffffffffffffffffffffffffffffc00000ffffffffffffffffffffffffe003fffff000003ffffffffffffffff00000000000fffffc00000ffffffff80000000000000000003fffff000000007ffffe003fffff001fffffffffffffc00000001fffff800fffffc00000000003fffff000000007ff0000000000000000000000
  | 3, 3 => 0xfffffc007ff0000000000000000000000001ffffffff001ffc000000000000000000000000000fffffc007ff0000000000000000000000000003fffff000003ffffffffffffffffffffffffffffffffc000000000000000000000000000000003fffff0000000000000000000000ffffffffffffffffc000000000000000000000000000001ffffffff000000000000000000000000000000000
  | 3, 4 => 0xfffffc007ff000003ff800001fffffffffffffffffff001ffc00000ffe000007ff000003ffffffffffc00000000003ff800001ffc00000ffe003fffff00000000000ffe000007ffffffffffffffffffc00000000003ff800001ffc00000ffe003fffff000000000000000000000000000000000fffffc007ff0000000000000000000000001ffffffff001ffc0000000000000000fffffffffff
  | 3, 5 => 0xfffffc00000001fffff800ffffffffffffffffffffff000000007ffffe003fffff001fffff800fffffc007ff001ffc00000ffe003ffffffffffffffff001ffc007ff000003ff800001ffc007fffffffc00000001ffc00000ffe000007ff000003fffff000000007ff000003ff800ffffffffffffffffc00000001ffc00000ffe000007ff000003fffff000000000000000000000000000000000
  | 3, 6 => 0xffffffff800ffe000007ff000003ffffffffffffffffffe003ff800001ffc00000ffe00000000ffffffff8000000000000000000000000000003fffff001ffc007ffffe003fffff001fffffffffffffc007ff001fffff800fffffc00000000003fffff001ffc007ffffe003fffffffffffffffffffffc007ff001fffff800fffffc007fffffffffffff000000007ffffe003fffff001fffff800
  | 3, 7 => 0xfffffffffff000000007fffffffffffffffffffffffffffffc0000000000000000ffffffffffffffffffffff0000000000000000000000001fffffffffffffc000000000000000000000000000fffffffffffffe000007ff000003ff800001ffffffffffe003ff800001ffc00000fffffffffffffffffff800ffe000007ff000003ff800000003fffffffe003fffffffffffffffffffffffffff
  | 3, 8 => 0xfffffffffff001ffc00000ffe000007ff000003ffffffffffc00000ffe000007ff000003ff800fffffffffff000003ff800001ffc00000ffe003ffffffffffc0000000000000000000000007fffffffffffff0000000000000000000000001fffffffffffffc0000000000000000ffffffffffffffffffffff0000000000000000000000001fffffffffffffc000000000000000000000000000
  | 3, 9 => 0xfffffffffffffffffffffffffffc00000ffe003fffffffffffffffffffffffffff00000000000fffffffffffffffffffffffffffc00000000003ffffffffffffffffffe00000000ffffffffffffffffffffffffe000007ff000003ff800000003fffffffffffff800001ffc00000ffffffffffffffffffffffffe000007ff000003ff800000003ffffffffffc007ff000003ff800001ffc00000
  | 3, 10 => 0x3fffffffffffffffffffffffffffffffffff800ffffffffffffffffffffffffffffff800000003fffffffffffffffffffffffffff001ffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x200400801002004008010020040080100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080100200400801002004008010020040080100000000000000000000000000000000000000000801002004008010020040080100200400801
  | 0, 1 => 0x600c0180300600c0180300600c0180300600c01002004008010020040080100200400801002002004008010020040080100200400801002004000000000000000000000000000000000000000020040080100200400801002004008010020040080100200400801002004008010020040080100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 2 => 0xc0180300600c0180300600c0180300600c01800801002004008010020040080100200400801000000000000000000000000000000000000000008010020040080100200400801002004008010000000000000000000000000000000000000000080100200400801002004008010020040080100000000000000000000000000000000000000002004008010020040080100200400801002004
  | 0, 3 => 0x20040080100200400801002004008010020040000000000000000000000000000000000000002c0580b01602c0580b01602c0580b01602c0580a0140280500a0140280500a0140280500a014020040080100200400801002004008010020040048090120240480901202404809012024048090100200400801002004008010020040080100200380700e01c0380700e01c0380700e01c03807
  | 0, 4 => 0x280500a0140280500a0140280500a0140280500300600c0180300600c0180300600c01803006002004008010020040080100200400801002004000000000000000000000000000000000000000020040080100200400801002004008010020040000000000000000000000000000000000000000200400801002004008010020040080100200400000000000000000000000000000000000000
  | 0, 5 => 0x420841082104208410821042084108210420841002004008010020040080100200400801002003e07c0f81f03e07c0f81f03e07c0f81f03e07c0f01e03c0780f01e03c0780f01e03c0780f01e0300600c0180300600c0180300600c0180300600e01c0380700e01c0380700e01c0380700e01c0320640c8190320640c8190320640c8190320640c0180300600c0180300600c0180300600c018
  | 0, 6 => 0x180300600c0180300600c0180300600c018030040881102204408811022044088110220440881100200400801002004008010020040080100200208410821042084108210420841082104208410801002004008010020040080100200400801000080100200400801002004008010020040080100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 7 => 0x1d63ac758eb1d63ac758eb1d63ac758eb1d63ac5f8bf17e2fc5f8bf17e2fc5f8bf17e2fc5f8bf0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc0080100200400801002004008010020040080100000000000000000000000000000000000000000801002004008010020040080100200400801000000000000000000000000000000000000000700e01c0380700e01c0380700e01c0380700e0
  | 0, 8 => 0x1c0380700e01c0380700e01c0380700e01c0380708e11c2384708e11c2384708e11c2384708e11c0380700e01c0380700e01c0380700e01c0380708e11c2384708e11c2384708e11c2384708e11c0380700e01c0380700e01c0380700e01c03806a0d41a83506a0d41a83506a0d41a83506a0d4180300600c0180300600c0180300600c0180300758eb1d63ac758eb1d63ac758eb1d63ac758eb
  | 0, 9 => 0x1d03a0740e81d03a0740e81d03a0740e81d03a0730e61cc398730e61cc398730e61cc398730e61c0380700e01c0380700e01c0380700e01c0380710e21c4388710e21c4388710e21c4388710e21c2384708e11c2384708e11c2384708e11c2384700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e0
  | 0, 10 => 0x2004008010020040080100200400801002004007f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc3f87c0f81f03e07c0f81f03e07c0f81f03e07c0f81c2384708e11c2384708e11c2384708e11c2384700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e0
  | 0, 11 => 0x25e4bc9792f25e4bc9792f25e4bc9792f25e4bc9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b21642c8590b21642c8590b21642c8590b21642c80901202404809012024048090120240480901
  | 0, 12 => 0x27e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9d93b2764ec9d93b2764ec9d93b2764ec9d93b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b27e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9d93b2764ec9d93b2764ec9d93b2764ec9d93b25e4bc9792f25e4bc9792f25e4bc9792f25e4bc9592b2564ac9592b2564ac9592b2564ac9592b
  | 0, 13 => 0x2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3566acd59ab3566acd59ab3566acd59ab3566acb596b2d65acb596b2d65acb596b2d65acb596b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b
  | 0, 14 => 0x3de7bcf79ef3de7bcf79ef3de7bcf79ef3de7bcf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf01e03c0780f01e03c0780f01e03c0780f01e0
  | 0, 15 => 0x400801002004008010020040080100200400801002004008010020040080100200400801002003fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb
  | 1, 0 => 0x42a8550aa1542a8550aa1542a8550aa1542a8550a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a21442a8550aa1542a8550aa1542a8550aa1542a8550a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a21442885100a0140280500a0140280500a0140280500a01
  | 1, 1 => 0x43c8790f21e43c8790f21e43c8790f21e43c8790e21c4388710e21c4388710e21c4388710e21c4288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144388710e21c4388710e21c4388710e21c4388710b21642c8590b21642c8590b21642c8590b2164288510a2144288510a2144288510a2144288510b21642c8590b21642c8590b21642c8590b216
  | 1, 2 => 0x5febfd7faff5febfd7faff5febfd7faff5febfd7a2f45e8bd17a2f45e8bd17a2f45e8bd17a2f45c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e042a8550aa1542a8550aa1542a8550aa1542a8550a2144288510a2144288510a2144288510a2144288510a2144288510a2144288510a2144288511a2344688d11a2344688d11a2344688d11a234
  | 1, 3 => 0x7d6fadf5beb7d6fadf5beb7d6fadf5beb7d6fad9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ecfd9fb3f67ccf99f33e67ccf99f33e67ccf99f33e67ccf98a314628c518a314628c518a314628c518a314656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b
  | 1, 4 => 0x8c1182304608c1182304608c1182304608c1182084108210420841082104208410821042084108010020040080100200400801002004008010020040080100200400801002004008010020040002004008010020040080100200400801002004000000000000000000000000000000000000007feffdffbff7feffdffbff7feffdffbff7feffdf5beb7d6fadf5beb7d6fadf5beb7d6fadf5beb
  | 1, 5 => 0x1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc708e11c2384708e11c2384708e11c2384708e11c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e00bc1782f05e0bc1782f05e0bc1782f05e0bc1782c0580b01602c0580b01602c0580b01602c05808210420841082104208410821042084108210420040080100200400801002004008010020040
  | 1, 6 => 0x2004008010020040080100200400801002004000000000000000000000000000000000000004aa9552aa554aa9552aa554aa9552aa554aa9552a2544a89512a2544a89512a2544a89512a2543d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb2d65acb596b2d65acb596b2d65acb596b2d65acb596b2d65acb596b2d65acb596b2d65acb596b
  | 1, 7 => 0x13c2784f09e13c2784f09e13c2784f09e13c2784c0981302604c0981302604c0981302604c0981022044088110220440881102204408811022044008010020040080100200400801002004008010c2184308610c2184308610c2184308610c2184088110220440881102204408811022044088110020040080100200400801002004008010020040080100200400801002004008010020040080
  | 1, 8 => 0x3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566acd59ab1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc708e11c2384708e11c2384708e11c2384708e11c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e0
  | 1, 9 => 0x182304608c1182304608c1182304608c1182304600c0180300600c0180300600c0180300600c018c318630c618c318630c618c318630c618c318608c1182304608c1182304608c1182304608c1180300600c0180300600c0180300600c0180300600c0180300600c0180300600c0180300600c052aa554aa9552aa554aa9552aa554aa9552aa554a294528a514a294528a514a294528a514a294
  | 1, 10 => 0x3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d47a8f51ea3d47a8f51ea3d47a8f51ea3d47a8700e01c0380700e01c0380700e01c0380700e01bc3786f0de1bc3786f0de1bc3786f0de1bc3786c0d81b03606c0d81b03606c0d81b03606c0d8
  | 1, 11 => 0x63cc798f31e63cc798f31e63cc798f31e63cc796a2d45a8b516a2d45a8b516a2d45a8b516a2d45aab556aad55aab556aad55aab556aad55aab556a2d45a8b516a2d45a8b516a2d45a8b516a2d45a8b516a2d45a8b516a2d45a8b516a2d45a8b510a2144288510a2144288510a2144288510a2143d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb
  | 1, 12 => 0x7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ffbff7feffdffbff7feffdffbff7feffdffbff7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9fcbf97f2fe5fcbf97f2fe5fcbf97f2fe5fcbf97cef9df3be77cef9df3be77cef9df3be77cef9df0be17c2f85f0be17c2f85f0be17c2f85f0be17c0f81f03e07c0f81f03e07c0f81f03e07c0f818fb1f63ec7d8fb1f63ec7d8fb1f63ec7d8fb1f
  | 1, 13 => 0x7feffdffbff7feffdffbff7feffdffbff7feffdff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7feffdffbff7feffdffbff7feffdffbff7feffdff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe
  | 1, 14 => 0x80300600c0180300600c0180300600c018030060040080100200400801002004008010020040080100200400801002004008010020040080100200c0180300600c0180300600c0180300600c01801002004008010020040080100200400801001ffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff
  | 1, 15 => 0x80300600c0180300600c0180300600c018030060040080100200400801002004008010020040080300600c0180300600c0180300600c018030060040080100200400801002004008010020040080100200400801002004008010020040080100200c0180300600c0180300600c0180300600c01801002004008010020040080100200400801002704e09c1382704e09c1382704e09c1382704e0
  | 2, 0 => 0x80100200400801002004008010020040080100200c0180300600c0180300600c0180300600c0180100200400801002004008010020040080100200c0180300600c0180300600c0180300600c018010020040080100200400801002004008010020040080100200400801002004008010020040080300600c0180300600c0180300600c0180300600400801002004008010020040080100200400
  | 2, 1 => 0x80500a0140280500a0140280500a0140280500a00c0180300600c0180300600c0180300600c0180100200400801002004008010020040080100200c0180300600c0180300600c0180300600c018010020040080100200400801002004008010020040080100200400801002004008010020040080300600c0180300600c0180300600c0180300600400801002004008010020040080100200400
  | 2, 2 => 0x80f01e03c0780f01e03c0780f01e03c0780f01e0340680d01a0340680d01a0340680d01a0340680300600c0180300600c0180300600c018030060040080100200400801002004008010020040080300600c0180300600c0180300600c018030060040080100200400801002004008010020040080901202404809012024048090120240480901201c0380700e01c0380700e01c0380700e01c03
  | 2, 3 => 0x80100200400801002004008010020040080100200c0180300600c0180300600c0180300600c018010020040080100200400801002004008010020b41682d05a0b41682d05a0b41682d05a0b4168290520a4148290520a4148290520a4148290520841082104208410821042084108210420841081302604c0981302604c0981302604c0981302604408811022044088110220440881102204408
  | 2, 4 => 0x84308610c2184308610c2184308610c218430861042084108210420841082104208410821042083f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e0f41e83d07a0f41e83d07a0f41e83d07a0f41e8390720e41c8390720e41c8390720e41c8390720cc198330660cc198330660cc198330660cc198310620c4188310620c4188310620c41883106200c0180300600c0180300600c0180300600c01
  | 2, 5 => 0x9cd39a734e69cd39a734e69cd39a734e69cd39a70ce19c338670ce19c338670ce19c338670ce19c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c138200c0180300600c0180300600c0180300600c0180100200400801002004008010020040080100200400801002004008010020040080100200400
  | 2, 6 => 0xbd77aef5debbd77aef5debbd77aef5debbd77ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae80500a0140280500a0140280500a01402805009fd3fa7f4fe9fd3fa7f4fe9fd3fa7f4fe9fd3fa7c4f89f13e27c4f89f13e27c4f89f13e27c4f8
  | 2, 7 => 0xa5f4be97d2fa5f4be97d2fa5f4be97d2fa5f4be95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae90520a4148290520a4148290520a4148290520a0340680d01a0340680d01a0340680d01a0340680500a0140280500a0140280500a0140280500
  | 2, 8 => 0xc298530a614c298530a614c298530a614c2985300600c0180300600c0180300600c0180300600bd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5deba7f4fe9fd3fa7f4fe9fd3fa7f4fe9fd3fa7f4fe9dd3ba774ee9dd3ba774ee9dd3ba774ee9dd3b
  | 2, 9 => 0xc298530a614c298530a614c298530a614c2985300600c0180300600c0180300600c0180300600c0380700e01c0380700e01c0380700e01c0380700600c0180300600c0180300600c0180300600c0180300600c0180300600c0180300600c018030ae15c2b8570ae15c2b8570ae15c2b8570ae15c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614
  | 2, 10 => 0xc2b8570ae15c2b8570ae15c2b8570ae15c2b8570a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c2b8570ae15c2b8570ae15c2b8570ae15c2b8570a614c298530a614c298530a614c298530a614c2b8570ae15c2b8570ae15c2b8570ae15c2b8570a614c298530a614c298530a614c298530a614
  | 2, 11 => 0xe7dcfb9f73ee7dcfb9f73ee7dcfb9f73ee7dcfb9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe69cd39a734e69cd39a734e69cd39a734e69cd39ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe29c538a714e29c538a714e29c538a714e29c5395f2be57caf95f2be57caf95f2be57caf95f2bc398730e61cc398730e61cc398730e61cc398730b616c2d85b0b616c2d85b0b616c2d85b0b616
  | 2, 12 => 0xefddfbbf77eefddfbbf77eefddfbbf77eefddfb80700e01c0380700e01c0380700e01c038070088310620c4188310620c4188310620c418831062044088110220440881102204408811022044088110220440881102204408811022044088110200400801002004008010020040080100200400e7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3f
  | 2, 13 => 0xf7feffdffbff7feffdffbff7feffdffbff7feffdf7bef7defbdf7bef7defbdf7bef7defbdf7bee01c0380700e01c0380700e01c0380700e01c0240c8190320640c8190320640c8190320640c8190120240480901202404809012024048090120240480901202404809012024048090120240480801002004008010020040080100200400801003bff7feffdffbff7feffdffbff7feffdffbff7f
  | 2, 14 => 0xc0180300600c0180300600c0180300600c01802f5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef5debbd77aef55eabd57aaf55eabd57aaf55eabd57aaf55eaa0140280500a0140280500a0140280500a0140260cc198330660cc198330660cc198330660cc1981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0
  | 2, 15 => 0xde9bd37a6f4de9bd37a6f4de9bd37a6f4de9bd36a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614
  | 3, 0 => 0xe05c0b81702e05c0b81702e05c0b81702e05c0b80f01e03c0780f01e03c0780f01e03c0780f01e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e03c0780f01e03c0780f01e03c0780f01e03c0780700e01c0380700e01c0380700e01c0380700
  | 3, 1 => 0xe01c0380700e01c0380700e01c0380700e01c038a714e29c538a714e29c538a714e29c538a714e21c4388710e21c4388710e21c4388710e21c4384708e11c2384708e11c2384708e11c2384708e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b80700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0382704e09c1382704e09c1382704e09c1382704
  | 3, 2 => 0xe41c8390720e41c8390720e41c8390720e41c838ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8f71ee3dc7b8f71ee3dc7b8f71ee3dc7b8f71ee31c638c718e31c638c718e31c638c718e31c638ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3dc7b8f71ee3dc7b8f71ee3dc7b8f71ee3dc7b80700e01c0380700e01c0380700e01c0380700
  | 3, 3 => 0xe29c538a714e29c538a714e29c538a714e29c538a714e29c538a714e29c538a714e29c538a714e01c0380700e01c0380700e01c0380700e01c039ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2b
  | 3, 4 => 0xeabd57aaf55eabd57aaf55eabd57aaf55eabd57aa754ea9d53aa754ea9d53aa754ea9d53aa754ed7dafb5f6bed7dafb5f6bed7dafb5f6bed7dafa0f41e83d07a0f41e83d07a0f41e83d07a0f41e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff8af15e2bc578af15e2bc578af15e2bc578af15
  | 3, 5 => 0xf83f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e07c0f81f03e07c0f81f03e07c0f81f03e07c0f2be57caf95f2be57caf95f2be57caf95f2be57ca794f29e53ca794f29e53ca794f29e53ca794f57eafd5fabf57eafd5fabf57eafd5fabf57eafc0f81f03e07c0f81f03e07c0f81f03e07c0f81f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780
  | 3, 6 => 0xe03c0780f01e03c0780f01e03c0780f01e03c0780700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c03ffffffffffffffffffffffffffffffffffffffffdffbff7feffdffbff7feffdffbff7feffdffbeafd5fabf57eafd5fabf57eafd5fabf57eafd5fa9f53ea7d4fa9f53ea7d4fa9f53ea7d4fa9f53f5febfd7faff5febfd7faff5febfd7faff5feb
  | 3, 7 => 0xfcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e0e29c538a714e29c538a714e29c538a714e29c5395f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf95f2be57caf8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1f
  | 3, 8 => 0xfc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f5febfd7faff5febfd7faff5febfd7faff5febfc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83fffffffffffffffffffffffffffffffffffffffe9fd3fa7f4fe9fd3fa7f4fe9fd3fa7f4fe9fd3f5febfd7faff5febfd7faff5febfd7faff5febfd7faff5febfd7faff5febfd7faff5febfd7faff5febfd7faff5febfd7faff5febfd7faff5feb
  | 3, 9 => 0xffdffbff7feffdffbff7feffdffbff7feffdffbffffffffffffffffffffffffffffffffffffffffdffbff7feffdffbff7feffdffbff7feffdffbfcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9fd7faff5febfd7faff5febfd7faff5febfd7faff0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f5febfd7faff5febfd7faff5febfd7faff5feb
  | 3, 10 => 0x3ffffffffffffffffffffffffffffffffffffffffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 154 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 154 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 467 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 467 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 467 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 467 then wireAt i else 0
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
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_2 : ∀ i, 64 ≤ i → i < 66 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 64 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 66 → Z 3 i = true := range_split (range_split (z3_0) z3_1) z3_2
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
private theorem z4_21 : ∀ i, 672 ≤ i → i < 691 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 672 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 691 → Z 4 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z4_0) z4_1) z4_2) z4_3) z4_4) z4_5) z4_6) z4_7) z4_8) z4_9) z4_10) z4_11) z4_12) z4_13) z4_14) z4_15) z4_16) z4_17) z4_18) z4_19) z4_20) z4_21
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
private theorem z5_78 : ∀ i, 2496 ≤ i → i < 2521 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 25 2496 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2521 → Z 5 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z5_0) z5_1) z5_2) z5_3) z5_4) z5_5) z5_6) z5_7) z5_8) z5_9) z5_10) z5_11) z5_12) z5_13) z5_14) z5_15) z5_16) z5_17) z5_18) z5_19) z5_20) z5_21) z5_22) z5_23) z5_24) z5_25) z5_26) z5_27) z5_28) z5_29) z5_30) z5_31) z5_32) z5_33) z5_34) z5_35) z5_36) z5_37) z5_38) z5_39) z5_40) z5_41) z5_42) z5_43) z5_44) z5_45) z5_46) z5_47) z5_48) z5_49) z5_50) z5_51) z5_52) z5_53) z5_54) z5_55) z5_56) z5_57) z5_58) z5_59) z5_60) z5_61) z5_62) z5_63) z5_64) z5_65) z5_66) z5_67) z5_68) z5_69) z5_70) z5_71) z5_72) z5_73) z5_74) z5_75) z5_76) z5_77) z5_78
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
private theorem z6_79 : ∀ i, 2528 ≤ i → i < 2539 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 2528 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2539 → Z 6 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z6_0) z6_1) z6_2) z6_3) z6_4) z6_5) z6_6) z6_7) z6_8) z6_9) z6_10) z6_11) z6_12) z6_13) z6_14) z6_15) z6_16) z6_17) z6_18) z6_19) z6_20) z6_21) z6_22) z6_23) z6_24) z6_25) z6_26) z6_27) z6_28) z6_29) z6_30) z6_31) z6_32) z6_33) z6_34) z6_35) z6_36) z6_37) z6_38) z6_39) z6_40) z6_41) z6_42) z6_43) z6_44) z6_45) z6_46) z6_47) z6_48) z6_49) z6_50) z6_51) z6_52) z6_53) z6_54) z6_55) z6_56) z6_57) z6_58) z6_59) z6_60) z6_61) z6_62) z6_63) z6_64) z6_65) z6_66) z6_67) z6_68) z6_69) z6_70) z6_71) z6_72) z6_73) z6_74) z6_75) z6_76) z6_77) z6_78) z6_79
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
private theorem z7_21 : ∀ i, 672 ≤ i → i < 689 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 17 672 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 689 → Z 7 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z7_0) z7_1) z7_2) z7_3) z7_4) z7_5) z7_6) z7_7) z7_8) z7_9) z7_10) z7_11) z7_12) z7_13) z7_14) z7_15) z7_16) z7_17) z7_18) z7_19) z7_20) z7_21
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

theorem main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352097 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hfan, _hrb, hsz, hrep⟩
  have h := lower_to_side (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352097 (5 * i.val + j.val)) 20352097 9 (by decide +kernel) (by unfold IsConst; decide) low_F C hfan hrep
  have h2 : C.gates.length ≤ 8 := hsz
  omega

end PEqualNP.Outside.L_meta_120175_aux

theorem PEqualNP.Outside.L_meta_120175 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352097 (5 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_120175_aux.main
