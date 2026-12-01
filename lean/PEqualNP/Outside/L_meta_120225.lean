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

namespace PEqualNP.Outside.L_meta_120225_aux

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
def goal_F : Nat := 0x137b421
def roots_F : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]

namespace S_F
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (1, 10), (1, 12), (1, 13), (1, 15), (1, 16), (1, 17), (1, 18), (1, 20), (1, 21), (1, 24), (2, 0), (2, 5), (2, 10), (2, 12), (2, 13), (2, 15), (2, 16), (2, 17), (2, 18), (2, 20), (2, 21), (2, 24), (3, 0), (3, 5), (3, 10), (3, 12), (3, 13), (3, 15), (3, 16), (3, 17), (3, 18), (3, 20), (3, 21), (3, 24), (4, 0), (4, 5), (4, 10), (4, 12), (4, 13), (4, 15), (4, 16), (4, 17), (4, 18), (4, 20), (4, 21), (4, 24), (6, 0), (6, 5), (6, 10), (6, 12), (6, 13), (6, 15), (6, 16), (6, 17), (6, 18), (6, 20), (6, 21), (6, 24), (7, 0), (7, 5), (7, 10), (7, 12), (7, 13), (7, 15), (7, 16), (7, 17), (7, 18), (7, 20), (7, 21), (7, 24), (8, 0), (8, 5), (8, 10), (8, 12), (8, 13), (8, 15), (8, 16), (8, 17), (8, 18), (8, 20), (8, 21), (8, 24), (9, 0), (9, 5), (9, 10), (9, 12), (9, 13), (9, 15), (9, 16), (9, 17), (9, 18), (9, 20), (9, 21), (9, 24), (11, 0), (11, 5), (11, 10), (11, 12), (11, 13), (11, 15), (11, 16), (11, 17), (11, 18), (11, 20), (11, 21), (11, 24), (14, 0), (14, 5), (14, 10), (14, 12), (14, 13), (14, 15), (14, 16), (14, 17), (14, 18), (14, 20), (14, 21), (14, 24), (19, 0), (19, 5), (19, 10), (19, 12), (19, 13), (19, 15), (19, 16), (19, 17), (19, 18), (19, 20), (19, 21), (19, 24), (22, 0), (22, 5), (22, 10), (22, 12), (22, 13), (22, 15), (22, 16), (22, 17), (22, 18), (22, 20), (22, 21), (22, 24), (23, 0), (23, 5), (23, 10), (23, 12), (23, 13), (23, 15), (23, 16), (23, 17), (23, 18), (23, 20), (23, 21), (23, 24)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23]
def r2sG : List Nat := [0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 0, 5, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24]
def mpG : Nat := 0xfffffffffffffffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_F.map (· &&& dom_F)
def goalM : Nat := goal_F &&& dom_F
def NN : Nat → Nat
  | 3 => 47
  | 4 => 557
  | 5 => 2383
  | 6 => 2468
  | 7 => 701
  | 8 => 40
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd5facd0e18b943ce0ed21e1d3abbf19c7d55a10bcedc89ab6f59c32b264144db0abe7b7b0558a1aac5fff04a429f928a3f82590a1cebfee9e72bc489bc468d8958dbfff936f888c8fc4f1f08c3940eb85c822c783a2512883325a307a7ecb33764f2f7f75a0b788711071286b21d17969869ee768ab2b2961720fb6526d48b350110c1d3ed5634837a608d9348960cd2f7fb1102a95a3d12a399abc25eb93211a88507c1643bb431618b7190fa3a92b0bf7f69108d754510130e3cd
  | 4, 0 => 0x1af2a5be1abe55961a9d13451a09248919f25cad19e5adc1197103e61948f935188efe8417c40f76176054a01740a85e171399601668db5615d9afa415791e5414ec449b139975ff13937f2d132c2835132c20d7130d554412cbc1df122f5fad11be3184118d351e11576be7111a0cbf10a4d6ff0f59f0590f52b6ad0eaec95b0e9ca9060e07c04b0d3cc6e40d3a987f0c15cbfc0be8c9be0b9d975e0aeb7e460ae973710a918cde0a472ef00a00c8ae08507d1907b367cb076b1c2a0713081a06b01aea069abed605a3d939056245d40556630c0525608803a1dc3c039635b7036067e40315c45b02b9ba8902b79fe20292f5cc023f22fc004f9ac2003be156
  | 4, 1 => 0x354370d034d5935634d1b7233475957833fbb70333a2d59033768de332d8df1232d37fe332b7588131f7c08031892fac30bbd7f23062b8b6304928bf30303885301f54012f6c2eed2efb5a4c2eed2dc82e90e6252e884d3a2e74ca5f2e5dd6f62d93ef1d2d5bdff82cde97f72ca1b3a12c8f7b252c78cb4e2c4f4d822ae3a3b92a5cd0812a18b3d72a01387629e24c4b28f9a86128a1abf7283ea20e28139de426fd94b526a2a2752673da7725ea318724bd4b172484c63923f4b4b323c78360225f4cb7222fbc5121a99832219e8ff6215c847c215012ba211f08d621190a2b209fcd362012d5721fc17b6a1fa7d6b51f2567281df2dd5c1cd7510f1c50f62f
  | 4, 2 => 0x53e2c552527423a65230452150d04a1350b8cbdc501e3af64f3163b14e6cdba64df1615f4c91f32a4c090b2c4bf80c2049e1e83749aaa1c849aa558f4993f0d3498741e748bb5e2847d8970d47a7047f46de4acf45d13a664552f560452e65be44649be143d69aec4335135342322466422956b44212955f416da57340b5d0043fb948993f7e0dac3f20a86f3e597fa93e5823cf3e42f2333e39977a3dd959c83d8268d63d19e4c13cb0804e3bc119363b6439043b4786193b15a7903a0497023991bfcf398b55da395c5bd538d01f2a38c1caef37d2225a3785e56a377187fc371c662f370f943636a8063f368f16053676f9b7363f8d3135ee480335936504
  | 4, 3 => 0x715566687140f7c9706a64786fc089dc6ecb32566eb3dcb76e54bc946e17602e6decbbd56dc3ac8e6d9e7eed6d62e8e56d32ccb96bb132556a6f06086a6a6e4a6a2de13969f89b1969d093ad69c71cdd690d373168789d6967d432e16726cf5667133a4a66bdfa556625aa166582add1653a6d0b63e77f8763bc7b5d637a50a5635fa8a062eaf9d3611c974960c7f1d65da486db5d476d6f5d43aa435ca5cdcf5c75ebe55c5630195c3da0d45be409355b9acdb25ad3026d5a43030b599bbad559617a37594a6df458daea5458d1106a580ca72557dcd3c857017ff156e4ccc3567d18765626d0e25625c49a55b2bcab55a9970b55a5896d557ff23654fb5208
  | 4, 4 => 0x9046d0d88fbcb18c8e7361558e683fb58e27a9cc8dfca5a28dac8b308da5d0838d680d318cb9f5d88c79278c8b9a58118b3ed15d8b3c61d88b03dead8add26ed8a6ae9938a1c83aa89dd53f9887c7e7a8861666b87cabd08879fb8de878797b4870f268386a14a05866b2d04864bb3c68627c39c86037cb485cbcd1d8575b32085106de683dbe51a83c6bd7582f3d95881521685812aaaf07fdf42957f567bae7f21ce377f0523317e9e6c087e14e3377dbc971e7db538df7d7ef8567bd0e4f37bbf31537b988f0f7b4032267aa611f479da947c78b571f678201da5780a5d3f775db99e7701cca775df7ef4741e21847391aa3972d70d0172cbcdf7719fa647
  | 4, 5 => 0xaa51462ca9cb2664a8dcb08ca8845206a7d29bf7a76f854aa6f935cea5ce1aa6a5a299aba550d924a4ee85a9a3dc45d8a3d1a39ba3adb9eea32d1d9ca2e5dec3a2d5a919a22a0dbca172fb30a14b2a82a07b207ca01f885a9f3f8b6d9f272d0f9f1456179efc28e59ebb04169ea85bda9e59543d9e0aa24d9dc17eb39dba1feb9d321f3a9c98d4299c1ca5969bc09c819b97e7b59b8e1df29b3131d99b0e1a0699468d8c9934f3be98871af7975b426b9735746397210350967dd4f49672e28195f51c21954e333a94f7d59d94db685d94c93bf393f1f4a0931d8739930c8c3d9304284c92f9470f92d62a4592bc74f692af096792499e8e920c264f90b35e93
  | 4, 6 => 0xd46b20a5d3f4a191d2ab7608d2240d92d21de2f0d1fc1373d0edc558d0049ceacf913954cee8af65ce48e008cdf612b7ccf95abecc4c9888cc238c1acbe6b77fcbcb26e4cad507dacaca94c6caaa2d9cca4a601dc9dac5c4c871028cc8218ff9c80a167fc7b8d514c7b0c52ec6a8317bc5194b4fc446846dc37975cfc151cb78c13e1122c07ac18ac01b5461bff6429bbf2de78ebf2758c4bda6f435bd0a2bd9bcc156bcbcadcac2bb93f31ebaf2edf8baa572d3ba870b34b961fb57b6b951d1b6671272b64eef6db4f04691b379159db31d0c88b0764d2ab05c650daf5ed4f5ae6aacf8ad9c84bbad4893aaac551073abec7e7dabafb6a4aaef6976aaa86c2a
  | 4, 7 => 0xee6f8582ee39f94aedeafbc7edd8df41ec8746eeec45b2caebb7009bebb54419eb8bff3fea4a51e5e8e80d5de88c0448e831a647e77e1ce5e6143443e5d32f50e5aaa65ce4cdbd93e4672344e46181b5e4015a97e3fdf5b2e35489b9e315549ee29fe452e215ab43e1997bcde08f19b2e00d4069dfb556c3df4d7e28df21bfc6def6bb9cdede6909deaa84a4de67e9f5de342a6fde0845c4dde9ef49dcd918f0dcd51545dc906f87dba6794bdaa59acada8b3d12da62d6c9da586236da32c23bda322ceed9fddc77d9e65ce5d9d040dbd881adaed8695b1bd829e6a5d80f0347d7a5d1a9d732e0fdd68d5411d548a429d501deb0d4d5fb14d4cb2979d49624cf
  | 4, 8 => 0xff4f79c8ff2a9bffff203926fef2ff63fee91b52fddb1045fd27ccd4fc9aeee4fc97395cfc927ee9fbf2e3b4fb04a34df9f0bd42f9c0c2e6f8d09441f8a427faf856f8dbf851751af77c32c5f7525954f68d5937f633a169f62c6aecf58b90faf5307c86f51769b6f473d593f2e808acf2dcf085f2ca172bf2c1afa6f29ac5caf22a6ecbf1d02698f1a5f22cf18e9cf5f18cbc0bf16826a1f0ad3399f02fb8e9efde5addef593101ef55d694eec0c6eaee8c29e5
  | 5, 0 => 0x6fd1b2206f72ae306f1afa606e9852606e5ecde06da920806cfef1206af279406a1518506a0097b065fbe200657d5a306343e1106164289060effd50605296b05c154590589cbe705798faa05247618050a6b9604db4baa04d6219204b0e6e30491dab60488ba2d0464cc95045dedab044d76f60443b08e04183310040d39ce03f7a42403e2b10003dc1d2603dbbdc203839061037e27d702fa2d7202b523a002b155d002ad2b7302789b1102414821023f6777023f22fc01e960dd01a1e334019b040b017f9425012318ff011c61a8011b72f80111998300e863fa009d7d90008d0630008972f700893eef007f7de6006ac49c004ea23e0011afcd00077b29
  | 5, 1 => 0xd8a8abd0d6c38d10d4d04440d0500270ceb74c90ce6d5be0c99f4e20c96eef10c8c83f20c46dd350bf99b7e0bebe9900bd276580bd225d10baa8bb60b9fe0380b8818660b7c2f830b6704610b5658f30b37f0770b3616d70b2bded80b0c557a0b03487c0af24b320aedd3040acce9160abebada0abeba700aa4d5050a972a930a8c7d0a0a7ab2170a6f63ff0a52669c0a47cefa0a339e270a27fe8909fd513e09e9884309db6dc609b7bbc3099229440973aef109593b5209467e9d09462ec509307944092c87dc09252d50091384f308f5b5e908dd47cb088a87d10888a395087f833b0800486507f79f5d07ab08cc07a5cadd076a80310740a7de0713cd97
  | 5, 2 => 0x12f9068212f6781212f3295d12d043dc129c6a78124310471220e1101220a96e1209a1c9120249aa11fb56c111dfffa611dd39cc11cc667011a3d99f1187f060117af3b311670f5f1165d0bb11604bb51125fbde1118c7271105928a10dd4ac510afa93010a74af010a68f70109d0c771092d7271083b326106238431048d956102d89d910268d63101424e70ff5066c0fed1b5b0fcc191c0fc487310fac87d70fa55c1d0f9a6c310f7e4f630f7d601c0f78bfc20f742ebb0f2f25920f17ea2a0ee2acfc0ed6a0c00eca73fd0ec0832e0eaf132e0e9220270e85ddb30e75cea20e46cc3a0e45b1d50e434a9b0e0676920df0ba000dd38d240d9830030d97a6a1
  | 5, 3 => 0x189b1243186207ca185bc73d18501af1183c174c1800a69e17ee753c17d733ea17c734a3179cd78017602840174ad7d7171a31ae1707899516dc805416d9ae3116d2db1416aebac816ad087e16a94356169dbd7e1689745216715f7b1667ee60162c31ad161f4a291606db5b15e7b9b715dee7ea15c9a15715ab7b7515679bc71566258314fb3a5114eb744214e926f014d9b82314d545eb14b81e6a14ace1591489a00614850976148307e814635f5b145da32d145898e11455956e14407c94143bde14143310c9142e101314017a9613f70d8313e6f75513d9d38e13c8d64413c371b213bad30f13ae7d7613937f2d132ff987132a98bd131932a61318358d
  | 5, 4 => 0x20337e692023776620087a3f1fb376f41f935da91f7db8c21f73d5ea1f404d321f226cca1f1b77641ed275a11ed073291ebf75df1e91899c1e75cfc31e45f63d1dd61c341dd2f53b1dad1a451d6760f51d40d99e1d3a39de1cf9feaa1cc90b321cc3bd641cae4f2a1c7c964f1c7647371c3d4d1b1c3ae4441be7fe821bc679471b9d16f31b8930eb1b6a4e111b5da4461b5749581b4a51c21b44657e1b2070a91b1b22c21b100b391b0bbed91ae433c61aceddb11ac35c761abd53a51ab472ee1a9de0521a9ae4411a73d3a21a56b9821a1e22c619f25cad19cb9d7819c4847419a631c819936c511977a38e191edb4218c1331a18bfd4fe18aa5e73189cf81d
  | 5, 5 => 0x266aa44a25faf24c25b6edf625a0c17e259b3611259a48762553f06824fc295f24d4231c24ca7b5624962671248ac834244aa3cf243f93b8242bdbe9240739892406b4b523c63e752382a63623642e09235f96cb235992a3234f83c9233736a1231ac16d2313a57622e514d722d60a0b22c4f32f22b2d358229d5891225ddb83225809eb2246dc02223e6e49223e28de22287277221d8157221ae6e32203121621f2c8e321a9f89f219d6c3321868ed421632c5a215b3b542148745e213f9188213a953d2139fc9f2132524f210fc9822101fb8121005df320e86b8a20d5e10f20c6e44b20b6dd5a20adbefc20911678209116052071ec7620695aaf205ff41d
  | 5, 6 => 0x2dd585932dcaa75c2da0c3da2d61d2aa2d48f5f32d45d7e42d2fc5a22d17f17a2cde97f72cdd45e82ccc90d02cb6a9b42c1fc0e22c1438a02bed10612bc8fe562b78b4572b5e8a442b4cf8622b34b4f32b19e1ab2b133bbb2b0fdfca2b066d292b05843d2b02a20c2ada887e2ab00a622a9b086a2a8f44e12a7bc2a32a687e022a66508d2a2fbde12a00778429e155f129df7285292761452911b3b228fc361128e9e60f28df52b128d2938528c00c9e28bc40b4286f2fb028698f97284dafd1284680ec28463d9f281fa6dc27f1aef927c31fe027b4220227937beb2777dd842764a7c9274aeefd2747490a27387dba272aa4f02706f5c9269d78752695655f
  | 5, 7 => 0x35428af3351d22f53509f9813503e90134cfacc834ce1b2e34cd4fa6348bcc6d3467675934549e5533fdc66a33e2938433df584333c1782833ad3e9b33a4d39033646e57334ada7f333c23683315b4a8330f906232dfdb0432a6e2f532a2312e3222771e321ea24731e55be931cef17131bc90193186ab863179d5d831739b37316b6acb3142ec42313965fe30f46c8130ccf2c430a4cbcf309a57a33090e8113082ad64305f550430486dde301ed7c430006bf52fe240442fc0e1f22faebbcc2f9599ff2f9294662f9091ec2f48c38f2f456fb82ee7edfd2ee135c72eaee1952eaed87f2e9f244d2e71518a2e46698f2e33b58c2e0e80ab2e08a22e2deb4d73
  | 5, 8 => 0x3cd457633cbff9f53c9845a43c8fa7013c6a66f93c3f62cf3c2988403c139aa23bb4e23a3b9e24343b6c934e3b67b4e53b4dc21a3b2eb7773b2c3f403b2bee393b0c3c043ad9f5443a9e92ca3a6c74ac3a360cdb3a2bff653a24054f3a2025bf3a1ce16139dc7c1b39dc358039b87e7f3981a4c3397b23fe3970693d39392e15392f987938ea0e7e38c50a6a38c3e36138a5690e3884c2f73878fb0f38403555383d9be23830d224380a4bf937f89c7f37c3695b37a40f0137a1c9c237946a7b37789d11376b02be373a6b0f3739363e372a35653729f21837118c83370f8816369cbd39368bb083365fe98e362f0611362d336d35dca35e35ca54e135c50cec
  | 5, 9 => 0x42e295e342c9373942ac06fe42980c384274c71d42624c42425dd3b44256c066424b8561421b364e42128a4941f0fd1841cf34c041ba44f641b0bcdf4184d4e741844c4a417bf420415bdcb6415b4e094148d44e411a7ba240dfbd6740c8954140c4f53d40bc626940790c6d4043f83e403b599b4025299c400bad393fde7b4e3fdc0bc93fc48ac23fb6dbb33fa020553f906b593f8ffb4b3f754df03f6d08843f42f52c3f3c00573f2c6ec53f178d343f06b34b3ed6e37c3ed55c6f3ebc2d9b3ea5ef503ea494413e90c98b3e50e6fb3e49a4473e47ea8c3e35f2923e22c8443df3ae073db408113daf04543d82d8c63d82b8db3d4a63933d1c286b3cf5a936
  | 5, 10 => 0x4993f0d3498f00a04975a696494cfa98493f8d0e4931c2c0492df889491e916e48ea4da248d1b3e148c5266e48bb32f048a5d1eb48a46c0f4866f66b484fda98483ece204797bd5c47957b70478451444781e5774752b95e474dda3f470dfdf546fd00ab46e40a5646db6bb346d2d6f046cc773946b07e30468241d9460fe76945e3824545c434de45766ab44558ae654552229b45305e2f451187504501e29244a2b249447ca44c447b401b447b088e4476432244678df8445c5b7d445a0e494450db5a44303543440af9444400d76e43e3738443e0ac6f43ba74fb43b3614143b35aae43b2d03b4390801c4370a8a7435f9bf143433874433852ce43351353
  | 5, 11 => 0x5025ca0f4fe807154fac49ba4fa136ba4f422e074f31aca84f29b8494f23fafa4eeaa0244edb97804ed889e54ecb68164ec10c034ea628a54e741fd24e6a6b7b4e59e6174e2f39774e26a9a54e25416d4e1107814e06c09e4de29f374ddc7c964dbea9794d63de944d5209984d419d054d4185274d2709064d1013cc4d0791c84cd762804cc1c7ad4c9497594c7e4b394c7aa0984c51eda44c16b2e04c0e104c4c0b85c44bfaec5c4bf577814be6751d4bb1001b4ba0f68d4b8d91124b53e1f24b53d7184b5380604b3bdda54b229fa34af04e094aaba8f04a957c324a8bc6ef4a79cef54a4b695e4a3afda049e1399949c630ff49be4cbc49bc5ebf49977f8e
  | 5, 12 => 0x56c536085641f1ca5619f20b560ed68256025f5755fa368055f2798355f1a67e55e504f755c7b81a55be27c555b4eea0559de3f7559d81ae5558821c54ff0f5354b693fe54aeb879549f6b2254667cb65465475e540585c253cd0001534aafab5324931652fa537f52f374d952f1f8a952e6b15052bdc60452b9abb1528f53855286bd7552761bf35259c9dc5234888e5228a5c65222220952161e15520b59ab51f82a9051d10a0351a833305183546f516a53795165dab5513cc028513244c5511d10eb510420b150f9fc2750ed884b50dba51b50c9e79950b8b11c50b497dd508abf635086bc6b507ded1a506c4f5a50486308503791a650343c385029da61
  | 5, 13 => 0x5cd861c55c8966795c7245e85c5157035c41cbba5c209ec85c1d05455c1033aa5bffb36f5bfee38b5bfc5f2e5bdfae845b6eebc05b64e2f15b489c135afe48a25aed77ca5adb23ed5a9f7fb55a987ff55a951b105a40de8b5a1f921e5a0cdb3959e25d1d59d1372459bd6c2759acfbe859ac79fc5995b31b597e7471595f03cf594ff128594e8c065916aa12590ac74a590a729858f9943158e80eb658d6a0e458ce72dd58cd2e7b58cb5dd558c9811f58b6302d58b45de158a3ff63589f7bc3588b2c03586e4a7e5850ac945849cef957ce021b57bdc1005797be55575fa63d574aaae4573cf0f15735101157058d8356feebb956f0d10556efbd0a56df22a1
  | 5, 14 => 0x6441332d64250bcb641e37b4641cad7c6408fb7f63e5dc1a63a76eb4637a50a56354861d633edad2631e6c4c62fe746762fdae3a62f3e91762cc2a1962cb787062aecc1c62abf25e629c714662716d1c626c3e2d6257ca396228f43761f0dd8f61f0493a61d618d061d615a461747b5660f6e52660e2f3da60ab2d65608ef25a607dc859606bb8b96065c1e760617cd66061557f604b32ff6040c711603b43cb5ffe63915fe27da95fc3678b5fbe47fb5f6e213a5f4a98345f34d1445f01a2675ee560325ebb84b45e9d3b655e1de7d55ddc3be15dcf12b65dce03fa5dcb3e975dbb2a385d8c975a5d6c3b825d379f855d2349dc5d15c5c55d0ab2c55cfc6179
  | 5, 15 => 0x6bb419e66b9a2ee86b8a597f6b4554bf6b34baa26b1d851a6b06bc636b0433566af559b56ae4c9816aca0f1f6ab9f4876ab792906ab0274f6a75c2e76a4026f06a30663e6a2f7e3969b2bad869b2b96969a993c9696add6068f398b468e92f6068d04a9c68b033e268adb9bb6860ca53685e413c682c9c76680d4441680d266d6807991267b67d146762688067203b5366db042366c49f6766b7f07b66b3398b66b333c76675803b66726f3c666b88f9664346a0662cb9b866265ba6660c2d9265f0bdd365f0565f65ef4cb665ee4ecb65bcabab65a2e0326557ec4865412567653a6d0b652ad3936524980264fc0efe64fa178c64b8cd7264778b9d644edd12
  | 5, 16 => 0x7279e9af72695785724fde4c722a09c67225a2797224b10f7214e89e71cfdc1571c93d8e719bc8ab71834def716100ad715708f3713664a7712c8ad77127d86e71252cab70f2232270a23f1a7096c6c3708e5bb9708d082670640637705a96647048f1d56faed7136f9cb0c96f9297e96f7ff7246f705cb46f57724b6f4a38a86f470d126f451cc46f3d924d6f26b5256f1586c36ef2153d6ee84d9e6ebda4eb6e70d2b06e5107fc6e49dfef6e466fb86e1e3b216e1885bd6daa431c6da6a4176d6fe91b6d632a8f6d46ec156d11e5d46d07a4af6cd1ec4e6cd0526f6ccabebf6cc46fa76c698f4a6c4f7a9a6c164a006bf100cc6bed18a66be87c256bbfaf22
  | 5, 17 => 0x793cd8877933a2267921903c791cde38791015e77909699d78de657378d446e878bd5820788aa892787bef09787ad656786dcf4c7855fda4783ab34e78044ad177d4262f77bc781b77b8b4ef77b5e673775ec079773fc7377733160c76ee59d476eaf69176df242e76db6f0a76bf51a876ae71d2769c1908769250bf7616e4bf76114ce075f97aa475f1756975e870e675df942775941e4d758575277585166b75423a24750efbd574f3b6c174e5e09e74cf54ba74c7ee9474a8bd6f74a2c69d748f7870747b27e57476411f7460e491743b6847742e108f73e61c41739161e4737fb92c7361ef60734f15ad7349114572fb9b1872ae5fe172a22575729aee4f
  | 5, 18 => 0x7fcbad537fab21cc7fa5642d7f7083537f42cae07ee7a2777ee75d5d7ea4fabd7ea3c7837ea316817e9e10557e6f02c67e3007e07e2349547e06c5027e0241887df599717db5b6b37d8302be7d6ea5507d6e8f9e7d558dca7d427d307d17b7247d0d4f527d027b3f7cf196bb7cf12e3f7cd7fd237c6fcb6d7c3e71a77bf381ca7beff35d7be682597bbb07597ba579497b9fd33b7b9b20d27b9225ef7b834ad87b5294417b2020777b1f91ea7b1855127b1808d97b01a41d7af64f6a7af4f5317ae01e9c7ad2b0aa7a890c437a8629d37a8145267a25a6d47a1c8ddc7a03e8657a0315e979ace9b979a34cb479978ff179863e337973f65b796e4f687950dfe7
  | 5, 19 => 0x868ce302868c41c58684e8c3868005cb865f2e5a865d9894865660de864cd850861d9180860441ad85f2cd2685ed760585db6c5485d4248685c9714885940da9857aab2885690754853f15d485365fe48523f93984f543ac84de77eb84d35c6284cf3bcb84c1d3dd848066348442266c842a839483eea8e983e9dd4083e1d6f083d1bddd83c2454283ad616a8392e3dd83849606836158bf8336691b83340d22832b0296831b0ca182eef13282a6f6de827652fd8265a7be82455fd981e5710881b706a8819bda0281942e968147d8328132c977811ab52980e022a680df108180c6a6be8072173480489e63802e058280166536800b8ce77ff93e647ff8bd8b
  | 5, 20 => 0x8cda9b738cc3538d8c8c67de8c7a662e8c7819fc8c721f6f8bf2eb298bbe5e1d8ba77dd58ba4d1fa8b9df3548b7e5c738b7cdfe78b7ccbed8b78901c8b6dc9f48b5db65c8b3ca4b38b2e194b8b0371828af92fcb8aaec8188aa4c4578aa412f28a8cabc08a80f5468a7ed54b8a309b5d8a2aa48b8a07c17389ec277b89d8316689c34635898db15789891862896128ff895f16588951baf2891f53228911a02b88f1b72488ecc6e388d355028873ef1e886ee6f68863b16a884bb5358820fa308814770887fe3f0887fce2c887fb0a5287f6165a87c4090a87b40a0a87ac28f38794842c87396d74872d19f487163bf286ffeeec8698248d86948a8986915130
  | 5, 21 => 0x9213014291ffb10791de451991d9c9dd91d0578d91ba15a6919e27f7918930789175dc5091635f8891557af4913f7ff5913438a3913259ef9107d2ed90d0ad7590becb2590909a1c9089820b907cd31f904d3f549002e9a58ff9f9408ff1b81f8fe3fd158fe01e938fd6c0408f83984c8f7e30a28f6f23578f53eace8f402ee48f4001d08eff78d68ef391af8eeff8aa8ed1d6df8ebff4d58e816f5d8e80d16c8e5496518e4f13fd8e45498e8e06b4e58dff42d48dfc0a468df9f8528deb0f598dda120f8dd7cdbc8dd5b4618dc3e3638dab541e8d7508f28d680d318d6112798d608ae98d5de4738d4ebdda8d3dc0908d1f7f148d139c4c8d0bc3788cddcf71
  | 5, 22 => 0x99a660099997c47b9941299d992fe0e5990bd3fa98f0e25a98f07cf798e20c2798c4ace598be5dcd9871dec29862abd698469a9198390d0b9837da2a98372bc79831a1ca982bad9f980caba697f865fe97bbf2e0979e5d75979565ba9777542b972994239708ec9b96f9107996d9cad396d8684396b0bfd9966394fa96527735963efc13962de8a295b72f7595b53140959d3eb09562f2f09538f413950a88a494fb761994d3b5a294a4270e948c99a2946f0640945500b494376bb0941377c593f5bdd093f5923593d64ee293b69a7193a7d621934ff1d19322310d930da57592ff8d8092c2992b92ac4e0e92981b4f928ff05492695ebe923ed03e9235a16a
  | 5, 23 => 0xa0a9b265a09461f5a06913baa00ce6fba00418449ff2e94d9ff029ff9fc3800b9fab84419fa6b6e29fa2a6449f71fca79f71ec5e9f556ee69f24dd939f0f32c29f0cab3a9ee8c2209ec4fc3e9ebb04169ea6a7269ea080039e4a58919e4871e89dcf167d9d92d27b9d8fd04f9d81a0509d7bc9d99d60bf949d371efa9d0affd59d01719f9cf07db09cd150389cc4a2cd9cbdc4a99cb3a5839c6e26f39c439ff19c18dfe29bc183ea9b9fb59c9b805ffe9b6586519b5a53999b4439269b438e1a9b1beb979ace756a9ac866909ac027049abefac79ab3de349aa73c9b9aa6e29f9a8eddf89a7aea7b9a4c67629a42d6fc99fd06b799cbc9db99c5f4c099a97597
  | 5, 24 => 0xa86d106ca853e2f7a81adb2fa80b7230a7cd6502a7996761a77c966fa7446f8ca723b3bfa7118194a6f9de14a6ee3238a6e15b5da6db6e6aa6c75de3a6bc71b4a675ac44a6705c07a65cfef2a6459c1da60c230da5fd6984a5f13b30a5d94afba5ce1aa6a5b13f71a5ad2d0ea5abf833a561e209a4ff5d83a4f38a98a4b49087a4af1682a4966da7a44346dea4398141a4310c96a3c26aaca3a742f9a3a15a8aa34f5b30a347b5fba3356853a30ff0aca30d2f9da3065e67a2c3b49fa27acb62a24d5f06a1fca260a1fb0bd8a1e25f0ca1d817c2a19b11a2a1915330a17ac917a14d1337a12e3d26a12d52eaa10cf607a10133a7a0d94551a0d9447ba0cc340b
  | 5, 25 => 0xafa2bec8af6f8f99af6ce049af53c6beaf46f853af1e88c0af167312aeecaba0aee91644aed83a5eaed21555aec7c697aeacc9a5ae8517b5ae5920e2adf391afadedafb9add87aaeadb38b8dadab1ad0ada8b0b7ada0bce3ad9375ecad868f82ad684d63ad5b0a56ad43d1ebad263b63ad15c5dead10106ead009b77ace20983acda429dacd8fea7acd6b28fac856d61ac6ea680ac5cf224ac1bdcb6ac049b94abf20345ab7b7cb1ab5b3f29ab1da013aafc4e86aae6b627aad34b5aaa7dd1b2aa274293aa1d218eaa19b029aa101990a9b713a7a9b2dbb6a97a88c9a9781089a93b7ae4a92872d3a926f3c4a91c9b4da913a06aa9120304a8c5c274a87aaae5
  | 5, 26 => 0xb6a06311b69998b2b697c46eb684489db6812c97b5ee6c76b5ecfbabb5e935e0b5bda730b5a5d5d3b583160bb57e5d43b573bb35b55a1267b547f3c4b5458385b540b36bb503e12cb4f0a507b4da854eb4d166abb494d7dcb469341db46761beb43a1832b407d4beb4018046b3e57d04b3e283e9b3da11a8b3ca45f0b3c64d7bb3b96b91b3af3610b3adf947b3600639b3559f01b347a5acb33dba77b3258f8ab2fc25a3b2cb1acbb2bfc9cfb2bb5505b2a85898b29f0b43b2985e3ab27aba36b21f35a0b1c75cb3b18c52d0b18a9a3cb13a98d5b13a149eb13228dab1061081b0d8aeb0b0b874dab09ee45eb08ebe17b08e6a82b0673ac5aff5b86dafc0993f
  | 5, 27 => 0xbca86c73bc95ed4cbc837031bc416f50bbe805dcbb8d2febbb7caef6bb6c89d4bb2d0c50bb26ff4ebae9a2e8bae3b411bad03855bac8119dba95ef48ba8f7079ba38088aba2dc166ba1963f8ba0de259b9f9af19b9f399eab9ea31c4b9d67e74b9d221c9b9c6bb44b9b4b9c8b991447ab9611d9fb950d5e2b94b6fbab942af8cb9387052b92b04c9b928f850b926f9afb91ee7ffb9106684b90d6c28b8d7bd97b8c949c4b8c49b3cb8ad3cdeb895dacbb87fe7e7b85a90b8b852bf56b835dfa8b82f2a97b8225419b810cde5b804e9d2b80011d5b7d1a059b7cfc033b7adb6acb77d6f52b776ce0db7689853b74e45feb74148c2b71c57c1b700cfd1b6e3666a
  | 5, 28 => 0xc3d9ab58c3b751d8c380b48cc3625a03c3551805c2e46d6bc2a84b3ac2783236c24aab12c247a6a3c203950dc1c1b254c1a55219c15f5639c1505a44c13814ecc122e79cc110ee4cc0eadbb3c0d1c8c1c08da506c08d56ffc0790d95c0612f0ec04adf29c04413a6c021d985bff66ac0bfead939bfb7885bbf9f0639bf9e10b1bf26b09fbf1383cdbefdee4cbef756cbbee6d8e1bede3fa7beb02fb6bea9e09ebea441a0bea027fabe8e4ae2be6fab65be5142eabe46ae47be450919be3e29ddbe27a922be1d3af9be088fb3bdd02f33bdb97f84bda22848bd63c49ebd583cefbd3cffe1bd2bc627bd20e420bd0ba69ebd095adfbcc6ada3bcbd5a57bcaa1522
  | 5, 29 => 0xcc4676b9cbe6b77fcbd92770cbbcffb2cbaa590dcb927766cb70d983cb70aec2cb6132f8cb42fee4cad16fb9ca8ed9d8ca8ec3baca807309ca4da5b4ca461d48c9ba2658c9998041c98b9c08c96bc7f2c96bc27bc94806bcc9151a51c8a327adc89b69b5c86436d0c8407542c83d8e17c82e16c7c7f761dcc7cde1ddc75c8aedc71d0946c6e89e4bc6e5856bc6de7d46c6dd8bc0c685d542c64c4cccc624c150c5d2b49cc5b954a5c5948760c57a49f0c5753ddfc573e149c569cbd1c54480f0c53d6d5bc539aaf5c53399e6c5034a8bc5025578c4f8cea6c4f29e5ec4ed2862c4ccea59c486c807c47a3f87c475cabdc443dd8fc42ffc58c4057e3cc4049bfc
  | 5, 30 => 0xd3ddb379d31c0315d304fe64d2dd5d54d2d6a5d2d2cd27c3d2c48178d2b0068fd2acb01bd2a32700d290cf2ed2903552d2750513d247ccb7d23827f9d231f310d2240d92d1df46c8d1c51d36d18080f4d171fe13d15be6afd15ab375d1553d26d14c520bd12e5c7dd0f0a020d0e74975d0e73a1dd0c93076d0adc780d0ac8334d08eaa18d079a784d058e8f2d018177ecff89f95cfec7169cfc70787cfa94deccf8c35a5cf8b1033cf720fb2cf0527decef2eab6cecd4ef4ce851971ce8310adcdfcedaacdf6d30acdc27b53cdaaba3fcd8b5590cd8a58e0cd8264e7cd65fd06cd48a4f8cd2e4fcbccea4194ccbce9f8ccb1854fcc80ba83cc7cb4c3cc728cf2
  | 5, 31 => 0xdb8668f5db6f2a34db474ce8db424c66db3c78dadb32d71bdaf7dd81daeb5280dacee85cda966163da61c606da5bbd18da3a4febda2f996dda0fd419da08d110d9d9cbf6d9bf2d63d9b1adb6d9a85ff6d970352bd969352dd9404f41d92f742fd90590aed8eb576cd8e1a76ed86d010ed8695b1bd86830a2d84455bfd8239c8cd81965d7d7f8152fd7d62167d7d0d4e7d7ce8b7bd7c1f27dd7ac2f9ed78cbe14d7338491d726a110d6fef6a8d68ad95bd67e965cd672721bd66d6bafd65bbe31d6473cefd5c231bfd5962194d53f7727d52fdb55d52c338ed52184d2d50c33eed4e3922cd4ca5bb5d4c19151d471fb98d459da6ed4521a56d3ef780ad3e1693d
  | 5, 32 => 0xe1eda7c0e1ca1857e1b580bee19db263e1845376e173a44be163fe64e124d4e4e119fe6ce0c2fb41e0acc3b7e09e3a65e09b0710e05212a9e04c9546e02750ece01d6de4dfd66b06dfd0ad94dfbfef88dfb148c2df8e2a40df655b43df0fc2c7def45fc7def30dcbdede6909decbde8edec34068debb8f19de9d3c6dde930d57de827a0cde688a2cde67e9f5de64eff3de59ce90de50fbddde4d6e42de3768afde2d68fbddf154eddde589e6ddbf144eddaa645ddda97fe9dd857e90dd6250dedd3d3ff5dd243943dcd785bddc8d5d11dc7d79f8dc5efba1dc494112dc3809bddc10aec9dbfb4174dbf23975dbf23476dbcc45a6dbc6d624dba3b2d5dba1417c
  | 5, 33 => 0xe9047484e8ca8c76e89c5326e89a8326e893a73de89105e9e88c20bde86b1d63e8468e6ee82d14fce81637d4e7f6eafde78988b9e7851211e7583da8e7570272e6e2981ae6e16e7fe684d16de6639b4ce64615b7e5f53613e5e0dda1e5cd45f9e5c58ed0e5c555b1e5be898fe5a61f7fe57df15be571aee2e5595db1e4d82172e4c6e5a1e4b568c6e4a94af2e452b675e44aebf5e4377644e42d79d4e42590a8e421dd8ce4193ee9e4001f40e3be9c07e39b043de35affb7e353d76ee345253be336caffe32fa99fe3147450e2eb25aee2e8ac23e2e643bfe2c167f2e26ef302e2430cb6e23ba5a6e22ddfc0e22bfed6e2202626e21b2e8ee218f1b6e1fb89e9
  | 5, 34 => 0xef9eb90cef8e8379ef7aa2b2ef6efd35ef5d5b32ef5723cbef4c9754ef4242e9ef2cd4afef116797ef0c5b0beef4ccbceec5082eeea0a280ee77df23ee72205cee5ccd67ee2910e8edfc0876edfc05c6edf4defcede2a989edddf8bfedd5cedded77e53bed6174e0ed34b056ed2080b4ecf9acf2eceee5d2ecbc81faecb25339ecafd30eeca07715ec76a452ec7548f5ec6d074dec613371ec60a142ec3893f4ec2dbfe6ec258f5bec13261debda34f6ebce6b9febbce1f4ebaf3e27eb2b96f7eb25c321eb1997c8eb198c75eb196925eb0e4f74eae9e9e7eadce507eacbcce9eaaa7065ea9e43f1ea71cc7bea522881ea48281ee9ea2c2be9c0672de9a082d6
  | 5, 35 => 0xf7947d6cf74900dbf73b69e1f72f3652f6ec72e8f6977b13f675d6ebf60e4319f5ee9fc6f5cbf459f5c71382f5bfb1a5f5b00a79f5a1031af59486a3f55579f5f515756ff512d53af5044af8f4d4e24cf4b1b9d2f4a59b66f4a3e99ef453bc7cf41db79df4152430f41451b4f3d78acbf3c05260f3b91ac2f3b55381f3a81d78f39372c7f38a149ef358fb77f2fbc46bf2f7cdc0f2f6b85af2e29c24f2de65c7f2bf7ec2f28ef96ff26865d8f2376b8cf228e899f21adc55f2084282f1f89dc2f1c9f838f1654117f0d07f9bf0a809e2f09194f7f08166dcf069cf09f044e0c0f02eeb25f02ae3fdf00ac4e1efff6056eff9acb1efe237c5efbf5f23efaed457
  | 5, 36 => 0xfe49ff80fe339ac4fe2fa24ffe2730e1fe26ebd8fe26a31efe1ba929fddd0fc9fdb33a78fdadc906fda55aedfd8456f9fd6052d9fd025262fce83794fcae15ddfc9454c3fc8c0106fc72a47afc2be4e1fc02a023fbff9680fbb22053fb86be70fb7adce5fb51190afb2b5344fb02c71efaf3ce94faedb535fae888b5fac7f9a1fa824b15fa58ef37fa120170fa010426f9e7b16ef9dff68bf98afeb6f979f231f95aa1ebf93b1467f939de55f937d57af92bd388f91bfdfaf913eae4f8f64215f8ea5f4df8cb3a5ef87a5977f875a923f86d0a80f85ee242f857a97bf856439ff847c0dff835737bf818cdfbf7d93232f7d6e00cf7d4bd44f7d2b58bf7cdbc70
  | 5, 37 => 0xffdf3cb1ffc430e0ffb67e2eff82fd17ff63fe0eff603d84ff01be9bfedc2df0fed34025fecfe0ddfecf3fcbfebcca50fe826d85fe81c99efe56c763
  | 6, 0 => 0x6a464830686fc82066de59e0663915e065367880642a5a1061abdaa05fb3b0a059acdcd058ab70d054ed2da050879f304e80cf904d72c8c04d72c8a04b89283046e6188044910c7043adb0d03e5e33803dcd59703942127037b4171037a9f70036ef9f303408418033b7923031e0174030f8dd202f9900802f6d56b025e536a02509ffd0249d38f0249025e023ea333021a367e0217c63f01f4d04401d2b98a01c53ea901b7b6db01a12d6d018e146b018575c8017a1cec01660a8e0161719e0134414a011a4a89010f7dea0104dbee00d8a5f800d3c30000b71f59009ded80008bae4b008178ca007a9e5b00609e000039d05f0033943b0027e1bb00208033
  | 6, 1 => 0xd5fe7c00d5f99b90d5a5ec60d34896e0d1f849c0d1656600cfb1c480cf41c3f0cebd8840cdf91990cbd1bf30c6590cb0c2aff3f0c0dd2db0bfd998d0bf8f3590be9948d0bd4ba020bd276580bc999850b7c23580b76845a0b2db88c0b218c850b1f61000b174bd30ae19bbb0aae2def0aa2e64e0a9869e30a746b020a0fdb5e09fe08e109f82c0d09ee9c8409e407e109984b410957d5fa09574efb0955b2eb093c3ec50913b20a08df499808a3e65c0877d461086ca9f2085584f1084ef1b0083ecc8e08340c5307ae82dd07a27b0f07931eca076a8031075955a207368e6507318ca606f0c6a606e5ecde06e0284006e0251306d518f106ce236306c5dca4
  | 6, 2 => 0x1344ef1b1335c95c12bccb8b12b6690b128b975f1277d5a0126ee3f212462403120fb015120bedaf120be5731209cc0411daf5eb11d7dd9311d4983211cb116011b13bff11aa1a16118f348c114ccdae11480d771141be5f113e60de1128ad6811047d0e10fa213210ea2fa210b0ed7410a7cab5108bca181087249e107ef9c7107ef34e106871af105bdfdb102cfb60100f9f4b100f93a51008ee750fc971360fbb78480fb6b0250f9b1c450f68e5460f668a260f2132e60f1cedcc0ed5d7c70ec594c00ea4f6ce0e3891d20e355d0c0e2bb9c40e0a57a60e07698b0dee35f70deb1ba50dab4d7e0da34c6a0d993e220d8f75130d6cd86c0d68b8170d644ec9
  | 6, 3 => 0x1afd6f9a1acffa231abeaea51a7cfcf91a65bf9e1a5857eb1a57d5791a438b201a3eb68f1a383fc01a12582d1a0531dc19e4041e19e0cf5819dedb591992970e194ef77d18e4846418c4b5bc18a8a57018a011ed189e15c618485ad8183375b218301b391822d3b217d55d851792cd00178adc2f17635969174c928817186002170f1ce4170be81e16c15205168930a7166bc2fb161a497615e75d0b15b9438615ae186e15974b4f1577d1ca156dac6f152e9c4b152e804d1512b7fc150126c714faf9d014f9d6bb14ded68314c8b30114a4e72d14a024971482279a1481a5d9145df1ec143e94fc13e6f75513c6a08413b0c00013603a42135bc82b134f5a8d
  | 6, 4 => 0x226b5c0721fe764821e8cc2d21b8501f21b2940a219c9e6f21982cc1216c358f2147a69a211bfea020fc36c320ed1a2520b0bc2720aff63320a73eee1fe151ab1fb59f3e1f9c9c2d1f96c4321f69b9101f4747cd1f41cc5d1f1a0f711f0a6ab31f0435ca1ef8b0971edfd0e11ed2f8571ecf282a1eab3a6a1e80bc1f1e7b25681e63b0cd1e52635a1e39950a1e3345f21e2006831dd70b281d9b73301d9342a51d60ecd21d5b100c1d52e5351d467b5b1d3aa6d81d332a531cef7c971ceb1e041cccf2e21c84a30f1c7bd1441c68a3a71c5d52ed1c4864cf1c44526c1c0339151bdf7fc51bd7bce11bd76a981b9e5fcf1b9823ab1b62f3b11b0d0e131b02a193
  | 6, 5 => 0x28db123828acde1728a41797287384362855922c28463d9f28416cee28369ddf2823782e28198fa227cf3ba927b4220227aec78b27937beb278170ca277bf663276eade727574731272dffd226e7e7982695655f268328b926768179265b224126119ce825dd368a25d7d36825ae3a632593937f256d5c81255c5f3925500bbb25453e15253b04c1253a735c252e05aa2516987924a3982524a317a1249d09352470dec3246fde93242bdbe92406b4b523f8e3ca23d6192223ce45fe23c441bc23a735cc23a2d135239788c123888f9f2381214d237167fb235d1c152342b80d233fae69233397ca23197fa922e989e022e65a7622d8f6af22bde51222768640
  | 6, 6 => 0x2ddf7d8d2ddea1b82da645e52d9e44482d6d49ca2d505db82d37886f2d2ee9cc2d1ed8002d09f71d2cb86def2c97dba62c9232422c707a682c63761a2c3bfb0c2c2678252c1e9e4c2bfe6a6a2bfcbe392beffe5f2bd0a4de2bc6a2812bbfa7942b9b068a2b8dd1d32b87372c2b71aaac2b6f7f272b5564b82b4e1bc32b3acce62b318cf22adc7d122ad28e522ac8c5412ab3f3e92aa8c7b12aa588c42aa422e32a9efa1c2a7bc2a32a79a9472a57c14a2a3493982a2c2e6b2a24c05c2a1a66c92a06fa8229f67bfd29dca59729b7aac7299e184b296cb5202967988529662241294fbcb2294867602942708e29313e5b291d8b9e291b83cc28fac4dd28e2583c
  | 6, 7 => 0x337ab6e4336423b93357142733341c96332b7acc33185871330f906233021c5232e9980032b121f8329f222c3290cc4932805cb23258a707324de6cc3222acaf31d877e631bc558831acf94331a69ae031a20333319814c2317b8dac317014f631675db3315b1e2931548d0631339a77312695d730fff0b230f4204630eb81a330e7ea6e30932bbb3091e393307e3f49307aacec303cf315302869d83022bbbb2ffa2e9f2fe5468c2fc01dae2fbfca682fb7b2ca2fadcf9c2fa8435b2fa14e0e2f949f222f92998c2f44623c2f4135bc2f0de8602ee36a442ee135c72ebfea7a2ea7f3432e9f244d2e9ddd102e8a17362e36411e2e10b5cd2dfc18d62dedc5b7
  | 6, 8 => 0x3b4aebbb3b390e813b30fb213b2f10213b2c8cf33ae1623b3adff07b3adbd9413ac721b63ab4ec433a4a27f53a33b79a3a0157b139f2c36e39debfc539cbefac39800fd939617dce3929239f390ad6ae38af330738a4904c388180e1385c4ce8384d0b5b380f04cf37abfa24377cb31f374756ef3727bb4a371a6ad836fabe0c368e3f15368dcdc536851af9366e5928363b83f3362f061135df0a5c35d6b73e35bf5c6e3580c985356cc5e03558904d353b926935297d9a351c7e273518d1283506d0c334cdaf7334ae77e3347241213467675934675491345bcb733459800e340876fd33fae9fc33e274d133c4201c33b4dad433b373b2338c48d933808aac
  | 6, 9 => 0x41c00f7741b893314184d4e74183fc8c413369d241323a7b4125ff3640dd42a640d0d50840a4100d4092951a40859d74407a603240790c6d4058e477403d9d45401c75de3fce07253fc8fb143fc8c01c3fb8debb3f906b593f465b933f42f52c3f09ae463efbc3f13eda853c3ece38293e7bbf613e576b7f3e4ca5bc3e3267ef3e0074423de30afb3dd3a3ce3d9119c63d82d8c63d5a2d403d13990f3cfc086f3cebb6323ce9e2cd3cccfae63ccbef6b3c70fbc63c60c6333c5ffe7c3c2f9dec3c116f4e3bf1abb73bea8b883bde9dc53bd2e0c53bc911ad3bba0c4d3ba6e2db3b9a6fe93b997ad63b76a4d13b72e53a3b72e5383b6c96203b6b04883b67b4e5
  | 6, 10 => 0x4866f66b48572e50484a903f47df12c547d44efe47badcd147bacb6f47a4d04e4793d2a847657e99476055d4474e5dda4715f5c5471411894704f1fa46de7a2f46d477b846d346e046c9225e46b2ab334668ed9b464c34eb462ce4a54613f5c6460eb622460a183445fe164245e625a945df29e645c884cf45bca20745a59ac3456f2de04554aa9f454c9c314542e900453124fc4529ec3545288659451a360b4514477b44f9d6f644ee924e44dc2d2744d38e8444a4c88d44a29396449fff2a4490975f44698e5043d8350943933ba0438cbb26435ce34f434aed16427345d442714e4842704cce4266c95d4266b9a5424afe0f421e4dff41fc607741f85856
  | 6, 11 => 0x4f2cbbbd4f14a2f84f0c37a54ef828bf4ee509f94eda651f4ebac1ea4eb8823e4e6d46c54e3170ae4e1982264deea4624ddc7c964dc260824db2763c4d99f76d4d99ea054d6fc04a4d311a894d2a63074d20e4f84d1188b34cf6e4354ce3f2874ccb57904cac44e84caaaa4d4c795f144c3e07664c3303fd4c13a3ee4bd43e294bcc58034bae70aa4ba582df4ba223974ba00f404b8bd6104b7ab78a4b5368354b3bdda54b17f1e64af8e5d84ada4daa4ad45fb04aaf216d4a62e0dd4a43474b4a402e9e49fd0b2149c97a8749bdce3b49a9ca9649a60212499b200a4968d6664944e73449354274492fbefa492eec7e48efef5f48bb32f048a46c0f48986a6e
  | 6, 12 => 0x56e11a4656dbed9856d55d5456c5360856b44cae56895655568424bd56646bfe5645f6aa5645f1ab55f87b7e55f7700a55ea7f5755c7b81a55b8185a55a9a52b555ae64f5559151555199f6a550754d354ff0f53546c4d3a5458736e542d892b5412ea98540b0bdb53cf5ddc53c3f26053bbc7e0531789f253150dfa52f3537f52de947552d76c2552bc7f3c5289a14652835e77525e85c5525c0ea1524bd2645216d46e51f6b8d251dcae5051d39e3851641d705126f04d5119033c50f2e27650ea75ca50dfe98450d2539150ae007c5067d4f15055d31b504028eb503f5f8d500cfd464ff9fd8a4ff27d534fe9dec94fb3a9874f8736fa4f83988a4f65dc82
  | 6, 13 => 0x5d6519e15d60efe75d3a00f45d2cf4155d29bdd65d174f025ce667a15ca904ef5c96c9eb5c8c5b715c8966795c8794f55c6caeeb5c329d205c209ec85c0b91b15bf16f985bea2ce45bd6314c5b9cb6b75b85f5ea5b8155e85b81054e5b6f40325b1fbec35b0366105ab902ea5ab064475aa5cfde5aa466b15a8b71985a69e95b5a2506605a0505f75a04e10d59efddbf59d742e159b9187859a018c759824b0c5972c57059521f595916fd9d58d2cb0458d0b68758ce66fa58b4eef758b0171458a4b912585408cd5839471b58189d78580ac9a957fe219257fb23c257cbd53d57c48dec5790fd2a577717bf57696d4d573510115730c1c457203474571f92c6
  | 6, 14 => 0x642c2f72640c8a3a6408fb7f63e6a24463963978638c559163712c6563700038633a311a6321946562fe746762dcea0962d91e1562c4e544629df8a262776f1762715a546257ca396222efda61f163f761d618d061c1ef7961abfadd618a6124616e1f3f616177ff615be2c0614181e56135a2156135694f6112bf4e61118537610e5071610047b060c2d4c2609fd935609b18fe609930e960949417608151896065c1e7605dc7bb605a385c603b43cb6031a7e3601b9ff05ffae91a5fecda825feb75605fcb493c5fc8bacc5fc56c175f967d8b5f5ce7b65f31a8845f2bdea75f1c7cbd5ef04ac75edc98a45edbe4835e9ea92a5e98e1545e8139c65d81ebea
  | 6, 15 => 0x6c85c5246c4614af6b9b70566b91b8996b6485766b3cc0c46afbc7176aebc66a6ae525256ade1c876abd6db46aa537f56a8e16676a457fc46a39a3af6a38881e6a1365266a131c5869f2764169d2b93469be248369aae1006996001e6992e9c9698091e469783df76971109c6952ffca694889f168f45fb568c5dd9168c53fd9685524e568298c12680de2bc67eda97f67b6768067959f30678e826b6738082b67243c9366df524066c49f67668ad63f664dbe5866260ac76623e6706612e92665d1ba9c65b8b85865ad5a1b659eea6f656d54fd6525cfe4651f8a1e65071b2864ce33d064c0b7f664990a2d648ec9856472ed17646827f1644569a3642ff7f7
  | 6, 16 => 0x7367a819735eb062734378557341d5d0733fd1eb72f7d1de72e4a2a472cd350672962d1e728f307d728930b0726c8b307237afdb71d1a3fc71ab508f719cbe107182f3877179359b7159af84714f0ec77149bf137120df8e710e35a17101989a70fe1ea370eb384870a9b3a17098812f703670c3701bb0317013a29a7003c7ae6ff1c7496fb757916fad90d96f9735e96f625fbc6f417c346f38bd906ecd6b576ecc98d96e89dbb56e7a7ce96e7057906e420aad6e35090d6e2b48006e210eac6e0cd7f76ded12d86dddd1d36dd81a436dad16196dacb8ac6d687f856d64220c6d322e5f6d2658536d11e5d46ce2b6a46cced4886ccabebf6cc46fa76c8b28c1
  | 6, 17 => 0x7ae0c3657aad40587a9cea167a79d65e7a630f7d7a3352a77a2599d97a0ca06579fad98f79d6ba4c79bd8de279af88a2799ed38a790fe1ba78bf531b78bd58207873d055786dcf4c785bc82578441d627830ccfe78205e7d7806f7ad77e45b5877c4c1c6779f71057701d31276fe712576f2d3fe76e7509476d2ba3e76c661af76920ff1767169da7644fc0a763af31f75f9a3ff75f0043575ea579675e870e675e3f66c75cd177b75a4d63f758efe97757172b2756e8ab8756116a875428d0c7541726a7505256b74ef8ad774b0ebbe74a2c69d748db89e7465bea5744beb627436ea837405bf827403e15d73e7088173e27a677390309d737c6531736fbb2f
  | 6, 18 => 0x8205a6f781f872ad81ef65af81eba06481e72b9a81be3d6681a37ad881a1ef828189eb85814cf7ad814b0c358139aa13812fdf5781290b8d80f50eba80df108180b37b5580b19afd80a7988d805ca9a3801d1d398015c13e800e66227ff8dc557ff0fd8a7ff09de27fe1d31c7fdda3fb7f7473e87f7119aa7f2ac6117ef2e6fe7ee48c677ea1342b7e976dc37e4249a77e2f7af77dc6af3b7d9187cf7d632acb7d54f01e7d3197be7d28a73a7d0ea9d77d0e32f67cfa81137cae36387c9324ac7c9296337c8db2207c895d887c86e6627c6fcb6d7c4225697c39fcb97bc4741d7b9b20d27b9afca17b8f06937b81244f7b6556b87b2038117b0d75827b01a41d
  | 6, 19 => 0x8a2aa48b8a02d79089e8f9b789df90e589cc7cf789c7ebf089ae2a4b898d9d70896a05a6895703908933ef1a891440638911a58988f3b37f88e5dd5c88d99ae888a2c35b889707d08883d9768800fa3187f568d787e7ff138786674d87865b888781f23b8770d58487639277874c5a0c871dcf0a871798f686fe421f86c6356686bdb2c186aebed586905b1d865f2e5a863c817b8631918f85c54430859d3da9856dc61e855705b18512780f84f892e3847b1b848476d67e84609f03843d4578840b78f8839294a7838fd5538365f3e3833e7fc8831a8b258305e83d82e5422682da8f9082d806c382d34070829c979b82694b2f8249dcad824958658214cdad
  | 6, 20 => 0x8fbfd2288fb92d948f345fee8f2903208f201d358f1dc81b8f016ff78ef92d288ef4c00d8ee35ef08ed9eecc8ec8d0468ec84bfe8eb160628ea1777a8e92ffb28e8141e48e5157a78e4809e78e2d90c38e29c4e18e150ee38e08df1e8ddff9328ddf42368ddbb2d78d9ad7fb8d8b015d8d6a00728d497c4b8d2e17ab8d2401118d163af88d0d9c558d0caaff8cde62318cddcf718cc4e8f88cc3dd268cab4f258c96cd7c8c9642138c5606df8c4f13f68c1a5bcf8c02b4418bfeb17f8bb3cd178ba926368b8523c78b7cdfe78b5ebd378b4406b78b2b1f718b1a2d468b0366658afb68228af50afe8ac5f0c18aae6e908a924d7d8a81470e8a7825e28a5178e0
  | 6, 21 => 0x9576aec995679887953714379521b6f4951110da94c2396794bd17d594ad0fc594abfe16947d3e389476fb6994705785946d41929458229f94551a0a942e024094166da794086bef93daa9ea93cf436593c6070293a8acd293a560eb9394bc3e936b887f93577c4c934528ff930d31209309ef8392f0b55292b5c4ff92af847292a74a5f9281d1d392695ebe92620e45925b4777925463d39250a724922af11f9228db05922465559210440091f9e73991a2e4379156ce1f9139d0b2912d6b66912058af911d23e9910277fd90fd008b90dd3bfe90ae528e9089820b906680159062c2d6904ebe31903dc0e9901899b5900ec8ec900c12b88ff022f48fc34e53
  | 6, 22 => 0x9b860f849b8118709b58e2659b552d529b247b5e9b0a9a8f9b017c319af31ac79ab3b1529ab1094d9a92a69f9a74e5e99a6ed5799a6e49109a2d593199e58dff99c20daa99b564b999ab533499940a67994a675a9924305e98f32d6798e8f59a98cf388998cc54bb98b8b7d798b7729d988342d598733947985044ca984be66d9846c5b29844012b98372bc79826b270982619d29825c31a982007f297faa9a897f4e25d97d121fd97cf5390976638eb9762f809975e09a99729942397283bd6971cc86796f9b87296f7197b96b37c53968ea179968da7a396764fbb966d96da9669c2489647e9509600eebd96003b4395f0d42895c79eed95bc905c957814a5
  | 6, 23 => 0xa18b7a28a1855bd8a180fb33a171addca16e7153a16882fca14425f5a11dabbfa101edaea1004b33a0cc317da0c3504ba0b2d00ea0794c59a01310b2a0042b8d9ff9ec239ff47eb39fa2df5c9f8bee6b9f61963f9f4ccf0a9f4a1a569f2175629f11766c9ef058f99ee9e3a69edd9c659ed089429ecf9abd9e89622d9e8313159e812ffe9e7f991e9e7e52de9e5af6be9e2b58459e2422109e0f02e29dd6636b9db1761d9d8af3d69d6a36679d461d139d22a99f9d1f4fe09d02406b9cf80cc99cde56cf9cba6a859cb0d35b9c9bd24c9c9417369c7d25bf9c747b8d9c73ebdc9c7379749c4e13549c44513e9c439ff19bfdb5d49bbce2de9badda3a9b934ebd
  | 6, 24 => 0xa8d12645a8cea1e8a8b1cfcca86f02fea86b6705a85b4ac4a854fd72a7d08b5ca7a71454a78e1ae0a77999e5a75f28b3a71ee0c4a6f2c9b5a6edc912a67f3ea2a67caf1fa667f5d5a6616a0ba65cfef2a627b74aa612fe00a5c587d3a5a323f7a5a0b597a59bc3d9a576421da547b588a546cc04a5408d38a53f7cb3a511f204a50876e8a4ce9516a4b6c48fa46caaf1a44d3c12a4351326a41a4ca3a3f6324aa3c9ab4ba3c1ffc4a39355c3a36a6ac8a356d1aca3508edda32d59cca2f38e6da2e8f9caa2c3e938a2bb3a9da2b747b1a2a3f1d6a2a16d06a29a3e21a299fad4a26fc468a26a9579a245464ca240eb11a21cc874a1e07774a1cd65dda1ca48c6
  | 6, 25 => 0xae4fc93fae3650b9ae2e6edbae2539b9addabe58adc4aa16adbee3ecadb82b8cad973bb9ad96b9e7ad613514ad59c440ad339839ad1309cbad0d8685ad0c3d3facfe8c33acf92256acf5ed90acd6abcdacc0478bacbf010aacb88eb0ac8af16dac725f7cac6a0935ac4dd1e6ac4063f4abeef870abeb6c1fabe7cee9aba25059ab8dc76eab80d7bbab6fda71ab675468ab54da2cab0d508faacf896aaaa15570aa9d8151aa82c12faa7bfb8eaa40ad0baa35fd79aa2c72baaa23b416aa0ad803a9f33b4ea9e49f53a9e42e03a9b51f60a9acda06a994bdc6a9770062a96934aca95a0abaa93790fca91ee510a91c9b4da8ffd764a8fb72d7a8f2e182a8e27664
  | 6, 26 => 0xb59836deb58994f8b57ffc75b5634bacb528e8e0b50a6e8db4e50cf2b4d9dbccb4cd17f0b4c4d72db4b6510fb489ca10b47e2067b478db6bb3ed7891b39c7b96b3857c45b371bd4eb371b309b33dcbb3b32ef290b3229f10b304c203b2c6dad2b2a07cc1b29db3efb28eee65b286d64cb24dd5f0b216fc43b2136821b1cc5a46b1be704cb18e6a38b1197e55b0f07a6eb0ba0ae8b0b4e061b0b07e2ab0a24a14b04fc510b0421670b0347e80b02d8392b018ca21b012495cb00d6de1af9dbb2aaf957969af810ed6af70e02aaf43afd6af3e80e7af2a0cf3af2369fdaf1f71ebaef0b608aee98912aece7228aec32049aeacc9a5aea85b8aae95ee56ae875b5f
  | 6, 27 => 0xbd128544bd0ba69ebcffc433bc861f38bc7aa7a3bc6ef383bc5cb0fcbc1c7b62bc140213bc101c4ebbe947f9bbc7838dbb9c9183bb8d0a06bb64a873bb1c5276bb18b272bae57dc6baccc9a2bacb8362bab5ec7abab54bd8baaea9c6ba78e6d1ba5f6a6eba456e5db9f9fd7ab9ee6196b9e4288eb9d1edb4b9b9687fb9b675edb9a29529b996b261b93bd204b92919a4b921bd54b8ec3dc2b8d9567cb8d76147b8ccc57fb87b67b3b86fa44ab854c329b8476b3cb81dd1c8b7ff047ab7d67610b7c79c6fb7726503b74dc2a5b6eeb4e7b6ec02d9b6e75486b6e36436b6acc91eb6890aceb63d201ab62720a9b5fcf187b5cf5e45b5bb721ab5a28d56b59dd8a9
  | 6, 28 => 0xc2e91302c2e38f9ac2d71b08c2bab3a0c2b6c07dc2783236c26f5619c26ce8c1c24e88fdc2482579c247fc51c2375092c21fc3bfc1e938a5c1d99d1ac1d80e79c1d05601c1a19774c1868c40c1709cefc161bb2ac110f453c1043b65c0d5ff0ec0986e9bc063a49ec055721ac03f8a29c01bd974c01b53ffc007c8cfbfead939bfcdddd2bf74682fbf5ac1babf3b9a3fbf1f705abef6f3c9bed8489abed34818bea1d32abe9cfb2fbe9c72dfbe9a56e4be912185be82fa60be7976c2be29764ebe247eedbe08a761be0581abbdfa1b28bdf0dec3bdd3ca35bdc465dcbdb9411bbda52353bd719d6fbd69097dbd5c5f8fbd414ca3bd3b8355bd27df0bbd1b348f
  | 6, 29 => 0xc89b4b79c863ac0fc8631ba3c85a7d00c8558d92c84bb5a1c8365c6cc83283c8c81635e2c814eadec7f66064c7d14844c7ca42aec7bc115dc7b8dc97c7aed3acc75ff78cc75b4efdc7586c8dc744a490c7284e88c722e48ac70374b8c6aaf773c67f2c73c67ce3bdc6758f6ec674a7e2c65880edc6385c18c61be8ccc618497dc6057aacc60425b6c5c8402dc5c351a8c5b0a82dc5a53c7bc58f9adac56f6773c555cda0c54f5321c54d1910c521f146c4e93967c4dbe10ec48ebad5c45830f2c430218dc42cb0e3c428022cc41209f1c3ef1155c3e2bdd5c3c2579ec380b48cc3635d84c34b599ec346f511c33e0ad7c331dabec32bbcb7c322c68dc2fe71b7
  | 6, 30 => 0xcf3cc9c7cf105967ceba39ebce93e8face69af39ce45f285ce02435fcdf827a6cde7fdd0cddbda3dcdb1533bcd86e268cd7b669ecd5c5b66cd0d68e6ccefc4e2cce8a7f0ccdbc13dcccec997cc9df00dcc899ee1cc77a6e7cc6e0cfbcc4d28cbcc24c738cc10caa3cbd9ec72cbc6cdaccba73386cba59c8bcb7fcd71cb75593bcb70530fcb691a11cb4db95ccb414580cb1728e1cb12b417cad907bcca87f96dca83bae6ca7e91dbca798744ca7694b2ca324dd6ca1d4cc7ca1591b1ca05cf74c9f5cf35c9df920cc9a5a831c99178ddc98b1e33c98a9a37c98569ddc977b82fc92e5c5ec8f53f5fc8f37b21c8e83791c8ba27e9c8a92aa1c8a92a9fc8a41432
  | 6, 31 => 0xd5401550d53d1c49d5310000d52184d2d51df7efd5184fb7d4f33cead4eccfa8d4d081c2d4c85914d47deec0d4503bddd433079ad41d6feed40db6b1d40bb02ed401f827d3e87eacd3e49013d3dff723d3d231a6d3be907cd3bdb14bd3a3ae5dd3a1d823d39386d7d36f8723d36a6747d35e847fd35e2fcdd31f1b0ad310b9a0d3081b16d2efd43ad2e87c61d2e5a02ed2dca78dd2d68467d2a469c9d28e47a0d23ad8c8d1f63bf3d1a471a6d19be843d17a9a45d152a8eed137be73d132dfd6d11ad9bfd1008ed6d0dcf70cd0a40097d06daf40d06293b7d0220abdd01ae07fd008abd5cff50a68cfe9fbb3cfb7efc8cfafb52acf9e42efcf628333cf541cdf
  | 6, 32 => 0xdace4d00daac54c9da7a9cd1da412e48da3a4febda32cda3da10034ad9b513ead9959647d9888e79d97a46aed9694964d93c9220d92db888d923cad4d922f84dd9025236d8e4b611d8dca3bfd8d654a7d8916709d87c3022d85103e5d84f22a1d84f0ea7d84ad2d6d82ff916d8259120d81ba260d80ee76dd8043baad7fa16d2d7d6e731d7cb7285d7b34f67d7a01e30d78cdf1ad780b14ad7770711d77655acd773ad9bd75eee7ad75e6ffad7527d49d73d0282d72c1efad709f6a5d702de17d6fd8574d6fce745d6f87addd6da042dd6d1a172d69588efd68151dfd66a6e0fd6336bb9d6334a47d612a6aad5cd281ad59ebfe0d59ab234d58e1357d5758b00
  | 6, 33 => 0xe1272d56e0b4ab9de0b3e291e0a8919ce08c224ae08076ede07a18dbe0780e8de077fd2be06b6d13e0676b06e0500c12e00dfa98dff473c7dfd1d03adfbeadbcdfb98b9cdfb69e99dfaf89bbdf8e2a40df88e332df7e90c8df785537df62330edf2cfe39df0d3b39def7efb1def04621ded1f3c1dea29a47de9d3c6dde706ab1de50fbddde4da272de35a242de027755de002c45ddf98ddedda63123dd9be002dd8ee85cdd8b8d82dd899000dd722981dd5fb68fdd5beaa5dd5bc4c5dd4f15d9dd3de437dc9b9616dc5c24bfdc30d6bcdbea98eedbd5d480dbc23b64db5dcf1ddb462491db3c78dadb23fb19db2156b7daf659e6dadd887edadb3ebbdad1858e
  | 6, 34 => 0xe7a0b824e79ddc5ce79aa94ae7792559e75c1fc0e75aaef5e72b5a7ae7242d84e71a4bd1e71519b6e713891de6e16e7fe6d662a5e6d2c56fe6cf4971e698377ae66a0735e64e321ce6136c57e5f11ec5e5e29633e5de16b4e5d63da4e5c09d5fe5acac21e590a087e58877d7e53a0194e5105aa2e50b4fc5e5077970e503e484e4f65b25e4cf3d20e4caa8b8e4c9801ce4a015e6e47fb44ce47e66ade468cf01e42fc184e3e86d80e3da6186e36c5329e3350ffde30a4f9de305aa23e303f117e2fd78d3e2f4acd9e2e643bfe2c486fce2a84c1fe28f1dcee288262ae279cdb9e24833cde21db379e1fa55e6e1f27430e1a5f85ce1990ca5e1441a45e12e4c89
  | 6, 35 => 0xeeca4a0ceeb4a1c6ee4d0bd1ee0a02b7ee03a096edff95a4edf91a29edddf8bfedd8d806edd6ec95edd37661edab8735ed89434aed71ccd2ed3b5674ed21bac7ed01f2c9ecf0f581ece060cfecd68b30ecbc81faec7dc6fbec78f99cec74e8feec6cfdccec498ba2ec4173b3ec23994aebe1757cebd0ed24ebce8839ebac61c0eb9b74b0eb7b95a3eb78e9e0eb6923b0eb269dceeb0e4f74ea651535ea4e0c93ea3be1cee9f914bee9d3b459e9a392f2e9900763e985e83de96dc51fe95ff09ae94069ade9116220e8eb229ce8e703aae8bbf948e898ed4ae8962ac7e881b06de871f856e8468e6ee84679c6e8074bfce7fe0051e7ee2e51e7c6e8d8e7ad05d2
  | 6, 36 => 0xf5a2475ef5966559f54ced9ff53f57faf53d8bd8f4e4f400f4c61f0bf4863f95f47f6bcbf436d5a4f42c71eef41d6aa2f414f7e1f3dbaa48f3d9a28ef3b73725f3b559edf399a09df3606218f339ec7ef2f3ab32f2de65c7f2d40262f2cfac3ef2b7021df2aedb2ef28e7083f27b5a5ef271135af259cb4ef23f7c0bf1e7e2b8f1a97ca7f1a97131f186d341f183e080f1740154f168b061f14e2cf1f12ee8abf11e9f78f1141a58f1130eddf0ff41a4f0e23652f0d5cf34f0ccd419f0b6cc26f0b1cb77f076bd5ef0650a15f05e28e4f0548c2bf02eb54ff00574c6eff9acb1efd99591efb40396efa13e3aef95f759ef70f430ef5d5b32eef1af11eecee51a
  | 6, 37 => 0xfb666129fb575a6ffb2bbfd5fb1a6652fad85279fac5d469faaabd68fa9c5b98fa85ce47fa45b840fa4506d2fa4323d5fa315ad2fa2a093bfa1614a5fa13425afa120170fa010426f9f87e1df9d5ccb6f9c999e9f9b44c3df9ab4161f99bca11f956498cf940e93af923e91cf913eae4f8f784b8f8f01cf2f8efb471f8ebf165f8c6e25ff8bec0bbf8a273a7f88ca249f7e81749f7d4bd44f795662cf747a782f737b629f7221daaf714710ef6ee6418f6eb2f52f6e25c4af6d5cc04f6b2343af6afd6d9f6851e70f674f59cf65c487bf63c898bf63ba264f62156baf61b2b4cf60dbd9ef5fb86a7f5f9367ef5eede07f5e5e324f5e445bef5b679e8f5b00a79
  | 6, 38 => 0xffeca251ffce685dffbc5343ff8d97bfff4b52e1ff40054aff3fcce0ff28221dff1d62beff17a769fed34025fed03543feb938eefe7b43befe339ac4fe26a31efe0d0c5cfde9683dfdd8533bfda07f94fd8b62dcfd8ab794fd895c40fd474ac6fd441600fd015c28fce3fdaefcaab3f0fc9b670bfc7291b2fc71440cfc41d253fc3f2303fc260978fbf2634ffbbb58fe
  | 7, 0 => 0x148116661436277c14323a461425ad8b141bc73a13fcd11813dd42711346ea9c132011f0130a9ed2129a82e7122195db11cc9e06114ad6b011273ee610d2471110c1540f0fcfe6a20fbb55bc0f1a68330f09934c0eabdfd40ea8d73f0e07698b0d8f75130d23e5da0cbd1bf30c8603d50bd4ba020baa8b540b7415e40ad7c4650aa27b660a917e1e0a43e0290a138f5d0a0dc60f094cea5d093f54b808bb8ab308aab5cc07b7c08007b733e30792fd70073adb6407318ca606b67e5f06ab731606a4306e054daa6d045353780444a7bd04284c3603da4e7803c0f7a1038556a303427483025ff32b01b74fac018893c9016b75b801339bf4009ded800001354a
  | 7, 1 => 0x2ac8c5412a612b162a5dd03c2a1026f12a08d8672a00c09929bb2f1c2942708e2903197628ae21a128a56973288224582818674b27ad8175274cdf8b263b8c1e25f60d8e25d494f025a8976125495d922523469f24d67e6423cabd972353949923058d0122e4b12a22e1b49e228cbcc9226cf4ee220a6b0a22082976220342ba21729df920efb2a820b0bc2720900567208ff405207bc4b11f5d17a51edf801c1dbe27fd1d3c3b831c7085a91b3bf1f31a5925221a4da95819a10c5118a8a5701877df451792cd00177666d41755fda0170490901701dd7216ef8f8116e7d46b160dc930157b6d591535eec915343e081504c68214e8789c14c8a31e148b1f51
  | 7, 2 => 0x42fce7d64268a813420fce92419861c540feb4a84053770840170edd3ffe67283fc60cf93fa6451c3fa310563f4e18813f2f9e433eabee273e7bbf613d9f16d33d426d4c3ccbef6b3c7380f43c4336ea3c2f9dec3b65df573aec2bd03acb5ce33ac746eb3aa92f4f3a5b86043a1199a639c3383b396e406638f0c88638f0301438d6b795387ed65f37f8e08836e9869e3518d12834992b9233ec8e8b332d13b132cf24e832c3617f32a8805e325c90ee31c8512b31a17fda313b11bb30d64ad7303e95e32fcbafca2fc6ef932fa14e0e2f6f4b7c2f05ee342ed2fc982ecc98a02e9f244d2e4853522c96f5e72c90f0762be2276d2bb36b8a2b6f7f272b5e73b5
  | 7, 3 => 0x570a3f6a562a18b4562991b555b18c5255a1979f554a171b54999cb3542b985c5408d11f526f5f9551d39e385140a442511395cd50e886ee506663e1506663df504d842b5020e54f4ff88c564fee6f694fe1d08c4fd36f224e384d484e33b4584df595584dc344584d3064c24d0c13194d05d6f54cb0df204c8e95fd4c1fdf984befa5784bb13e6a4ba582df4b8b7ba84af8e5d84abadd284a1658ba49c160e549b64068496da9c54951706e48cdac3148ae32ef47e4d2f046e5851446d346e046c884f646908d3f462da9a745a6979e4566c9b44554aa9f4514477b43bfc72643bd720c4392964a43821993437998bd43687a3743473856430ecc45430de51e
  | 7, 4 => 0x6dee415a6d7981a86d27bf976cafd2806c9eae6b6b52fed96b4c730f6b35f3876b298c696b0588ac6ab1e6196a6f08366a2d52c66a293ee969592fc66955fb0068e13b4e6811673f6726803d66ea377966d7749666b31212665e1a3d65ecf6b26550281b641ed54263ee0ffc63de2ad863c9dd6d6399182763905ff963893303628352e16200df056200c30761abe7306098e33e605dc7bb5e837eb95dbc725c5d9b1cc85d5e0cd25d5967585d5136085d3a00f45d2e22955c8768af5c209ec85befb3bb5b97d77a5b9273a65b7aea8b5b079fc65ab2a7f15a6531c45a61b7cd59f1c75659df26a458a4b9125895dc3b583032035793385e5788a3bb574ae9d4
  | 7, 5 => 0x886bbd90883ed8da87f7099f87ae1bfb8781f23b877341d1865ba5f385e47cf5858175c184ba8a70839241a6832646e081be3d6681ad12d781aa5edc814483db8139aa13809662d67fe0b6f67f2029867ecb31b17e7f3bfd7e6a577c7e39a06d7e2a44287e155fa77dd2336c7d64264d7cb789467c9260687c0282627bead79f7b95dfca7ace5b907a6453c17a194e8b79a15a1378cf00f37891ea4e78205e7d77e69f0277cb66a8779b07fb77134e0d76fe712576d2eae9764ab759761046e0759b872e7465bea5742989eb73fa6bab73dbbf0c739881867367a819734371a671ab508f71966c0e7175dadf7142214d70fe1ea3707513ef7003c7ae6e8a92d9
  | 7, 6 => 0xa28a5b14a21176c3a1c26b1ca1c164b8a12ab628a10ca7bda0a670daa03b1ea1a02fff2fa008cda19fe750b49f8ec1f69edb8bbf9e7f991e9deb45f69dc525309d71c91a9d3a17ab9d11a2479c5979b49c0481df9bfbc9b19bb3330e9b8118709ab1094d97a6a26a9781642796daaa4196bd5d6a9576aec99560cb489554558e9521b6f4946615629437c1539432988e93e6544392b8686391e68a359162da1991150f3a904222279001d5a38ef8a4628ecea3318eca9b108e9252318ddf42368daf85608da317c28d2b27318ceeb8988cc2a1278c99c0c38c2b9ac88c205b3b8b04aaa98ad2b6fc8a635c808a3e69d189bdf8ec88ef879588a2c35b888c4f07
  | 7, 7 => 0xb8a062f1b88bc72fb836c830b81a4961b7b767dfb7726503b70acad8b6a4fbeeb6652c83b6500419b5e489c8b50047f1b47e2067b3f67f4db37ce0d4b2f84d81b2e52be0b28d87c9b20cc3cbb1668f9fb0deccf4b0867db4afaf2cc3afac4d82af7be2a7af703b5caf2a0cf3aee56231aeb62111ade0932bad8b9b56ad256473ad03ea9dac87c13aac4728c4ac03eb3eabaedb5eaa8da461a9fc0090a8f2e182a8ddd46ba8bd1493a85503dea84182eca8000c09a7f2017da78b45a4a782a701a776a96ba75db452a6f7491aa6df25fca6725b81a628d7c3a6246213a5a50dbea5264b87a4cd667ca444264ca3f1d580a3ae3052a394f621a2bcc211a299fad4
  | 7, 8 => 0xd26c5aadd21f9272d11b7b35d07f29b6d03e3c8ccfb784e0cfacd24acf4c56c8cf4613f9ced7e9b1ceb96e54cdb1533bcd5c5b66ccc2e09ccc6facbbcc6de8c7cbec3c79cb9d1aa1c9b999b7c98078f2c96efa6ac9685cf2c95ff4dac94be5f4c90c3f73c901a34bc8c4d3ebc86d3f5bc83283c8c8161db7c7355237c6e05a62c6cd1c49c5de0acfc58f9adac52e0adfc516601cc4dbe10ec4c16847c4b69e12c4970480c42cb0e3c343ac94c2bab3a0c26ce8c1c2637d61c1d4335fc17f3b8ac0893e7ec0627357bfeef52ebfbf0af1bf763fd6bf617337be2bf23ebde58338bde0785bbcc40a03bafcc3b9ba6166c9ba2a60feb9e4288eb996b261b94095a9
  | 7, 9 => 0xe9919633e9310871e920560ee8105af9e7f6be18e7a1c643e750cbe9e687a773e67821d7e63cc3d5e637beb3e432437de3f48996e3cbfb2ce3105625e2d33177e2619ff1e1e23fa0e135a299e0e8b061e0daaea9e077a3a5e00dfa98e00c758ddff50ea9df798d19df4871a2dee286bade9926d8de05cc32ddef66a3ddbd358fdd9a6ecedd5bc4c5dd1003a3dcf53c1ddcde5572dcaf9004dc8b704edc379b8cdc15acaedb916760db65426cdb22d2aadab184f0daadf591da7ce07bd9da0484d9b0a4ebd8ec9e89d8d4f6fbd84f22a1d780b14ad6fce745d65fe02ad63c4860d5e7508bd5d9b31fd4eccfa8d4c26ae4d4589e42d406c33bd308ac2cd303d449
  | 7, 10 => 0xff6ff6a9ff1afed4ff17a769fe5d782cfe497487fe0d0c5cfe088057fdebc10ffd474ac6fd441600fd14592afc67bc23fba0b4e2fad85279fa697e73f9f12736f9e292f1f9d15f59f9d0ceedf9d04500f9c8304af97bd718f9733875f8421d2bf7ea9707f7df9349f74e3e48f712efc5f6fb123ef6dd1abdf6c380eaf6bdf7f0f69a847cf6831dc6f5eede07f5eb5451f4b4a85bf479570ef4605d9af42b8c2ff2f71570f1898cbef0c87504f0737d2ff00aae79efea95acef58e2a0eee175d3ee9fa897ee579e92ee3ac5b6edd02266ed9e7437ed959305ed4b8f13ec1c5d10ebc7653beba2cbfceb5555cfea5f065fe9c9278b
  | 8, 0 => 0xf832403bf09e748ee3acecfbe053157bdffe1da6dab184f0d37f2a0dc6739ccdc3a52da3b6283dbab5d345e5b5b37e08a959ab69a954524ca8f2e182a5681ef5a51327209894338791e68a358c205b3b779b07fb70ee41b15ac881b45a61b7cd4a1658ba49c160e546c369f0435560803f2f9e433d426d4c36034b2b330a016d32b509982909de46263615ff18be7f331869875e1504c6820bea93c50444a7bd
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20000008000003e0000100000040000010000004000001
  | 0, 1 => 0x40f80020000008000003ff0001f00000800000200000080
  | 0, 2 => 0x3a00001000000780000300000100000040000017fe000be0
  | 0, 3 => 0x3e10001f07c00f820007c02003e00801f00000f7bc007800
  | 0, 4 => 0xbe00004000001f800008000003fff801ff8000fc00007c40
  | 0, 5 => 0x4000001e00000e0000063000023e00010000004f800020000
  | 0, 6 => 0x7c00083e00001ef7bc0f03de078000037bdec17bdee087c00
  | 0, 7 => 0x7c40003e10001f07fe0f83e007c10003e00801f003e0f8010
  | 0, 8 => 0x8000003ffffc1ff8000ff40007e00003ec0001f40000f9000
  | 0, 9 => 0x8421f84210c4210846108421084010841f08420f800100421
  | 0, 10 => 0x85a108429084212842108c210843ff8421f84210c42108461
  | 0, 11 => 0x87e30843f0fc21f86210fc23087e10843d08421884210bc21
  | 0, 12 => 0xa421084bf08425084211fc2108c210843fffc21ffc210fe21
  | 0, 13 => 0xfc21087e00843f000018fc210c421085e10842d684214fc21
  | 0, 14 => 0xfd21087e50843f18421f87ff0fc3f087e18843f087e1f8431
  | 0, 15 => 0x10040f88020004000001fffff0ffe1087fd0843f88421fb421
  | 1, 0 => 0x108420084200840f800200bff1005f10802f804010be200842
  | 1, 1 => 0x10846108421884210be2108521084250842118421086210842
  | 1, 2 => 0x10be210852108427084210c421085ff8842f88421484210942
  | 1, 3 => 0x17c4000be0000521084250842118421086210842ffc4217c5f
  | 1, 4 => 0x1884210c3f0846108422ffc4217c5ff8be2f885f10be2f8842
  | 1, 5 => 0x1fc63f8fe318c7f084231fc6318c7ff8c63f8c6318fe318c63
  | 1, 6 => 0x2109f2108427c842108407c002000000fff18c7f1ffe3f8fe3
  | 1, 7 => 0x297e5294a52949ffffe4f908427c00010c421084f9084213ff
  | 1, 8 => 0x4211ffa108fa108423e842108403e002000000c6318c5f94a5
  | 1, 9 => 0x4fd294a53f4a5294a528fffff47d08423e00010a4210847d08
  | 1, 10 => 0x633ec6318cffd8c67d8c6319f6318c63180631806000a5294a
  | 1, 11 => 0x739ce739c0739c0739cdfb5ad6b5ad6b3ec6319f6000c7318c
  | 1, 12 => 0x7bdff7bdef7fdef7bdef7bde07bde07bdef001ef03def03def
  | 1, 13 => 0x8421094210846108421084200842008401f002006001000000
  | 1, 14 => 0x8421f84210c42108521084250842118421087e108431084214
  | 1, 15 => 0x843f08421c8421097ff084bf084250fc212842108c210843ff
  | 2, 0 => 0x87e10843ec0021f0001094210846108421fffe10ffe1087e1f
  | 2, 1 => 0x887e10c42d0862108430ffe1087f90843f0ffe1f87e10fc21f
  | 2, 2 => 0x8fe318c7e108631fc6318c7ff8c63f8c6318fe318c63184210
  | 2, 3 => 0x9425084a1084242f88521384290842148120024000011ffe31
  | 2, 4 => 0x94a52fca5294a5097ff284bf29425f84a1297e5094a5284a1f
  | 2, 5 => 0x9cff39ce739ce61084330000097e5294a5f94a5297ff294bf2
  | 2, 6 => 0xe039ce6f7bdef6000018c6318bdef7bdc0000294a5293fce73
  | 2, 7 => 0xef7bd077bd077bde801de83bde83bdef41d0039ce739ce039c
  | 2, 8 => 0xf0000077fdef7bfef41dff41deffa0077bdff7bdef7fdef7bd
  | 2, 9 => 0xf7bdef7bd0f7bde17bdef03def43def781ff7bc0f7bde003de
  | 2, 10 => 0xf8000ffc00023e00009f00001f800007bfef7bdf07bdef7fde
  | 2, 11 => 0xf808007c02003e00801f003fff801f07c00403e00101f00020
  | 2, 12 => 0xf87ffffc3f087e10843f08000f83ffffc1f003e08001f02000
  | 2, 13 => 0xf908427c80003e3f8c7f18c63f8c210fc5f10be21085f10000
  | 2, 14 => 0xfa7e94fd294a7e8fa11f42108fa00007cbf297e5294bf27c84
  | 2, 15 => 0xfc7f18fe318c7f0fffff87e10fc21087e00003ed6b5bf6318c
  | 3, 0 => 0xffd0847fe5297ff2109ff8bffffc3ffffe1087ff07ffff8000
  | 3, 1 => 0x7ffff83fff843fffc1ffffe007ff0fffff8421ffa529
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xbc3b5586f4005a24c7b3bcbfd50364005ada64530054e5263300469da7b3bccbd10364bccb92e364005ada60c3bc4152e4c4bcc5d101a4bcbb52e6f4bcbfd106f4bcc1d105b48cb6d2e6f4bc41d2a4c4
  | 3, 0, 1 => 0xbc419104c400609dab1396b6d2e3640060adad3300595b0453bc42d104c4bc43910364bcca9106f400595b00c30059a3e7b3bc47498364bc4352e36496b4d2e3640054e3e7b3bcc1d501a4005a2524c3
  | 3, 0, 2 => 0x58a3e7b3bcc992e6f4bcbb5583648cb6d58364bcc5510364bcc452e364bc45d501a4bcca950364bc41d10574bc3fd506f4bcc9958364a9c1d106940054e427b30054e4a4c3bc47098364
  | 4, 0, 0 => 0x58a3e4c22a002f2ff698d9001657c220de800a9be1266f40054df0a037a002c526769ed001809dbb4b6800b2b4d5836400595a645132002d553931bd001539345e2a80076a20f6744ba45d6aa80d2de20e8826069401827fbb55c800bcb4d2e364
  | 4, 0, 1 => 0x54dfeda37a001da883d8d10018276ac9108009325cde464a9ca9b68837a802cd1f2d8d900180a43b510800a9ce9da6f40054de49231a5be22cd4b8d940165698d860800c43b55c1a40054e4cde1b25d9feb5540d940180b149a22800a9ca0c6054
  | 4, 0, 2 => 0x601caa02da0024cff37919001539325cde800c0395107b4005a24c6f0d2002caf84416d001537c24cb6800a9cb9586f40054e53022620030ced570690018276ac95c800c3bb5405b400595fed30620030eed441ed0018276ac00a800a9c55b6364
  | 4, 0, 3 => 0x54db6ac1b2002a7263183100180932a08a800babb5107b40054e4cff37a002f953931bd001537c2a0de800c14992e6f40054ddad9262002cb14440692f12a4b9306ca00a9c98f62640054de4a237a00317538f931001807ba34de96f8ab3510365
  | 4, 0, 4 => 0x595fed322a00304ed469cd00180a63b5409717fb11106f5005a1ee8d262002cb2e8a8d92f0ed4413084a00b2b11740c40060ad8d30d200304ed5806925ac45aa5c6ca00c1499fe6f40054e92ed49a5c60ec44416d632db441bc34a00bed95a61a4
  | 4, 0, 5 => 0x54e08883da5e5da8837869401657fb686c800a9bb5626f40054dda84262002a729260992e3176222034b7176b112e6f5bc41d504c0d2803056669a2100153934622a97883a2098145bcc9950360d2802cb264b9bd0016276a7cb6800b83b5107b4
  | 4, 0, 6 => 0x54e50f237a002a7277f9bd001536998c18800c0499107b4b7bb59aac1b2de20a88260696cb1169a5c6cb799325c98365005965cac1b2465a697260d94016276a20f6800a9c7cde1a4003e1464c0d2002a726319150018079248de800b2c99fe6f4
  | 4, 0, 7 => 0xa9c99b6ac1b2802caf8540d92e9115f25c6cb6f7fb11506f5005a2504c02a00304ed5782d00182b33b5a6800b154e3e6f40059588ba22a002d565698d90018276a48f697683ad5501a50054e4e6305a002a7268ac1d2f1074ba2098a00b7c992e6f4
  | 4, 0, 8 => 0x54e425b1b2002a6f7509bd2cb1569a206ca008d3b49845400595a69737a002d0f249131001657c34c34800a9be1105440054e792637a54ddad3561bd6f1077fa2098a00b7c99fe6f40054dda9331a002a7267f9ed00174934546c8007c220de234
  | 4, 0, 9 => 0xba4557c881b2802db65698d9001657fb4cde800c05a64c5b400609fed31b2002d6d31b0692f32e440d834a00b2bb5b445400589daa03da002a6e5499bd001539c4986c800c0499da7b4005962f1544254e54db540d96df17622a034a00a9bdcfe4c4
  | 4, 0, 10 => 0x5f2cad31b2002a6f74093100153a33e098800b4498980c40060a90ed44254e22db4b8d940153a03b4f4800b2c45263640060adac45aa002a746769ed0016569a5c6c800ba499583640054ddad33c2001da883d9890018276a34f6800a9b4cc6454
  | 4, 0, 11 => 0x602c511542595dad3560d94018276b4c8a9717fb1150365a9c55b6881b2802a6db4b9bd001538bc5550800c1395107b40059a90ed442002a6fd44131232db540d834b78952209836500602a7268aa002cad80581500165698b834800b2bfda6364
  | 4, 0, 12 => 0x5a24c4c22a5e5daa81b069401539324cde97476af95836500609daae06200300ed499bd000f84416c7a80096c992e3640054dfedb37a002cad34a8d900180a9c995895386b4d2e3658cb6d2e4c1b2802a6ed441e10016672a20f6800a9c9a2eff4
  | 4, 0, 13 => 0x5a1da932625e5da97260d9401538f93018800b8b4d2e364005a24e4c05a5bdfecd441bd4012d933fc6c800a9bdd526f4bcbfd104c1b2802caf7469bd00165863fda6800b434c980c40054e4c6f13a5e2364c1b0696a71d699306cb6f83b35105b5
  | 4, 0, 14 => 0x60a4c883da002a6f86d1312a6ed6dab06ca00c13b55c454005962b07442002c52688915000ed5193046800b8bfda63640054e426f0d2002cb3c698d92e9055aa5c98a007c24cb636400601daa02da5be2ecd440696deed66a5cdea00c03b5107b4
  | 4, 0, 15 => 0x54ddaab37a002cd26441ed00165892486c800b2be1501a4005ddda883da002bced441ed0015393a4cde97876a20de5b50060b02ed572002a7284c9bd00168699308a800b4be1501a4005965c971b2003056676aa12a7266da5cdeb5385b4d104c5
  | 4, 1, 0 => 0xbc431104c1b280304e5570692f1114b9306cb7183b11501a50058a80ed3da002a7268c3fd001807c28098800b2bdd52364005d24c9737a0030526769ed00180b549898800c03b5407b4005965cff1b2002a71f261150016579248de97888aa06c1a5
  | 4, 1, 1 => 0xbc43510360d2dd20ebe4416d401537920c98800c058a4ca840059592b5062595fed3441bd401698f1bc34800c0455daa0496b4d10360d2de1fc88260d94015376a8cde800b3499da7b4005d24cff37a003013a769312cb0769a20b6a00a9bb5a26f4
  | 4, 1, 2 => 0x609daa822a003016a69931001807928898800b2b4d2636400615daa02da5962ed3440696caed69a5cdeb747faf9106f5003b5266f2320030aed441ed00163a9c9a2a97983a20981a5bc455104c1b2802c4ed3f1ed2ed115aa5c6ca00b2b4d10424
  | 4, 1, 3 => 0x54e484c02a002ff65698d900153a23c89880076a20f6194ba45d7c880d2dd1dabe4b9bd401699316c18800b2c5dfe8840054dda9337a002caed558d92deff66aa06ca00c03b558a0400609dad33da002cad31b09d0015393384de800934662a364
  | 4, 1, 4 => 0x589f0882da54e0ed34415d6a6ff69aa0deb5383b6d105b5a9bb510691b280304ed5716d0018276a4cde800b2b256a454003e1266f0d2002c51f2d8d9001656c0d83497883a5c983650058ea726562002caed699090017876a5cde9768aad510365
  | 4, 1, 5 => 0x60a6eed0d200301268a8d92cb2f69a206cb659734d2e365a9c5da6a80d2802a7212603100153919300a97874a209836500602d2ed562002a7268a8312a6ff6da20dea00bb34d2e36400595dad11b20024d19560d92f0e84b9306ca00a9c9dee6f4
  | 4, 1, 6 => 0x609daae3da002a74b93069001538bbfd5097876a20ae36500609daa02da5e20e88261156f0ed561306cb538bb6d101a5006024d1122a54ddadb4b9bd4018276a20f696f82b112e4c500595da9337a5d1dab5561bd401537c220c6800bb3fda6364
  | 4, 1, 7 => 0xbc4992e4c1b2dd9dab5560d940180932b06c800a9c98d41a4005960eff69a4b5b6881b0694018276abc34800b33b5107b400602c51f262002a7499325d001539113016800c13b510744bc3fd2e4c1b2cb1a697260d940153943fcde800c13b524714
  | 4, 1, 8 => 0x54e96d30d25be0ecd540694016288aa08a95397b6d10365a9cb9b6971b28030140769ed2caff69aa06ca00c13b5407b40063704ed5725e1d488260d940153909308a800c03dd424c40054db04c062002a749933fd00153934548a800bd498b6364
  | 4, 1, 9 => 0xba4756a4c1b2802c51f378690016276a48f6800a9d0dda4c4005f6a7262da00300f8441bd001536c1308a800b2b4c5a1a40054da66a0d25d21ab54b8d9400ed5706832800c0595a697400595c2d31b2003056276b4d001537ba4cde9747faf950365
  | 4, 1, 10 => 0x49a2a461b2002a6f2411312f0ed541bc34a00b43e1104c4bc41d105b262802a7274c1bd001538bbb526800a9bb5007b4bcc99105b1b2d4dfedb540d94015393454de800b43b5107b400469da5b1b2002a72b7f9bd0018276aa0f6800c0595fed34
  | 4, 1, 11 => 0xbc3b52e6f262802a726561bd001268cbfcde800a9c9a2a3640060ac4ed57200300ed592212f311440d834b79952209836500589da8d3da5c622c44b8d9400ed499bc469787fa20de4c50054e4cf837a0024d194b9bd001537c20098800c13b55c1a4
  | 4, 1, 12 => 0xb2c1da6a80d2de2190744131400ed441ec469718ab1110365bb3fd6a8837ade1fe88260d94017a931bc34800932b08c36400595fecb5e2002a7457b9312deed622b0dea00a9bc9546f40058a90ed4425da0eb54416d401537f34cde9788ba20981a5
  | 4, 1, 13 => 0xbb3b56a9737ade1da97260d94016976ab434800a9c99583640054e529337a00301264b9bd0016976b5c18800b2c511036400621da883da002c4e5441ed000ed5016c46800a9c98de304005ad88b5062002a7267c16d0015394bb4de800a9c98c8364
  | 4, 1, 14 => 0x5a24c5b1b2002a7268ac3100180933fcde800c33b5107b40058a4ca822a002a7268a9ed00182b344510800b2c9a2a36400601dab2502002a728499bd001537d220f697483af9501a5005960eff542001a6971b0d5001537924cde9768bad5101a5
  | 4, 1, 15 => 0x54ddadc3da002a73d769bd000ed441ec7a800b1d4e425b40054e4c5b172002d6c45a91500182a03b4f6800a9c80980b40060222a822a002cced441892f12f441306cb789725c983650054da6ac37a002e4ed441ed000ff698d86a95383b4d2a4c5
  | 4, 2, 0 => 0x59a80ed3da003056276aa10011a769bc34800a9bb4fc7b4bc3b52a4c1b2802cad3130312a7076daa034b5383a20982c500601daa3262002caf2550d9001657f34c6c800a9c98d8364005964cac1b2465b6882d8d94016f934546c8007c28098234
  | 4, 2, 1 => 0xb7c75884c1b2802a74990869001807fb4cde800a9bb5107a40058a4c883da002cb6369a5d001658ab4c6c80076b58de1a40060acad34ba002a6f83f1312f326441bc34b6f86b112e365005ada60b02a002a6f74698d2e2ed622b06ca00b2c4d1a364
  | 4, 2, 2 => 0xa9cae2eff4a9c15a697262802a71f2d8d900166769f8f680076a80b653400596c6ff69a5e1fea8260d9401657c34c6c97976a20b63650060acaff69a5d1feb5541bd4016f932b06c800c13b55c974
  | 5, 0, 0 => 0x54ddae1441bd400f250930340b500595fecb5a8d94015ca9bb5106f500602c4f744131400ed4416c8c4550054e5101260d94016276a80de1a500499da5b230d94015376a0c98055003b5a6361a8694015388aa08a1a50059622d31b0694016576a48de1a50054de088378694018076a4898455
  | 5, 0, 1 => 0x601daa85006940153934556a3650060b02ed441bd4015369a20de5b50060ea6ed441bd6df0769a20981a60054e4f00260d94018576a80981a50054dda96378694015376ae5107b500599da882d83140181a9bb55c6f500555da882d8d94017883a20981a500595dad3228d9401629322098455
  | 5, 0, 2 => 0xa9bb5a6882610980162adbb5106f500395106f230694018079220de0b50058aa6ed469bd4015376b21107b500531da881b0314015372ab1103650055dda88378314018276a34de1a5005ddda882d8d96a6ff622f95036600579da882d8d94016976a20b60c50054e54ed441bd4015376b3d6a7b5
  | 5, 0, 3 => 0x54dda88378ad6f0ff69a20983660054e8ced37869400ed491bc440550054e4ced2d8d94016693220b636500609dac45a915401537c2e5104c500595da882d8314018076a88980550054dda932d8314015379248de3650054dee93260d940182a9bb5a61a500606caed698d9400ed441bc3c0c5
  | 5, 0, 4 => 0xb7c3588881b0698018088a2098455003b5246f0d031401537fb2d784c50054e4c883d8d9401537c321104c50054dda883d8794015776a20de1e50054dda883696d4016993130340c500601da883d8d94016fa63b51036500525da880d0314015376a20b64550054e62c1378696caed622d558366
  | 5, 0, 5 => 0xa9c1da688260518016fa4bb5101a50054dda9f260696a70d622d52e366b7c558888260d980182b2b4d101a5bc3fd6a88260d980165698d84c1a50054dda912d8d9401538ac455036500601daa02d8d9400ed441bc6a1a5005962288378694016f83bfd104c50054e4d114b8d940163a9bb558885
  | 5, 0, 6 => 0x601eea02606940165b1b4d101a50054dda8f3786940153933b4f66f50058ea6ed4412940153a23b4980550054e76ed3786940163a9c99501a5005964c882d8d94016576a20de45500601da883d96d4018276a20f60b500551da882d8d9400ed5ea20de1a50054ddaa037915401537ba48de055
  | 5, 0, 7 => 0x56dda8d260f16f0ed69a5c983660058a3e4c1b0694015376aa0de0c50054e0ef24913140174a03b4de1a5003b5104c1e88d4018b76a20f63650054df088260794016276a20f61a500601f088260d94015393220f65b50054dca8837869401539345e221a50054dda923d8696a70769aa0981a6
  | 5, 0, 8 => 0xa9c7588b5260d980153931304c0c500606a6ed501bd4015376a79105b50054dda88378716e2ed62220b636600572a6ed4416d40162933b4984550054e2888260d94018276ab8981a5003b5405b290154015384be1104c500609daae4406940153a0bb4de1a500601daa04b931401537fb4cde1a5
  | 5, 0, 9 => 0x565da882d8d940153932d5583650054ddaa93786940180a9bdd1a4c50054dcaae37869401538abb5100c500595da8d37869401537c248981a50054e4d117f8d94015393340de1a50049a32a81b0694018076a34984550054e57077696d40162a03b4b6365a9c1db6882606980181b2bb5106f5
  | 5, 0, 10 => 0x54e0eff54131400f2501303c0b5005eed2d31b0694015376b5d100c50054e0eff542214015395bfc983650059662d31b06940165863fd88b550054ddad33796d4016879220980b50058aa6ed4f9316f0ed5aa5c98366003b5106f1103140168622d4980c50060ac4ed44131401627c220981a5
  | 5, 0, 11 => 0x54e7eed3786940153933c8de0b50054e36ed378694015372a20b62e50054e92ed540694015376220b63650054ddaad440694015379200980b50058aa6e5441bd40163a9bb5005b50055dda882d8314016676a20f60b500595a6971b01540153a13b4de1a500602d2ed540694018272a20de1a5
  | 5, 0, 12 => 0x5e5a6881b0694016676a20b64550054e4d15440d940180b2bb5501a500601feed501314016588a206c1a500499105b1b031400ed441bc8a0c5005eecad31b0694016572b4c6c1a50059a4ced2d8d940000a9c992e6f4006022aed440d96a70569a20981a600601dad3378694015376a20f6225
  | 5, 0, 13 => 0xa9bc9a697260d98016576b2d6a455a9c1da697441318018076b11107b500465da88378694015376a40b636500589daa83786940163a9c992e4c5003b5106f110794015376b01107b50054e4d15260d94015ba9bb51a6f500589e4882d8d94015376b3d107b50054da6be4b8d9401537ba20de0c5
  | 5, 0, 14 => 0x5a24c4c058154016f93220b63650054e4e98260d94018076b11405b5005bdda88379156f0ed441306c14600595ee88278696e8ed5aaa0de1a6005bddac44b9bd4015388ab1503650054dda8d379496e9075aa20b64c600589a6882611540153933b4f63650060222ed4411540171622d52e365
  | 5, 0, 15 => 0x3b51a6f0d03140169a9c98b636500595da882d91540165b1bb5a61a500595fed31b015401537ba48b605500605da883783140165933b4b63650054e22db1b0696f0ed541306c1a600601daa22606940153a2bb4980b50054df0882608940182b2bb5a61a5b7c1d8897260d98018076a20b6395
  | 5, 1, 0 => 0xb7ba18897260d98015376b39107b500606a6ed441ed4015394a209836500596c511440d940000a9c99fe6f40054e4cf8260d94015395c5dda1a50054e2eed490156e8ff5aa20de4c60054e4cdf1b069401268ca5c983650054e96ed4406940153933b4f65b50061dda8826115401627ba20b6055
  | 5, 1, 1 => 0x589da7e2d8d94016579220a41a50059acaed540d9401659e3116a3650054dee92378696a7077fb4d104c600602d2ed4b9314015376a34f61a5003b5264c1b08d400ed69a80340c50058ea7267f9314015c76a20de0c500609daa02606940181b7bb5106f5003b5107c2d8d9401537fb4d7c365
  | 5, 1, 2 => 0x54e4ca80d031400ed441bcb64650060aa6ed570694015376a5d246f50054e22a83786940153a4bb51a0b50054e92ed400694015376a20b623500595ca88378694015376a1cde1a500601ca88261154015372a80de1a5005a5a64c0d0314018576a20b63650054e92ed4ba21401717fb116a365
  | 5, 1, 3 => 0xba45d6a8826069800ed51930340c5ba3b56a9737931aa71166ad52e3660054ddad33d9bd401268cbfc9836500601daac440d94016569a20b63650054df08d260694015376a20d41a50059626881b01540153932a0b63650054ddaa8379156df1166a206c1a600606a6f8441314016569a20340c5
  | 5, 1, 4 => 0x499106f2306940180932a06c1a5003b5105b228314017976b4c6c1a50054e4d15768d94018bc03b5404c5bc3b52e88260d9ae8ff69a20983660054e4cac260d94016283bb5105b500499da5b1b03140153931308a2650054e90ed4406940153932b1103650054dee883181540153933c8b60b5
  | 5, 1, 5 => 0x3b55c4c0d03140153a4bfdda8850054ddaa6440d940168622d498455bb3b56aa81b06980180b1501da4c50054de4aa260d9400ed57220340c50054e088826031401537ba20b60c50054dfcd3260d9401538abb5104550054dda882604540111541186c1a50054dfcd3440d94017a76a20b6365
  | 5, 1, 6 => 0xba3fd6a88260d9801537fbb5246f5005be4ced2d8d94015376a20de3d5b7bb588ac260d98017576a20984550054e2eed440314015379234b63650054ddad74411540153699304c0c500606a6ed541bd400ed441ec3c0b50054dee88378894016276b4c9845500595a6971b0694016276b4d10455
  | 5, 1, 7 => 0x602a6f249131401537ba20de4550054e4cc137869401537ba20b61e5ba4320eb544131800e5441bc340c5bb3fd6a88260d98017a931306c1a50054e4e4c1302d4016e76a20de1a5003b5405b0f02d4016588a806c1a50054e268d260d96df0762220984560054dda883796d4016f76a20b6455
  | 5, 1, 8 => 0x54ddaae3796d400ed4416c8c3650054dca883d8696deff6225c98366003b510612f0d94015388aa06c1a50054e4c883786940153931306c3050054dda923793d6e8ed69a5c98366bc3fdda88260d98018276ab8160550054e52ed260d940180b13c9104c5003b59888378694018076a20de1a5
  | 5, 1, 9 => 0x54e2eed490696f1537fa20983660054d9ab54b9bd4018276a20de5b50054dda8826111400ed441bc460c50054ddada37869401657fb4c6c1a50058ea6d34b9314015376a20ea1a5003b5106f18869401538ab4c98365005a5dad30d0314016f72a20de1a500595daa81b0314015c76a20b60c5
  | 5, 1, 10 => 0x595daa91b0694015375a20de1a50054e80e52d8d94018b76a20de1a500595dad30d031401539440498055005a1a64c058154015394a4c983650054dda882a031401628bbb5101a5006024c97260d94018076ab8de1a5a9c559ab5440d98015376a4c98265ba3b56a97260d980165974446c1a5
  | 5, 1, 11 => 0x54e4cff2603140162a9c99106f500599da882f02d4015387bb5103650060a4c883786940153933b558365a9bfd9abe440d98017076a209845500002c4ed441ed0015376a5d1a6f500602c4ed441bd400ed441ecde4650054de493260d94016576b4cb63650054dda88378a56eced5aa5c98366
  | 5, 1, 12 => 0x55dee88260e54016589a206c1a50054e4ca82286940163a9bfda64c50054e4ef8260d9401539424c98365003b5404c0d0314015b76a34de0b5003b51073388694015376a20b6365b7c998897260d980180b13b4fc4c5a9c1d88be5406980126769bc8c1a50054df0d3260d940162a9c4550365
  | 5, 1, 13 => 0x595da8d290d94015369b352e365006024cff260d94016676a20de5b5bc41da68826069af15376a5c98366a9ca9a688260d98015372aa0de1a50054de49237815401537fb356a6f50054e3e4c058154015376a20f673500595a6882286940163a9d01da5b500555da8837869401537c22098235
  | 5, 1, 14 => 0x54dee882d9154015394248de0550054dfeed469bd401539318c6c1a50054dda883d9bd40153933dcb6365003b55ca00d0314015376a20de53500601da883d8156cb07622d5105b60054dda93378d94015e76a20de1a5b7ba98888260d9801539bbb4de1a5005c622881b0694018079280981a5
  | 5, 1, 15 => 0x54e80ed378314016576a20de5b50054e2eed441154015369ab0983650054ddaa03796d40153699308a26500601da8d260f14015376a34c60b50054e4ced378694018276a20b6365bc41d6a88260698018076a80b60550054e18ed441bd65ac45aa206c1a60054e0888261156a6ed66af92e366
  | 5, 2, 0 => 0x3b58e882d8d94015376a44de1a50054dda92389bd4018076a80de1a50054ddaae3d9bd400ed441ec8c3650054df088379314015369a20ae3650054db6882d8d9400d6441306c1a500602b6f2441314016276a2098455003b5107b308154016976b11720c5b2bfd88b5441bd8017da9bb5105b5
  | 5, 2, 1 => 0x606a71776a21400ed5016c8c36500609da883d9bd400ed540d86a1a50059622a81b0694016593220de1a50054e0eed499314015476a20de1a5006024c88261154015376a20e86f50054e9940768d94018276ab8340b50054dc488260d94015376a20f21a50054dfed3668d940153803e1104c5
  | 5, 2, 2 => 0x54e7aed260d940153a4d01da1a50058aa726769bd4014f76a80340c500602c4ed4416d4015379220de0c500595daa8228d9400ed441ecb64650060a4ced378694015372a5d106f50054e2eed4686940153a041dfe4c5005f6a7262606940153934460e1a50059588ba1b0694017a699306c1a5
  | 5, 2, 3 => 0x595dad3228694015376a20a8455005eea7074416d4015383b95105b5b2c5d88b544069acaed622d52e6f60054de47e2602d6e2ed62220de1a60054da64c1b0c14015376a20f63c50054e8ced260314016676a20b63650054ddaaf378694015372a34de0b500585da882d8d9400f8441308c365
  | 5, 2, 4 => 0x595bed31b0694018da9bb5106f50054dda882f8d940182a9bb5501a500606caed540d9401538abb5106f50054e4d151b02d4015379220de1e5003b5106f2d8314015393a489836500565da88378694015376a20f6365003c91a5b1b02d40162ae3b5104c50059588b5498d940162a03b4de1a5
  | 5, 2, 5 => 0x59588b51b09d4015376220de1a5003b5424c0f02d401537c220983c500595da882d8d940153933fc98455a9c6da64c1b0698011a769306c1a50054ddaa02d8d94016569b406c1a5003b5aa6f0d0154018069a5c98365005d24d111b0694015376b11266f50062ec4ed4416d40180b53116a4c5
  | 5, 2, 6 => 0x54ddacf5706940111540d8340c58cb4d104c1b06980126441bc340c50054e18ed4416d401537c32d6a4c50054dda882c0d94016f76a20de5b50054dda9a2d8d94015384401104c50054dda883d96d4017ba9bfd106f50054dfee5441bd4014776a20b63650054dda882d94d4018276b116a7b5
  | 5, 2, 7 => 0x601da883d8694016576a489e3650054e80ed2d831401657934c6c0b5b2c45a6881b0698011576a208c365bcc99104c1b0698015376a40de1a5003b5a66f230694017472a20b63650054dfed3260314016588a5d1036500601ee883781540162a7bb5104550054ddac057069401537c22098365
  | 5, 2, 8 => 0x5be22a81b0694016f93220de1a50054e5092378694016576a20f66f50054ddad32b8d94015393220f61a50054dda882e8d94015376a80f66f50054df088260f56a6ed66ad5583660054df0ed441bd4015376b6cb6365003b5ac4c1b0694016588a346c0b500609da883d8d940000b2b4d2e364
  | 5, 2, 9 => 0x5a6a726378694015376af1107b500601fed3260d940165933b4de1a50054e4cb54b9bd40153932b150365006024ced261154018076a489839500601daa02d869401658bc45101a5bc3fd104c1b02d801537c220b64c500595dada1b0694015383bfd106f5005fecac45a8d94018dc13b5106f5
  | 5, 2, 10 => 0x3b5107c378694015376a08980550054de4882d8314015376af1405b50062dda883d869401536998c6c1a5004d5da882d8d940153a0498b63650054e80ed379154017ba9c5d101a50054e2ee5440694016276a8098455bc5bdfe88260d980174b1bb5105b5003b5105b1e03140180a03b4b6365
  | 5, 2, 11 => 0x2caff698d900180adbb5105b50054deef2441bd40153a641dda8850059624881b02d401538a220981a50054dda883786140162769f8de1a50054ddaa83796d6e9115f2206c1a6ba3fd6aa8260d9801538abb5103650054dda88378554015376b4cde1a5003b5105b1b0314016588bfd10365
  | 5, 2, 12 => 0x601daa8378694015379280de0b5005bdda882d8d940181a9d01da6f5bc3b52e4c1b02dae90769a20981a6003b5105b1e8314015376ab1106f50054e4cac1b02d4016676a20f6365b7bb59a882d8d98015393bb4de1a50054df0bc44131401539a498b636500615da88378696a6ff622d5506f6
  | 5, 2, 13 => 0x3b5107b378314016569a20de1a50054e4cd34b8d940163a9bdd1a4c500601a6882611540153932a0de1a50054dda89378694018da9bb5105b500599daa02d8d940176622d52e36500595caa81b0694015379220de4550054e4cff5a9bd4016579220de0b500589da882608d401538ab117c365
  | 5, 2, 14 => 0x609dad33786940126769bc340c50054ddaa03d8d94018276a20e605500602cced441314016576a20a63650054dda882d8f96e9075aa20981a6005f6a6d3260694015376b2d107b5005a1ee88260154016676a20f65b5bc5bdda97260d980153a33b4984550054e9ef8440d94015376a70b6365
  | 5, 2, 15 => 0x54dee883796d4016aa9c9898365005bdda883d9bd40153933dcde0550060acaed540694015376b29105b5bb41d6a88260698015376b2d405b5b7bb588a83786980162a9bb5a66f5005d298ed440d9401537ba0098055005e9da8837869400ed562208c36500595da883d8d96df0762220b64c6
  | 5, 3, 0 => 0xbc41dda88260698016f933b4de1a50054df0ed4416d6a7266da20b636600595a0c11b0694015376a20c83650054de48d3786940153933b4f61a500596c6ed540694017483bfd104c50059592b50581540126541186c1a5a9bfda692260d9aa717622d5501a600595daa02d8d94018276b11107b5
  | 5, 3, 1 => 0x54d88ba26031401657c22098365005d9fec45a8d9401537c24c983650054df0a0260d9401656fa206c1a5b7bfd8888379318015376aa8de05500602a6ed499314015383bfd105b5005d292ed44069400ed441bc3419500595da883d96d401537c32d104c50054dda88378c14018076a91104c5
  | 5, 3, 2 => 0x54e4cf826069400ed63ad4de1a500601da97441bd40153a03b4b645500589ee88260796f15383a20981a60054dfed326115400ed54280340c50054e52f7260d940180a9c9a221a50054e4cff698d940162abbdd104c50054dda883b069401539745498365a9bb5a6883796d801807ba20de1a5
  | 5, 3, 3 => 0x54e4ca81b0696a71169aa06c1a60054de4882d88940180a9b95105b50054dbedb1b069400ed50130461a50054e4c97379314018076a34de0b50054dda9437869400ed441bc8c1a50054e22a84b8d94016276a48b6365005a5da9e26069401539325d106f500595a6c11b0694015376ab110365
  | 5, 3, 4 => 0xb7bb5889737931800f2441bc3c0b50054e4d074416d401538bc45501a50054ddaa83d9bd401539d3b4983650054d88be560d94015376a20ae365003b5107b1b0314016676b11107b500595a6881b0696a70766af9101a60054dec882d8d94015376a20943650054e4c8d3782d401537bbc9105b5
  | 5, 3, 5 => 0x54de4882d9154018076b4c98455003b5265b1b031400ed5016c6c0c500595e4882d82d4018076b4d10455a9ca9b688260d98018db33b5105b50054e80e5378694018276b4c6c1a50054e4cf22d8d9401539a4c4de1a5b7c5d888826069801537ba20b63c5005a5da7d37869400f75013044055
  | 5, 3, 6 => 0x589daa826115400f750130340c50054dda9d2d8d94016276aa1104550054e2aed441ed400ed441ecb60c5005bdda883d8d9401264b9308c365003b55c6f230696a7116da206c1a60059626880d015400ed622e0de1a5005962aed440d94016576b4cde1a50054e68d02d8d9401538abb540365
  | 5, 3, 7 => 0x5a64c5b058156deff6222098366005960eff622d540153933fcde4c5005a1da882d8d94015376a20de1a50054e22ff540d94015376a4cde05500606a6ed441b94016276a20de4650054e4cff441bd4016f76a80b63650054dfeda260d9401538ac31da8850054dda883d8e5401807fbb5106f5
  | 5, 3, 8 => 0x609da88398694015376a20de1f500589dab5441ed6df0c83b11104c6005d24c882d8d9401537fb11786f50054e0ee1441314017476a20de4550054dda802d8d94015376b68980c500596c4d3440d94015376b69100c5005c5da882d8d94016f76a20f65b50054e4cf72d81540162a9c9950365
  | 5, 3, 9 => 0x54dde882d8d9401267f9308c3650054e4c97260d96a70c69a20983660054e4cf737869401539541d104c50054df088378314015376ab8de1a5005a24c4c1b0696a71169a5c9836600601daa1260696a6ff69a34983660054de4a83782d401537c220983950054e2eed4416d40153972b098365
  | 5, 3, 10 => 0x54dda93491bd401807ba34983650054e4d174406940153933b52e6f5003b5a66f0d03140162a9bb5106f500589ee882611540181ba3b5106f50054dda882e0d94018276a20de1a500601daa4501314016876a34980b5005a5daa80d03140165a04446c1a5ba5bdfe88260d98015369aa0de1a5
  | 5, 3, 11 => 0x54d88ba261154016aa9b4c983650054db688378694015376a9cb636500595dad31b069401537928898365a9bf9a688260d980000c03b5107b400595daa80d031401537ba34981e50054dda882d8b96deed6225c98366ba4a96a97260d980163a9bc9244c500602a74c76a214015376aa8de1a5
  | 5, 3, 12 => 0x609daae378694016576ab1103650054dbea81b069401537c2a1103650054ddaea441bd4015376ab140365005be2aed440d94016f76b4cde1a50000300ed5016d0016276a34b63650054e4d077696d6caff622d550366003b58e88378694015384bdd1a4c5003b5444c110154016576aa0b6365
  | 5, 3, 13 => 0x62f00ed441bd40165932a06c1a50054e4d111b0316e96f76a5c983660054e4c4c1706940153933fc98365005f2a726260d94015376a20de175003b5444c0d0314015376a20d83650058aa6ed571bd400ed501bc8c1a50054df0a8260d9400ed4416c720c50054dcc882d8d94016676a20bc365
  | 5, 3, 14 => 0x54e4ef8260694015369a5cde4c50054e9ced440d96a70d69a206c1a68cb6d104c1b069800ed632d8de1a50054df0d3260694016676a20de1a50054e4cff769bd4015776a20b639500585da883786940153934541605500602c4ed4913140163a9c84981a50060ac4ed441bd4017688a206c1a5
  | 5, 3, 15 => 0x601daa026031401537e2209805500595ee882d8d96e2ed622a06c1a6005d1da882d9154015376a20f65e50054e96c45a869400f2469bc340b50054dee88378e54012d932206c1a5a9c55a688260d9801539093016055003dd245b1b01540174933b4b63650054dda882d8e140165b13b5a6365
  | 5, 4, 0 => 0x595daaa1b0154018276a20f60550054dda8c2d8d94016576a20de1a50054e10f844131401538bc55104c50054dda93378694018076a20984550054ddaa0378694015393a34de0b50054ddad3378514015876a20b63650054e9f264b8d9401538ac1dfe8850054e1301441314015f76a20b6365
  | 5, 4, 1 => 0x54ddada261154016570b116a36500589da883d93140182b13b588b550058a4d111b0694015376b69104550054e2f0c76a216a70766ad5105b6b8bfd8888260d9af10744130340b60034d2e4c230d94015376a68de1a5b2bb5a6882d8d9801538bbb5107b50054df0882d8314014776a20de1a5
  | 5, 4, 2 => 0x581da882d8d94015376b6cde1a5bc5be0e88260698015376a20de1b50054dfed33793140126540d8340c500609daae1b06940153a4bb5240550054dda88429bd4015376a20c0365005d1ca883786940180b2b116a975003b5105b1b08d401539345dda1a50054e57077f9314015376ab1506f5
  | 5, 4, 3 => 0x609daa0378696a6ff66ad5106f60054e9f267f8d94016272a20b6365005962307440694015376a4d1a6f5003b5107b2306940180a9c99105b50054e98ed440cd4016f76ab11036500602c5114413140153622d4d41a5005964c97260d94015379220de3c500595daae3786940153a03b4de5b5
  | 5, 4, 4 => 0x54e8126378696e8ed5f220b636600599da883d815400f74416c6c0c5005a1a64c1b069401659a4c46c1a500602b8ed4413140180a03b4de1a5004c9da882d8d94016f932a06c1a5005a6a6ed560d940165b13b5106f50058aa6ed501bd4015371220981a50054e5ced378696e9075aaa0981a6
  | 5, 4, 5 => 0x54de4883796d4015376b491036500602caff622d5400ed441bc340c50054e4e97260d9400ed441ec720b50054e30ed441bd40169b2b4c6c1a500501da5b230d94016576aa08a1a500595a6b54b8d96e2ed6225c98366004d5da88378694017169a206c1a5003fda64c230d94015369a5c98365
  | 5, 4, 6 => 0x602c4ed469316deed66a20de1a6004b64ced1b06940165933fc98365a9c1da697260d9801539a498de1a50054df4882d8d94015397c9910365bcbb5104c1b0698015376b3d801a50054e80ed2611140163b13b5105b50054ddad34b9bd4015388a4c983650054e5d264b8d9400f8441308c1a5
  | 5, 4, 7 => 0x3b5405326069401657fb117836500601e492260d940153934448a3650054e52f2260d96a71766ad5101a6a9bb59ab54b9bd801537b9f898055005bdda88378694017876a20b63650054dda8a2d8d94018079220de1a50054dda883d86940180a7bb5104550054ddae04416d4015e76a2098455
  | 5, 4, 8 => 0x595a6881b05140165792a06c0b50054dda9c37869400ed541bc8c1a5005966cc44b8d96e9055aa20981a60054dda7f2602d40153a4bb5100c5003b55c6f0d0314016aa9bb5106f50054ddaa13782d4015393454b63650054dda8837895401538f9306c1a50054e4d0c7f931401538bc55da885
  | 5, 4, 9 => 0x60222a0260696e9075aa5d104c600609da883882d4017376a20b636500595daae1b06940153a03b4b63650054dda9b2d8d94015376a48de0c500595fed35a8d96a6e869a5c98366005a5daa51b069401536c130160550054da64c17069401537fb4c983650054e04f8441314017ca9b4c98365
  | 5, 4, 10 => 0x60276ed260694016576a80de1a500595e4d30d02d4015379220a80b500601daa0261154018276b115c1a500606a726888d94017276a20b63650054dfeed699bd4016f9325c983650054e50f2260d94015397499fe365005bddaae37869401537c220981a50054e4eff260d94016569aa06c1a5
  | 5, 4, 11 => 0x54dda883785140162a9c7c983650054e4c973782d401538bc1dfe88500595eed31b0154015376b79103650058a98ed440d940162a9bb5107b500602a7267696d40162abbb5106f500612a6ed441bd6a7266da20de1a600595daaa1b0694018276a20f61a50055ea6ed491bd40180b1445da885
  | 5, 4, 12 => 0x58a92ed440694017176b4c6c1a50060700ed501316deff622a098366005965c881b06940153a4bb5241a5005966cff620d94015376aa0de1a5003c9404c0d0314015a76a20b636500626a6ed4416d40153a7b4d2e36500589da883787940153a03b4f66f50054e0eff49131401538c3b510365
  | 5, 4, 13 => 0x3b52e88379194015397c99da3650054e2eed69869401539345588365003b5105b1e8d94016f933fc9836500589da9237869401539549a223650058a80ed261154015388bb5263650054e30ed4416d40162a9be1104c5a9c4588be4b8d9800f8441306c235ba41dfeb5441318017eb2b4c6c1a5
  | 5, 4, 14 => 0xa9bb5b6882d8d9800ed441ecbc0b500595a697440d94016676a20f61a5003b51a6f2302d4015376a20c45b500589e4882608940180b1395104c50054e4ca84b8d96a70769a20984560054dec88378694015379248982250059624880d02d401539e498983650054ddac4601ed6a6ed69ab098366
  | 5, 4, 15 => 0x54e9eff698d9400ed501bc340c50041dda882d9194016476a20b6365b7c1d888826069801537ba84983650054e60ed3786940153933c8de1a50054ddad43786940153933fcde0b50054e2307540696a6ed69a20ae3660054e4cac2d8d9401538f220b63650054e73111b0694016569a5c98365
  | 5, 5, 0 => 0x589e48826115401537ba80de05500559da882d8d940153a7be1101a5005d1da883796d40153769f8b636500595dad31b0514015376a48c60550054da695260d94018ca9bb51a6f500602b6ed4693140162a9bb5506f50054e68d037869400ed499bc340c500609daa8378694016569a346c0b5
  | 5, 5, 1 => 0x5a1da883786940180abbdd104c500589da882d8314016f76a80de1a500595da883d86940182b33b5104c50054db6d34b8d94015376a80f61a500595da88298694015376a48b60c50054dda812602d6a6ff69a5c983660060222ed5006940166a03b4b636500595ee88378154015376a74de1a5
  | 5, 5, 2 => 0x5d24c88378694015376a00de1a50054e4cff540d9401697c220981a50054dda8d378314016576ab150365005c5da88378694016276a20de2250054e5ca8378696e96f83a20981a60054e80ed3d8d9400ff76a20de4650054dda97441bd4015376a48de2250054dca93260d96f0ff6222098366
  | 5, 5, 3 => 0x54dda883b86940153622f92e6f50059680ed2d8d94015376a20b64150054dda8838069400ed4416c6c32500595fed3260d940153a4bb5104550054e4c5b1b0bd40180b2c45101a500595fed3440d94017488aa06c1a50054dda8d3782d401539a34cde1a50056dda88378314018776a80981a5
  | 5, 5, 4 => 0x589da88379154015376a20f62650054e8cf22602d401537ba34de4c50054e18ff6993140153a03b4f65b500002a6ed499bd001657c220981a50054ddab4441bd6a715622f9103660054e4c922d8d94015376a48de4550054df09326069401537c280981a500595dac45e1154015383bb5105b5
  | 5, 5, 5 => 0x601caa026069400ed501489e1a5a9c99a697260d98015376a34de1e5b2c1d88b554069801537a220b63650058ea6ed4993140153a03e0983650054e7cf2260d94015372a48de0550054ddaae4b9bd40165973b46c1a50054dde88378694015babbb5106f5bc5d1fe88260d98016293220b6365
  | 5, 5, 6 => 0xbc3b5104c228d980153a4bb51a1a50054dfeed441bd4017ca9bb5106f5bc3b58897260d9801657bb4c6c1a5003b5107b110154018576a209845500606a74976a214018276a5d106f50054e4cc4560d940163a9c9a221a50054dfedb698d94015383bfd1a4c500589da7e261156f111441306c1a6
  | 5, 5, 7 => 0x595dad34b8d940181b13b5106f5003dd1a4c230d9401537c2209826500595daa837869400ed5016c440550054ddaa7378694018076aa09845500595e4882d8d940181a9bb5246f50054dda88318314016f69a5c9836500601daa8441154018276a34de0b500609daa81b0694011776a208c1a5
  | 5, 5, 8 => 0x3b5405b0d031401268cc446c1a50054ddaa2378154017676a20b63650054dcc8837869401536daa06c1a50054dfec45f1bd40166b2c45103650054dda8e37869400ed4416ca636500589da8d3786940163a9b95105b5005e1dad3378694017476a20b6365a9ba9a688260d9800ed441ec340c5
  | 5, 5, 9 => 0x609feed441bd4018076a20983d50054e8115768d9401657ba20b60550054e23077fa21401407696c6c0c500601dab5441ed4016f76a20f61a500596a6d34b8d94015376a20de1d50054dfeed571bd40166769f8b6365bc5d1da97260d9800c45aa5c6c3550056de488260894015376b4d2a365
  | 5, 5, 10 => 0x5d24ced37869401539e34c983650054ddabf441ed4015372a20de0c50054dce882d8d94016f7fb4c98365ba4a96a88260d98015d76a20b63650054e2eed440694015371a349836500601dab55016d4017476a20f66f50055dda92260e540167a9bb5105b50059622921b015401537ba34983c5
  | 5, 5, 11 => 0x59a0eed4416d4015876a20de1a50057dda8837869401537c220de36500595ee8837869401538b3b5101a500589da883d82d4015b76a20b60c500601ee8826115401537ba80de1a500595feed698d94015376a34b60c5b8c1d888826069800f7491bc34055005be80ed2d8d9401537ba3498365
  | 5, 5, 12 => 0x595da97441bd4015376a812e6f50054dda8c3786940153a6395103650058a4ced2d8d9400ff622d46c3550054dda922d915400ed541bc340c500609daae0d015401538ac1d104c5003c9105b1b031401537bbb51a6f50056dda88378896ed115aa206c1a60054dda88378854016564ad46c1a5
  | 5, 5, 13 => 0x3b5106f11869401536da5c983650054d88b5561bd4015393234b63650054ddaa93782d4015376a34de45500595da8d3782d4016576aa06c1a50054deea8378154015383bb5107b5b2bb5a68837869adf2a6225c983660056eaeed4416d40165a9bfda63650054e2eed570694016276a20b6455
  | 5, 5, 14 => 0x62ea6ed3f131401537da20980b500635da882d8d940000c13b5107b400581da8837869401539725c983650054de4882d8e54016276a7c981a5005960eed4416d4018ba9bb5106f50054e92e5440694015383bb5405b5005bddaa83786940162a9c5dda885003b5105b1e0e5401538c455da885
  | 5, 5, 15 => 0x54dda882d8dd40180b1499104c5003b5a86f0d02d4016588a206c0c500601da882d9194015376a20b436500621da88378694015383be1104c500589ca8837869400f7441bc440550054e7eed3782d40180a9c45501a5004b5da881b06940163a9d31da8850054e52f8260d94015372a48de1a5
  | 5, 6, 0 => 0x54e4d110d0316e8ed5f220de1a60054e80ed560d9400f7441bc340c50054e2492260d96a6ff66ad5503660054ddab2441bd401657fbb5106f5005d1da883d8d9401537c2a0981a50054dfeed501bd4015376a20e6715004c9da8837869401537c2a1101a500606a6ed469bd40153934546c055
  | 5, 6, 1 => 0x601da93260d94015376a88de1a5005d1da883d96d4015379248de4c50059680d31b06940153a7bdd1a3650054ddab037815400ed4416c6c3450054dfedb260d94015393444b636500635da883d9bd4015376a20c6455005d1daa02d8d940153943e09836500501da6f2306940165b13b550365
  | 5, 6, 2 => 0xa9bb588be560d9ae91b5a9306c1a600602a6ed4416d40165622d44c0c5005e1da88378694015376a28de1a5005965ca81b0694018076a20f64c500002cced441ed00180934446c1a50054e4c93260d94015376ac95c6f50054dca882d83140153973fc983650061dda882d8d9401537d220de1a5
  | 5, 6, 3 => 0x54e4c4c1b09d400f2491308c365005962eed440694018276a20984550054e2eed500694018076a80b64c500619da88378694018076a81105b50059622921b0696f0ff441306c0560054e2b0776a216deed66aa06c1a60059668d31b069400f850130340c5005bdda97441bd6f107441306c1a6
  | 5, 6, 4 => 0x589da883d9154015376a34b6455b7bfd9a88260d98015393248de055005ad88b5058154015372a20de455005be0eed4416d401537baa498365003b51a6f0f02d401657ba3498365005cdda883786940153a03b4de1a50054dda9b378694018076a48de05500601ca882d8d940169a9bb52e6f5
  | 5, 6, 5 => 0x54e4c5b1b099401537baa0de1a50054dfeed441ed401748abb510365005d1dad337869401539fbdc9836500596c6c45aa5d4015376ac910365005962ac45a8d94015397bb510365005d9a6881b0696df07622a0981a60062ea6ed4416d4015378a20b63650060acac45aa5d6f0e8441306c1a6
  | 5, 6, 6 => 0x54e20882d8d940181a9b95106f50054e78ed441bd401539745dda1a500635da883d8d96a7266daa06c1a60054e5292260d96f0ed4b9306c05600602c5267693140180b1bb5105b500601fec45a9bd4016f7fbb5106f5005a5dad70581540153932b06c055003b5107b3981540153943b4de055
  | 5, 6, 7 => 0x5d5da882d8d94015376a20de205a9bb5a6a83786980162a9d01da6f500595a6971b02d4016676a2098455003b5424c0d0316a70769a20b64c60054ddaa84b9bd4015376a20d03650060a80ed378694015376a18b63650054de492260d94015372a34de1a50058ea7264416d4015a76a20de1a5
  | 5, 6, 8 => 0x54e98ed440314016588a208a3650054e4d151b0694015376b70de1a500595f0c45a8d94015395bb4b63650060acaff622d5400ed441bc7a1a50054dfef84413140153793b5246f500635da883d96d6deed66a5c983660054e311776a2140111440d86a1a50054de4da2602d6cb2e69a206c1a6
  | 5, 6, 9 => 0x54e4c883783140153a03b4de175bc41d88882606980169792a0340b50054e3c8837869401539c3b5103650054e0eed5622140180b33b5105b5a9bb5b68837869801268ca20b63650054d92b5260314018076a20de0c5b7c15888826069801537ba20980f5a9bfda6883793180165b1bfd88b55
  | 5, 6, 10 => 0x602a6ed441ed401539341d501a500602d2ed4416d401539cc986c1a500602c4d3441314016876a4898055b7c1d8897441318015376ac0de1a500599da88308d940153934448a1a500591da883786940153909306c1a50054e63262d8d94015388aa06c0c5a9c1588b54b9318016f8bbb5101a5
  | 5, 6, 11 => 0x5eea7262d8d94016588a346c1a50054e4ce52d8d94015376a34e66f50054e9926440d9401657934c6c1a500606cb11440d940153a4bb5105b500595e4a80d02d401657fb4c6c0b50060298ed440d94015676a20de1a5005960ed3440694015376a20b63350054dfeed541bd40153769f8de1a5
  | 5, 6, 12 => 0x5d9dad31b0694016576aa46c0b50054e4c97378d94016276a20de5b50059588b5228996f0ff441306c1a6bc5d20e8826069a58d3441306c1a600595eea81b015401537ba34de0b50054dda923796d40180b2bb5105b5a9c99b697260d98015372a20b645500602a6ed5016d4015369a2098425
  | 5, 6, 13 => 0xa9c5da68826069801537c311784c50054e4c6f178694015382bb5105b50054dda883d8394015381a20b6365a9bb5a697379318015383bdd105b5005d1daac440d94015376a2cb636500602d32626069400f24416c720b5003b5107b1e0154016976b216a0c50060292ed4406940165622d558365
  | 5, 6, 14 => 0x54e9ef2490d9401657bb4c340550054dee882a01540165a03b4de1a50054dda8837069400ed441bc641a50054da693260d94017176aa06c1a500601da923786940180a03b498455ba3b56a883796d80153931ac6c1a5005c1da882d8d940153a4c99101a50054dda883d98540180a9be1104c5
  | 5, 6, 15 => 0x54ddab2500d940165892206c1a50054dfef7441bd401537a220de1a50054e2eed540694016288aa06c1a50058aa6ed3f1bd4016293220de1a50058ea7267696d4015393a4c98365bc3b5105b260d9801538c3b5101a50054e4c92378696df077fb11104c60054e5099260d940174932a06c1a5
  | 5, 7, 0 => 0x54ddaab260d94018079280980b50054dda882d8e940153932b06c1a5005ee364c1b06940153943b4de1a50054e4d15888d94015376a20b63b5ba4456aa81b0698018ea9bb5246f50054df088260396a6ff69a20983660054e528d260d9400ed5c220b63650056de488260f140153699306c275
  | 5, 7, 1 => 0x54ddab5499bd401538bbfd104c5003b5404c0f0314016579220de1a50059588b51b0c14015376a20cc36500601e488261154015379280de1a50054e72d3378696a70c83b4d104c6005e1a697260d940153933fcde365bc499104c1b069af0ed4b9306c1a60054e7ced378154016876a20980c5
  | 5, 7, 2 => 0x54e4c882d8314015379220981050054e508d260d94016569898160550054e22883796d40153933b4de0c500602a71576a21400f84416c6c0c50054dda883d9c5400ed441bca61a50054dee883793d4015382220b6365005d1da88378694015376a00980c50049a32ed2d8d9401657924898365
  | 5, 7, 3 => 0x54e98ed441154015376b4c98425a9bb5a697260d98015376b4d104250054e9926768d940140769bc340c500602aeed4416d4016276a20b63650054ddad5378694016583bb5a61a50054dda8d378f14015380be1104c500602c4ed69931401539845dda1a500602c4ed69a214017676a20de1a5
  | 5, 7, 4 => 0x54dce88378694015379220de5250054e2eed4ba21401539341dfe4c50054e4cc44b9bd4015d76a20de1a50054dda882d8fd401787fb4c983650054e92ed441ed4018093220b63650054d92b5261154018076a20de4550054db04c1b069401749325c98365005d1daae37869401539cb7c6c1a5
  | 5, 7, 5 => 0xa9cb9b6881b0698016276a20f66f50060acb11440694015376a34de5b5ba4456a97260d9801538bbb51a0b50054dda923d9bd40153a4c99da1a5003b51074378694016fa03b4de1a50054e22a8228d9401539325cb6365bb3b56a882d8d98015393220de4550054e80ed3d869401657fb116a0c5
  | 5, 7, 6 => 0x606a711540d940181a9c99106f5003b5404c1103140153a03e0981a500589da92261154018076a34de1a50062dda88379154015376b44983650060700ed441bd4015376a4c982350058a4ced37869401657baa06c1a500596c711440694015376abcde0b5003c9106f0d0316e90c5aa2098366
  | 5, 7, 7 => 0x635da883786940000c13b55c1a40054e4cff2d8d94018076b4d401a50054dea882d8d9401538bbfdda885a9c1d9ab5540698015376a8c983650054e4cff621bd4011150130340c5b2bb5a6a81b06980174933fc983650054e4f002602d40153a33dc9805500595daa84b8d94015393234de1a5
  | 5, 7, 8 => 0xb2bfda688260d980153933b4b60c50054dda88390694015376a611a6f50054dee882d93d6a72f69a2098366003b5404c1107940153699bc5e1a5004edda4c0d0316a72e69a5c9836600602d2d32606940180a9bb558885005a63c4c1b069400ed5016c9e0b50054df28837869401537924898395
  | 5, 7, 9 => 0x5d1daa0378694018276ad5107b5005b2cad31b0696df2a6222098366005a1da88261154015b76a20b63c50054dda93379314015376a20b640500601da883d82d4015395499106f50054dda93441bd401539f3b4de1a500602cad3440694015372a20d41a50054e94ed4406940180a9c99501a5
  | 5, 7, 10 => 0x2a7268a8d90018076a20b6455ba4556a88260d9aa707622f9105b60054dda80261154016276a20f6365006024ced2d8d9400f8441307a1a500601daa02d82d6e8ed5f2a06c1a6005f6cac45a8696f107441303405600605daa0260314015393444de1a5ba4356a881b069801657fbb550365
  | 5, 7, 11 => 0x54dca883796d4016276a80b636500601daae260694015393220b64550054dda882d90d4016576a48b63650054de4a8378694018076ab9101a50054dfed3378d94015379220b65250058a2288261154015378220b63650061dda883786940153933b4de4550054dda92378e54015376a20de275
  | 5, 7, 12 => 0x601ca88378694015376a34f66f5003dd105b1e01540182b63116a1a50054dda962d8d96a6ff622f9106f600602c4ed441314015376a20c25e50049a22461b0694015376b4cde0c50054df092260d96caed69a5c98366ba3fd7c88260d98016276a20f65b5b7c1d9a8826069800ed499308c365
  | 5, 7, 13 => 0x54dfee044131400e54416c8c3650054e4ce1260d94015376a20de4950059666b54b8d94011176a80340c5003b510622d8d94016676ad5107b50054dda882610940153a03b52e6f500595fec45a9154015393bb4de0b50062dda882d9156a6ed69a549836600606a726769bd40166b2b4d10365
  | 5, 7, 14 => 0x54e81077696d4015398b04b636500595a6921b0156deff69a20983660054e8ced2d8d940180b4bb5a61a50054e0eff69931401537d220980c50054ddac3441bd4015383bfda688500589da8d261154017469a5c98365005e1fe88260d94015378a20de1a5003b5246f2301540180a9c992e4c5
  | 5, 7, 15 => 0x595ee88278d94015388220de1a50059aa6ed441bd40182b33116a8850054e4d111b06940153a43b5106f50059622880d03140153a4bb510185ba3b57c97260d9800ed441ece20b50054e92ed6986940153931bc4c1a50054dda93260d940153843c9244c50054e52f826069401659cb4c6c1a5
  | 5, 8, 0 => 0x3b57a882d8d94017576a20de1a50055dee88260794016376a20b646500589dad3378694015395499da6f50054dda86378694017476a20f61a5003b5105b1b0d540163a9c45501a500589e4882d82d4016588a20b6365a9c5d88be4406980180b2bb5a61a5003b5245b1b0316a6ed622f92e6f6
  | 5, 8, 1 => 0x602a7267f9314015376a91106f500002a726560d90016676a20c2055ba41d6a97260d98015372a20b636500589dac4441ed401538c41dda8850059666ff5a8d940153943e0981a50054dda8f2d8d9401807ba20983950054e76ed2d8d94017476ad52e6f50054e80ff769bd4015379234de0b5
  | 5, 8, 2 => 0xb7bb5a697260d9800f8499306c1a500595fed3058154015393a34de1a50054e4ced2d9154018076a80981a5005d280ed2d8d94016288bb5104550054e72ed378696df1b621306c1a6005e1da97260d9401747fb4c983650054e0ef24416d4015395bb4de1a50054dda9237815400e550130340c5
  | 5, 8, 3 => 0x3b5106f230316a6ff69aa0983660054ddada5006940182a9bb5105b50054df0882d86940162a9c9a223650054e63263786940153722489836500609da883d9314018076a20f645500602c54f76a214016579220a43650054e98ed441bd40153a0bb4b63650049a32883786940189a9bfd104c5
  | 5, 8, 4 => 0x3b5104c2288d40166b2bb5a6365b2c4588b54b8d980153932a06c0c5b8c4588881b06980163a9bb5105b50054dca883d9bd401537fbc9106f500595da8d2d8d9401539325cde055a9bb5b6a81b069aa6ed441306c2c6003b5404c118316e8e85aa5c983660054e4cd02d8d9632c45aa5c98366
  | 5, 8, 5 => 0x54d9abe4b8d94014c76a208c365005d1daa8378694018276a48de0550054e84ed2d8d9401537c234983650062ddaa02606940153a045dda1a5005eea726378694015393394de1a500601e488260f14015379220c60b50054d88b5318314016569a206c0c500601daae500694015393bdc98365
  | 5, 8, 6 => 0x5c1da88378696a70769a20981a60054ddad337915401077fa20984650054dda8b378694015393455fe36500589ca882611540153853e1104c50054e9eed498d940180b13b5404c50054dfecb5a9bd40153a43b5103650054e9aed440d9401538dbb4b6365a9bfdb688260d98015376aed105b5
  | 5, 8, 7 => 0x3b5246f2306940165698d85e1a50054e90ed4416d40153933fcde05500635da883d869401538ab356a3650054dee8d260996f0ed441bc981a60054dda88378314016676a20f64c50060acced622d54017b86a206c1a50062aa6ed441bd4014976a208c1a500465da882d8d94016ab2b116a365
  | 5, 8, 8 => 0x54dfecd5f0d9400ed4696c6c0c500599ca882d8d940180a7bb5401a50054e98ed440d9401537d22098455ba3b56aac260d98015379234b60b500606a6ed699bd40162932a06c1a500595a6921b0694015c76a2098235003b5708837869401539318c160550054dda7e26031401539425c98365
  | 5, 8, 9 => 0x5f2a70744131401537bb689805500602d4ed441314015376b75101a500601daa12602d4015376ab8de0c500602a6d34b93140166b2bb5106f5005964d111b069401657c3116a1a50054dc2d3260d940153932b12e365a9bb5b697260d9ae9075aa2098456a9bb588b5561bd8016576a4c98365
  | 5, 8, 10 => 0x54dda99491bd40165792a06c1a500609da88378316cb15622d510366005d1da97441bd400f8441bc340c50054e92ed44069401537ba48b63650054e08883786940165622d52e6f50054dca883d8d9401268cbb4de1a50054ddaa13786940153a03b4b43650054e0eff441314016588a208a1a5
  | 5, 8, 11 => 0x54e4c883796d4016576a48de055a9bdda697260d9ae8ff5aa5c983660054dda9237869400ed4416c8c0c50054e30ff76a214016572a20b63650054dda872d8d94018276a20e21a50054ddaa4501bd4015372a80b63650054e22a80d0314018076a20de5b50054da64c16869401627ba20b6365
  | 5, 8, 12 => 0x58ea6ed441ed401539cb6c6c1a500602aeed491314017483bb5105b50054dca882c0d940182a9bb5107b5005d9daa81b06940165622e81605500595dad31b0314015372a20f65b5005a5eea80d01540153943fc9836500589da8837869401537ba34de3650054e22a82d8d940166b1bb5105b5
  | 5, 8, 13 => 0x60a92ed4406940163a9bb5405b500602a7407696d401539325cde1a500609fec45a8d96eced5aa20de1a6005ad88b51b0696f0ed441306c1a600602a6ff6993140182b2bb5105b500595eea80d0156deed62220de5b60060222a81b0694016576b2d781a5006024c883786940153a4bb55c1a5
  | 5, 8, 14 => 0x595a688228d94018276a48de1a50049a22360d0314015366ad5583650054dda92469bd40153932a08a36500595a6c44b8d9401747fbb5106f5005b6cac45a8d940162a9d25da88500589daae3786940165b1bb5105b500595fec45a9bd401264416c8c3650034d10361a869400ed441bc8c455
  | 5, 8, 15 => 0x59aa6ed441ed4016e76a20b6365003b5104c228f54018076a20b63c5003b5405b26031400ed50220b60c50054e0ef746931401658ac4510365ba4996a97260d980163a9be1104c5003dd444c0d0156df11622a06c1a60054dda882d8314015398b4cde1a50058aa6ed491bd40153622d4c6455
  | 5, 9, 0 => 0x54ddaa03783140181a9c9950365003b51a6f230694017ba9c55103650054e2ae5440d94017ba9b4cde1a50054dca88378554015372b4cde1a50054e9f077fa214015393304b636500395105b1b0314016f934446c1a50059a98ed440d940165622d52e365b2c1da688260698018176a20de465
  | 5, 9, 1 => 0x5960eed54069401659cbb46c1a50054e4c882d8d94015376a20de45500595a68d1b06940180b13b5504c500602c4ed542214015376a4cde0b50054e4cff3786940181b2b4d10365ba3a96a88260d98016576a20de0c50054dea8837869400ed66220b636500601da882d8d94015376a4cde0c5
  | 5, 9, 2 => 0x5328eed440d96f12e441306c1a60054e4ced3796d40153a8bb510365a9ca9a697260d980165a63b5103650054e98ed500d94016276a20f60550054dda7e26115400ed4416c6c3150054e504c13015401657fb4d88365005d22eed440694016f72a20b63650055dda9237815401807ba8098055
  | 5, 9, 3 => 0x59588b517069401657fb116a365ba41d7c8826069801536998c16055005f2cac45a8d940181a9bb5106f50054ddaae379154015375a20b63650062dda882d8d94016583bfd104c500609dab5570694018076a20f66f50054e0eff5013140163a9c55da8850054e98ed441ed4016376a20b60c5
  | 5, 9, 4 => 0x2df0c62220983660058ab6f2441314018276a20de455005bec6ed4416d40149a3bb5101a5b7c458897260d9801537924898265006024ced378694015376a34de1a5003b58ab73786940165a4bb5101a50054e5526540d94015393220f66f50054e92ed500694015c76a20983d5
  | 6, 0, 0 => 0x54e4cc45aa5c6cc00c03116a882611580162a9bc9104c1b3002a6ed49130440560041dda882611834c00b23b5104c1b0698015376a20bc5b1b3002a6ed441bc6c1a60054e4c88260d818c00a9d01da4c1b05d8015376acd105b1b3003015369a20981a60054dda883793c16c00a9bb596b537869801538f22098360d3002a6ed441303c0c6
  | 6, 0, 1 => 0x559da88260d834c00ba3b5106f26069801536aa2098360d3002a6ed4416c6c2f60054dfeed541306cc00a9bb4fc4c1b0698015388b3510360d3001daae50068160560054dfeed542206cc00a9bb5107b378158016276a20982202b002f75388a206c1a60054e22e5440d834c00a9d3e80ed1b0698015376a20de1a093002cac45aa20de1a6
  | 6, 0, 2 => 0x54e80ed3782c0ac00a9bdd1a4c1b02d8015376a48b64c1b3002a6ed49220b636600589da882606818c00a9bb5106f2d86980162a9bb588b537b54deed3441306c1a7ba3fd6a88260d834e00a9bb5244c0d031801538bbb5101a05b002a6f2441301c0b60054e4ced378680ac00c13b588b537869801537ba5d104c1b3002fb53622d4981a6
  | 6, 0, 3 => 0x601da92260d834d7476ad5105b260d9c015376b1158881b3002a74f792206c1a600609da88378d834c00a9bb5105b1b02180163a9c45da880d3002a726260d85e1a60054ddacd5f0d834d5376b4d2e88260d9c0162a9bdd104c02b002d2ed622e416056a9bfd88b5491306ce00b13b5105b260d98016276a20984502b002a6ed571bc6c1a6
  | 6, 0, 4 => 0x58a4c88260d834c00a9c9988a81b069800ed4416c8c360d3002a726491306c1a60054e4cff622d46cc000054dda882d9156a6ed622d5106f2db801dac4441bc8c1a60054e0eed4413034c00a9bb584882d8d980000a9c99da5b1b2803016276ad5104c60059680ed260d834c00b154dda88378d98015376a2098410d3001da88260d8641a6
  | 6, 0, 5 => 0x63aa6ed491306cc00b2b1182b51b069ae9265aa2098360d3dd1dab54b9306c1a70053ddaa00d02c0ac00a9bc9106f058158018ea9bb5106f0d3002a6ff7ba20983660054e66b54b9306cc00a9bd1104c1b0698015376af1106f0d3002cad3622206c1a60054dda88378a034c00a9bfd88b5261158016576aa06c1a05b002c553769f898366
  | 6, 0, 6 => 0xa9bfddad3441306ce00b2b116a881b06980000a9b95106f0d2802caf2441306c1a60054de4a0260d834c00a9ce5a64c1b069800ed4416c723605b002a73969a206c1a60054da692260d80ac00a9cf9da4c1b015aa711622d550360d3802a6ed44130440c60054e9ef7440680ac00a9d19da4c0581580153943b498360d3002cced4416c6c056
  | 6, 0, 7 => 0x54e22882d9306cc00a9c99da4c1b0318015398ad5105b1b3003015376b4c981a6003b5106f2d82c0ac0076a20a64c1b06980153934456a360d3002a6f74413c983660058ea6e54413034c00c054ddad3440698017476a2098360d3002a71144130340c60054dda883d8d80ac0076a8098220d0158015376ae5104c22b002a6ed5aa4c98366
  | 6, 0, 8 => 0x54dda883786808c00a9bb5104c110798016576a20b63602b002caed622d4de1a60054ddac8441308ac00bb3b5104c1b0698015376a20b6360d300300ed622d4984560054ddaa02d8d80ac00b4bdd104c0d0158015376a20b64f05b00300ed622d5104560054ddac4441bc34c00c13b588b51b06980162a9c1dda88263002f6e8441306c1a6
  | 6, 0, 9 => 0x54ddacb441bc34c00add4de488260d98015376ad5246f02b002a6f8441306c0560054dcab54416c6cc00a9bb510713782d801657ba20981a02b0030111441306c1a60054deea0260680ac00a03b498360d0318015399bfd6a4c1b3002a74079130340b60054dda88328d834c00a9bb5107b2d8158015376b5498360d3002a6ed4693078366
  | 6, 0, 10 => 0x5d2a6ed441bc34c00a9bb588ae378698016576a20de360d300300ed5aa80981a600601da88261146cc00a9bb5406f1b069801537fb4c980b02b002a7407b9306c0560059ea6ed4413034c00adbb5104c11015800ed622dcde1a02b002a6ed5f220b63660044550360d02c0ac00a9cd9da883786980126441bc340b02b002a6cd5aa20b6366
  | 6, 0, 11 => 0x609dac4441bc34c00adbb5104c0d03180153a7c1dda880d3002a6ed46930340c6005be80ed260d834c00a9bb5107b3786980180a9bb5105b05b002a726441308a3660054dce88260d834c00a9bc91052260d980165b13116a881b3003035376a20980c60054dda88261143cc00a9d01da5b0581580153933112e4c1b3002baed441306c1a6
  | 6, 0, 12 => 0x54dda922611434d5376b51104c1b069edeed6222098451b3802a6d3441306c0c60058ea6ed5aa20b6c007922098360d031aa711622d52e4c1b3802a6f7441304c056a9bfd88b5469306ce00b154dda882d8d980000b2c4510360d2802c55376b11106f60054dda8d2d9306cd6f88b11104c1b069c015376a35105b1b300318ed4416c6c056
  | 6, 0, 13 => 0x3b5105b1b0300ac0076b116a6f0d0318015379220b60b02b002a727441306c0b600606a726441306cc00c03b51a4c1b0698018b76a2098451b3002b75776a20981a6003b5105b1e02c0ac00b13b5104c228698016576b4d88360d3003038076a20983660054d88b5541bc34c00a9d01da6f0d02d80162933b498360d354e18c45aa2098367
  | 6, 0, 14 => 0x54df288260d834c00a9c45da880d0318016aa9b116a4c1b3002caed622d46c1a6a9c1da6b54413034e00a9bc9104c1c86980174a7bb510360d3002a7267fb10983660054dda88280d834c00b2c1dda88260698015383bb5404c0d3001da882d8d816056003b5104c1e0e434c00a9c55da881b0158015376b4cde1a02b002a726469306c1a6
  | 6, 0, 15 => 0x54dda88260dc34c00b33b5105b1b0698015379248983605b002a6ed4c23498366003b5106f1b06818c00a9d01daa81b0698018076a2098460d3002cac460a206c1a60054e02f7441306cc00a9b4c9836178698015376a20b63604b002a6ed5aa20de0c6005bdda882d8d80ac00b7bb588b5378698015388bb5105b1b3002aeed4416c6c056
  | 6, 1, 0 => 0x54e98ed5aa206cd7483ad5104c0d015c016269a2098360d3002a6ed441308a2260054e5526441306cc00c0445da881b0698015376a4d104c1b3001da883d9bc160560054da692260d834c00a9bdd106f1b015801539f3b498360d3002caed4413c6c0b600595dacb5a8d834c00abbdd104c0d0158015376a20b63902b001da882f16c6c0b6
  | 6, 1, 1 => 0x54dda88378e434d5386b116a881b069c018076b11104c22b002a6ed62280de1a60054e22882611434c00c03b5104c1c82d801539344498360d3002a6f8622d4981a6005d1daa0260d834c00933b4de1a058158015376b356a5b1b3002a72688a206c1a6005bdda88378d834c00a9be1e488260698015776a20981e05b002a6ed441ec6c1a6
  | 6, 1, 2 => 0x54dca882606818c00a9d25dab54406980153792a098360d354e2ac45aa20983670061dda88260d834c00a9bc950881b06980153933b498451b3002a6ed49130723660054dda88260d84ec00b2bb5105b1b06980165b13b588b51b354ddac45f2a06c1a70054d88b54b9bc98c00a9bb5405b1b0698016576b11106f0d3002a7077fad5104c6
  | 6, 1, 3 => 0x54e0ef7441300ad537fb117c88260d9c0153a03dc98360d3002c4ed5aa20de1a60054d88ba2602c0ac00a9bb5a64c1b0318018076a81104c0d35e1dad3441306c1a70054ddad3440d818c00a9bb56a92378698015376a48de4c02b002a6f8441306c1a600602a6ed4413034c00a9b95105b260d98015376a49106f02b002a6ed441ecb61a6
  | 6, 1, 4 => 0x54ddaac440d80ac00c73b5106f0d02d8015ba9bb5105b1b3002a6ed65af0981a60054deea8440680ac00a9bb5105b1b0998015393bb4983605b002a6ed44130460c600606a726769306cc00a9bb596bc440698018072a2098360d300188b54b9308c3660054e68c44416c6cc0076a20a44f1b069acaed622d5105b1b3801daa85006816056
  | 6, 1, 5 => 0x58ea6ed4416c98c00a9bb5105b290d98015378a2098360d3002a6ff622d4de4c6003b5244c230d80ac00a9bb56e88378698015376a2098491b35e1dab5441306c1a70054dda8d2611434c0076a20de460d01580000a9bb5106f2da802e8ff5aa20983660054e80ed4b9306cc00a9bdd504c0d0158016f83bb5104c0d3003035376a2098456
  | 6, 1, 6 => 0x54ddab54416c18c0076b11106f0d03180153931306c260d30030162a9bb5104c60000300ed441bc34a00a9b4d104c228d9800ed441ec6c0b02b002a70879220981a60054da6c44b9306cc00b2b4d10360d0158015376b0d104c1b3002a7287b9306c056003b5105b1b0880ac00a9c9950360d0158015376aa0de360d3003175376a20981a6
  | 6, 1, 7 => 0x5a188b5260d834c00b1d4e4c88260698015376a34982605b54ddac45f25c983670054da6be440d834c00003b5105b230d9401538822098360d3001daa02d8d8160560054e2aed440d834c00b354dda88260d9800ed4416c6c1a063000015388aa06c1a500602c6ed4413034c000054e4c88378694015379220b61a05b002a71588a2098366
  | 6, 1, 8 => 0x3dd404c0d02c0ac00babb5104c1b0698015376b11107b0d3002a6ed6ba206c1a60054dda882d8d81ac0076a20f65b0581580171622d510360d354de4d3441306c1a700589dad3260d834c007fb116a4c230d980153622d52e4c1b3002a72a933b498366a9bfda688260d816e00a9bb50c4c1b0698016276b4d10360d3002a6f24ba2098366
  | 6, 1, 9 => 0xb7bfd8888260d80af6f83b11104c1b069c018076ad5105b1b3002a6ed441bc340560056de488260d816c00c0d4da688260d98015376a20de4c063002deed4416c6c1a60054e22ed4411434c00ba3b56a97260d98015398bb5105b1b3002a7407fbb4983660054de48d260d816c00b7bb588883786980169b2b116a360d3002a72688bb46c1a6
  | 6, 1, 10 => 0x3b5104c2287816c00a9bb5105b1b029aa707622d52e4c1b3802e8ed441bc340b60054e0eed5413034c00a9c996a882d8d9801539cbb498360d3002a6ed5aa20de4560054e0eed5422034c00a9cadda4c1b0698018bb154dda88263002a73976a206c1a60054dda92260d80ac00a9b4d1a4c1b0698015376b116a9737b002a6ed5222098366
  | 6, 1, 11 => 0x54ea0ed440d834c00a9be18888260698015376afd105b1b3002a6ed66a20b63660054e98ed441306cc00a9b91104c1b0698017ba9bb5105b1b3002a6ed72a20b63660049a3288260d834c00a9d01dac42d8d98015376b68980b02b002a6f7441bc6c1a60054e4e8d260d834c00a9bfda6c4260d98015376b69100b02b0030153a7bb5101a6
  | 6, 1, 12 => 0x5f2a6c45a9306cd5376b4d2e4c1b02dc0180b4bb5104c0d3002a6ff79220983660054e4c97260d80ac00a9bb55c6f0d0158000076a80981a062801da88261186c0c60054dda97441bc6cc000054dda882d8d96dee86222098360d3802c4ed4416c6c0b60054e6326260d834c00a9b1182a81b0698015376acd106f0d3002a6ed4916c6c0b6
  | 6, 1, 13 => 0x54ddac45e28034c00b2b116aa81b0698015376ad51a6f0d300304ed441bc340560054da0cd5a8d834c00a9d25da88260698015376a20d6360d3002d2ed54068160560054dda8d378d816c00c0d4ddab5441bd8015376a20de2f0d354dd0c45aa5c983670054d88b5260b834c00a9bb5104c198698015376a20b636013002a6ff622d498366
  | 6, 1, 14 => 0x54e22d3260d834c00a9bb5246f26069801537fbb588b537b5bddac44b9306c05700602caed4413034c0076b4cde1a058158017476aa098360d3002a6e5441308a1a60054dda92441bc34c00a9c1dda882d8d980180a9bb5404c0d3002a71776a20de1a6005d1daa8440d834c00b154dda88378158017ba9c9898360d3002a726729306c1a6
  | 6, 1, 15 => 0x54e0aed4413034c00a9c0d104c1b0698015376b4c98451b3002a6ed44130780c60054e0ef74413034c00a9bb5164c1b06980000a9bb5107b37a802a6ed69a208a366003c9104c1c86816c00b2bb5a6360d0158015379a2098360d3002a6ff65ad49836600595daa80d02c0ac00b13b5106f260698015376b11506f0d3002caf2622d4340b6
  | 6, 2, 0 => 0x54dfeed441bc6cc00a9d3d88b54b8d98015376b2d6a4c063002a6ed61220de1a600002a726769bc34a00a9bb558881b0698018aa9bb5104c1b3002a6ed65ad5100c6ba3b56a883793034e00a9c5622ed440d9801657bb116a3602b002a6ed441bc34086005c1da88260d834d5388b356a881b069edeed62a2098360d3802a6ff7ba2098056
  | 6, 2, 1 => 0x54e4d111b02c0ac00a9c1dda8d2602d8017eb2b116a360d3002a7287b9306c1a6005c5dac45a8d834c0000589da8826115400ed51130340b02b001da92261186c1a6a9c1ddad34413034e00b1d4e4ced2606980153933fc983602b001da882d8e4160560054e0eed4ba2098c00a9bb5a6be1b0698015376ba1105b1b3002a6ed441306c0c6
  | 6, 2, 2 => 0x56dda88260f00ad5383b116a8826115c015376ad5105b22b002cd6576a2098366003b5106f1c86816c00a9c99dab52d8d9aa6ed622d5584c1b3802a6ed44130741a60054e2eed622d434c00a9bb5105b260318015376a20983b0d3003035376b4c983660054dda88260f418c00c0d4ddad3440d9800ed5c22098360d3002a74f76a486c056
  | 6, 2, 3 => 0xba3b5a688260d834e00a9d3dda881986980165622d51a3605b002a6ed4ca48983660054e9eff622d46cc00a9c45106f260698018076a80980b02b002a7315aa20de1a6005d1da97441306cc007c22098360d031801538222098360d3002cac45aa5c983660054dee882d8d834c0093465da4c1b06980165622d52e881b3002a6ed509306c1a6
  | 6, 2, 4 => 0x54dda974416c6cd6f7fb11104c1b069c0180a9bdd104c02b002a6ed52280983660054deec45e1300ac00b1d4de4882602d8016576a20de1a02b002a71776a206c1a60054e0eff76a2098c00a9bb58897441bd8015393220981a06300300ed4416c9836600601da88261140ac00a9bb5406f0d01580153699306c260d3000016676a20b6365
  | 6, 2, 5 => 0x54d9ab5441bc34c00adbb5105b1b02d8015376a20981002b002a6e55aa20de1a600002a6ed441ec6ca00a9bb5788826031aa6ff622d52e4c1b3803015776a20981a60054ddac4469bc16c00b1d4da688260698015376a2090360d3002c4ed441306c1a60054e4c882d9306cc00b2bb5244c1b0158015376a20de4c22b002a6ed491306c1a6
  | 6, 2, 6 => 0x54e68c45a9bc34c00a9c992e4c1b069aeced5aa2098360d3802a6f7441301c0560049950360d02c0ac0000595da882d8d94015376a20983f0d3000015376a80b6365b7bb588882d9306ce0088a2098461b069801809322098360d30018ab7441306c1a6ba3b56a88260d834e00a9c45dad31b0698015383bb588882db002a6ed5f220de1a6
  | 6, 2, 7 => 0x58aa6ed441bc34c00a9bb5104c1e08980000a9be1104c1b2802a6ed492349836600602c4ed4413016c00a9bb51a6f26069801747fbb5104c1b3002a6ed46a20de1a600631da88378680ac00a9d3dda881b031801657fb116a4c1b3003035376a20de4c6003b5104c231146cc000054dda883d96d4015ba9bb5106f02b002caff622d510366
  | 6, 2, 8 => 0x3b5106f0d0300ac00a9c05ee88260158017476b11105b1b354e4cc45aa5c98367003dd105b1b02c0ac00a9bb510541b0698015369a5c983602b002a731699306c1a6b7c998888260d834e00a9bfdda882d8d980162a9bb5244c1b35bddac44b9306c1a70054e18ff622d498c00a9cc5a6881b0698015376a20de5202b002a6ff76b11106f6
  | 6, 2, 9 => 0x602a6ed5413034c00a9c45104c1b069800ed469308c360d3002a6d366a206c1a6005eea6d3260d834c00a9b95104c1b0558015372b4c98360d3003015376aa1101a6003b5106f0d02c0ac00a9bb59688260318015376a2098451e3002f75369a206c1a60054dcad3440d834d78a9bb5104c1b069c01657bb116a360d300302ed441308c366
  | 6, 2, 10 => 0x3b5404f2606816c00a9bb5104c228d98015376b057c360d3002caed622d52e3660054ddacb5a9308ac00a9bb5264c1b02d80153933fc98360d3002a6ed65ad5104560054dda882d93c6cc00b2bb5104c1b031801537aa2098360d3002a6ed622d8de1a6005bd88b54b9306cc00a9bb5264c1b0318015376a809836063002cb115aa206c1a6
  | 6, 2, 11 => 0x1da882d8d818a00b153dda881b06980153933b4981a063002a6f74413c981a60054e80f2260d834c00a9d3dda921b0698015776a48983602b54ddacd5f2206c1a70054dda883786812c00b7bb5106f0d0158015388bb5106f0d3002a726888d8340b60054dda883d8680ac00abbb5106f0d0158015376b11806f0d354dd4c45aa2098367
  | 6, 2, 12 => 0x56dda88260f034c00a9bb5104c200698015376a20b64c22b002c75376b4c981a60054dfed3260d80ac00a9bdd888d260d980165a9b116a971b3002c75376b4d101a60054e4ced2d9306cc00a9bb5244c1c81580153a4bb5100b02b001daae37868160560054e4ced4416c6cc000054e2aed440d940000a9bb5a66f0d2802a71776b11101a6
  | 6, 2, 13 => 0x54e4cd05a8d834c00c0499da4c1b0698015376a3498360d3001dac55b9306c1a600601daa02606816c00b154e2288260d98011176a208c360d3002b75379220981a600002deed4416c6ca00a9be1104c0d01580181a9bb5104c1b3003015376a20b63660054ddacd5a9bc34c00a9bb5246f058158015372a20b63605b002a7407696c6c056
  | 6, 2, 14 => 0x54e80ed378d834c00b13b5404c1b069801539322098450d3002a6ed44130861a600595da92260d834c00b2bfddac45a8d98015379220a44c0d3002a6f0441306c1a60054e78c45a9306cc00a9bc972882602d80180a9bdd104c0d3002a6ed4416c6c2a6005bdfec45a9306cc00c03b5104c2286980153a03dc981a02b54e0ec45f220981a7
  | 6, 2, 15 => 0x54de4882d8d80ac00a9bb57888261158015376a20b636003002c75376a20b60b60054dda883096c6cc00a9bc990882602d80180a9bb52e88263002a6ed4416c6c0e60054ddae1441306cc00a9b95106f26069800ed4416c783602b002b95376a2098366005d20eb54413034c00add4dda882d8158016576b1150360d3002a6ed683346c1a6
  | 6, 3, 0 => 0x54e54ed441306cc00a9d3e22881b0698018b76a2098450d3002a6d34416c983660054e68c4441bc34c00c1d4dda88260d98015389a20983602b595dac45aa20de1a700602a6ed4693016c00b2d4dfec45a8d9800f250130340b02b001ee88260f0340560054da6882606818c00a9bb5506f0d0158015376a5898360d3002a6ed4416ca4056
  | 6, 3, 1 => 0x54dda88260e418c0076a2098360f0318015376a20de520d3002a6f2441303c0b60054de488378d834c00a9d3dda88228d980162adbb5104c1b3001ca88261186c1a60054ddad3668d834c00c03c9104c1b02d80162a9bb51a4c1b3002a71176a206c1a60055dda88260d818d5376b55104c1b069c015ba9bb5106f0d3002a6ed441bc4c1a6
  | 6, 3, 2 => 0x55dda88260d83cc00a9bb58c882d8d980180a9bfdda882635be0ec4441303405700002a6ed562206ca00a9c4588be1b0698015376a20de0c05b002a74083bb4981a60054e62c1260d834c00a9b4d2e4c1b0698015376a20983615b002a746769306c1a6003b5244c1b0880ac00c034d104c1b069800ed441bc441a02b54e0ed344130340b7
  | 6, 3, 3 => 0x58dda882611834c00abd4dda883782d8015376a2098390f30000153932a06c1a50054ddacb441308ac00b2bb5104f0d02d80181a9d3dda881b3001da88260d86a1a600589e4882606816c00b2c45104c1b0698015388a8098360d3001da92260d8340c60054ddab5441bcb6c00003b5106f23069400ed501bc340b02b002a6f249130340b6
  | 6, 3, 4 => 0x54dca88260d834c00c03b56a88378698015376a3c98360d3002a6ed4916c160560058aa71176a206cc00a9cedda4c1b0698015398bb5106f0d3003015376b11105b600595da88261146cc0076af5104c1b0698015376a8098451b3002a6f7491306c05600002cad3440d834a00a9d3dda8d1b06980153a63b5103605b002a6ed441bc340d6
  | 6, 3, 5 => 0x54dda8d3782c0ac00a9c99da4c22869800ed5aa20b6461b3002a74976a20340b60054ddaa8260d818c00ba501da4c1b0698015376a20de1a053002a6ed542206c0c60054e22b5540d834c00a9c996a88378698015383bc9104c0d3002a6ed4ba20de0560059680c45a8d834c00a9c1dfe882602d8016276a20b60b02b002a6ed68220b6366
  | 6, 3, 6 => 0x60aa6ed4413034c00c0d95da88260d9801539744498360d3003035376a80983660054e0eed4416c0ac00a9bb5104c1b071801659a3116a360d3002a6ed491bc340b60054ddacd441bc34c00a9d01da5b1b0698017ba9bb5106f0d3002a6ed72a20de1a60054e82ed260d834c00adbb5106f0581580153a03b5886f0d3002a6ff699306c1a6
  | 6, 3, 7 => 0x3b5104c1b08818c00b2bb510521b01580163a9bb5104c0d3002a6ed69a20b63660054dda883786804c00a9bc9104c1102d8015376aa498360d3002a6ed642e51036600595da8d260d834c00a9c55feed440d98016f7fb11104c1b3002a6ed69930340c60054e4cd0260d834c00a9bb5a6880d03180000a9bb5106f0d2802c4ed441bc340b6
  | 6, 3, 8 => 0x601dad3260d834c00a9cfdda4c1b06980153933c8983605b002a71b769306c1a600601dad3440d834d5376b356a882d8d9c01537fbb5106f02b002a6ed5da20981a600445104c1b06818d7876a2098360d02dc015383bb5106f0d3002c55372a20983660054e84ed260d834c00a9bb5107d2d8d98015376b056a5b1b3002a6ed6996c98366
  | 6, 3, 9 => 0x5d1dac45a9bc34c00a9c4d104c1b0698018076a20983c02b001dab550130340c6003b5104c228d818c00a9ca1ee4c0d015801539334d10360d3002a6ed4418c1605600002a7264b9306ca00a9bb56a882d8d9800ed4416c9e3605b000015376ab8de1a5003b588b63786816c00a9bc98892260d980176622d510360d3002a6f24416c6c1a6
  | 6, 3, 10 => 0x54ddaac4ba206cc000058aa6ed441bd4018bc054dda88263002df11441306c1a60000304ed441bc34a00a9bb5105b0602d8011976a2098360d3002c4ed541306c1a60054da6882611434c0076a20f61a05815800ed441306c220f35e2deed441306c1a70056ea6ed469306cc00b13b550881b069801537ba209836063002e8ed4416c6c056
  | 6, 3, 11 => 0x54dee882d8680ad5376b116aa837869c0000b2bb5a6360d2802cac45aa5c6c0b60055ea6f7441306cd5383b116a882d931c0163b154dda88263002deed441308a366ba3b56aa8260d834e0076a80b61a058158016f76b112e4c1b3002a6ed441bc440b60054dda8d291306cc00b2c45da881b0698015376ba1106f0d3002a71176a806c1a6
  | 6, 3, 12 => 0x54e2eed440680ac00a9bb5105b0f02d80165a9c4510360d3002b6f244130340b6003b51a4c1b06818c00c03b5105b1b02d8015379234981a05b002a731622f86c1a60054ddab5441ecdec00c0bb5104c1b0318015376a2098451cb00280ed2d8d81605600606a6f24413016c00ba3b5106f1b06980157a9bb5105b05b002a74f72a206c1a6
  | 6, 3, 13 => 0x54e5d11768d834c00a9bdd244c1b0698015b76a20b60b02b002c4ed5aa209845600571da88260d818c00c0dbdda88260d98015376a34b60b02b54dfec45aa20de4c70054dca883782c0ac00a9bdd1a4c1b01580000a9c99fe4c1b2802a6ed441bcb64c60054dda882a8d834c00a9c99dab5378698015393220b63605b002a6ed441bc8a0b6
  | 6, 3, 14 => 0x5960ec45aa2034c00a9c45504c1b0698015393220de4c0d3001daa837868160560054e22a8440d834c0076a2098460d0318016572a2098360d3002a6ed4ba20de1a60054dda87260d834c0079220b6360581580180b13116a88263002a6ed622e5100c60054dcaa0260d834c00c03b5106f26069801627ba2098360d3002c753a7bb5101a6
  | 6, 3, 15 => 0xba3b56a97441306ce00a9c1dda882d8698011176a206c1a063002a6ed541308a3660056dda883786816c00a9bb55088228d98017483bb5104c0d3002caed540d8340560054dda8d3786816c00a9b11744c1b069aa6ed69a4898360d3801da882d9308c36600595e4c45a8d834c00b2bfd88b51b02d8015376a5d244c1b3003035376a20de0b6
  | 6, 4, 0 => 0x499104c230d834c00a9bb5a6882286980163a9bb5404c0d354e2ec45aa20981a7a9bb588b54b9bc98e00c054e80ed2606980153933b5a6360d3002a6ed5f2a06c1a60054d9ab5540d834c00b33b56a882d8d980000b2bb5106f0d2803056576a20981a6005d9dac45a8d834c0000601da882611540000a9bb5406f0d2dbddac4441bc981a7
  | 6, 4, 1 => 0x54dfeed441bc34c00c0d4ddaa8260d98015776a20983905b002a6f7441306c22600606a6ed542206cc00a9bb56a883d8d98016588a206c0b02b002caf7622d4340560054ddac14416c6cc00a9b116a93260d9aa6ff69b11104c1b3802df1176a206c1a60054ddad32611434c00a9cc622c41b06980165b1bb5104c0d3002caed441486c1a6
  | 6, 4, 2 => 0x601da88260f034c00a9c9a221a058158017476b11106f0d3002caed5aa20b63660054d88b5260d84ec0076a2098390f02d800f7441bc340b02b002a6ed5aa80b63660054dda882d9306cc0076a81104c0d0318015369b4098360d3002a6ff76a48983660054dda88260f46cc0076a20e66f0d015801536fb4c98360d3002a6ed44130340c6
  | 6, 4, 3 => 0x601da88260d834c00a9c452e88260d9801537c2d5104c1b3002a6c45f220b6366a9c320ec45aa2098e00a9c99da5b1b02dae8ff76ad5104c1b3802a6f7441308a36600602a6f24413034c00a9bb58cb537869801539330498360d3001ca88260d8340c60054ddab5441ecb6c00ba3b5105b1b069aa6ff622d5104c1b3802dced441306c1a6
  | 6, 4, 4 => 0x5bdca88260d834c00c054dda882d815aa6ed69b112e4c1b3802a711469306c0b600002a6d34b9306ca00a9b95105b05815801539322098360d3002a6ed4416c6c0160054dda92279306cc00a9bc9a64c1b02d800ed5ba20b63602b002c4ed62220b6366a9c45a688260d834e00a9bb5106f278698015376a20b64505b001dacc441306c1a6
  | 6, 4, 5 => 0x54e22ed540d834c00a9c99da883786980180b13b588b5263002c55376a20980c6003b5104c1b08c18c00c0589dac45aa21801538bc45104c0d300000ed441bc340c50054ddada260d834d74a9bfd6a88260d9c00ed441306c310d3002a6ed6d2206c1a60059588b51302c0ac00a9bb5107b37931aa6ed69a2098451b3802a727791306c0b6
  | 6, 4, 6 => 0x58ea6f7441300ac000054dda883d86940180a9bb5106f0d3002a6ed622f0de1a60054dd688260d834d5376b116a97260d9c018b76a2098360d3002a6e5441bc340b60054e80ed378680ac00a9bdd1a4c1b0698016376a20981a0635bddac4441306c1a700606a6f7441306cc00b2c1ddac45a8698015366ad52e4c1b3002a726769bc981a6
  | 6, 4, 7 => 0x499da4c230d834c00a9c49104c1b02d80162a9c99104c1b3002a71576ad5103660054ddad35a9bc34d5376b4d1a4c1b069c00ed5aa20b636063002a6ed4416c8c3660054dda88378a834c00b7d8dda88260698015388bfd104c1b3002a6ed4ba349836600602c4ed441306cc00a9bb510612d8158015376a20983614b000016f76a20de1a5
  | 6, 4, 8 => 0x54ddadf698d834c00a9bb5106f0d00180153a7bb5105b1b3002c55b76a209805600002a6f84413034b74a9bb56a97260d9c015376a20de1a073002a6ed491304c05600002a7407696c6ca0076a20de3c0d01580153a7bb5101a063002b6ed469306c0b6003b5104c2311434d74b7bb5104c1b069c015376b11728822b00001537fb4c98365
  | 6, 4, 9 => 0x3b5104c228e416c00af3b5104c1b0698016976a20981a063001daa126068160560054da6883793034c00b33b5105b260d980153803c9104c05b002a6e5541306c1a60054de492260d80ac00a9bfd9ab5260d98015376b4da0360d3002a6f2441bc980b60054dcaa8440d834c00b7bb56a882d8d98015379220de1a02b002aaed441306c1a6
  | 6, 4, 10 => 0x54dda932606818c00a9c31da88260d98015376a80981a06300300ed622d5401a60054e5092260d80ac00a9bb588be2d8d9801537fbb51a4c1b3002cb11440d8340b60054e9f26440d834c00a9cd9dac4378698015376a20f64c1b3002a71176a5d103660054dda88299306cd6576b116aa81b069c00d5441306c1a02b003014f76a206c1a6
  | 6, 4, 11 => 0x54d88b5378bc34c00b1d4ddaa8260698016576a20b64c1b3002a6c95a9301605600601da883782c0ac00a9bb5104c2286980163a9bb550880d3002a6ed5016c9836600602d2c45a93034c00a9bb540882d8d980153a63b5100b02b002a726769306c1a60054e22ed468d816c007922098461b02d8016576a20981a063000015376aa0de1a5
  | 6, 4, 12 => 0x601daa0260d834c00c059588b544069801536fa2098360d3002a6ed441c4de1a600632a6f2441306cc00a9bb5246f1b0158015388aa06c0b02b002a726441bc160560054ddac6441bc34c00a9bb5107b2d9318015376a20da4c0d3595fec45aa20983670054e2f1176a2034c0069a2098461b069801536830498360d3002a740769306c0c6
  | 6, 4, 13 => 0x54ddab5562206cc00a9b952e88260d980180b13b58888263002df0762220981a60054e22ff76a206cc00a9bb5a0883786980180a9bb5105b0d3002a6f244130780b60054dda882609818c00b2c99104c1b0698015476a2098360d3002d965622d46c1a60054dda88288d834c00b2b416a881b069801539a4456a360d3002a6ed489306c1a6
  | 6, 4, 14 => 0x54da688260d834c0076a80a44c0d01580153932d550360d3002a6e5469306c0b60058aa6ed441308ac00a9d25da88378698016976b216a0b02b001dab5441bc8c1a60054de488260d816c00b154e4ced260d980163a9bb5105b1b3002a6ff622d4de366ba3b56c88260d834e00a9bc996b52602d80153792209836063002a6d3609306c1a6
  | 6, 4, 15 => 0x2a6ed4ba20dea00a9c35da881b0698015376a20983c1cb002a727441306c1a60054e57077693034c00b1501da4c1b0698015383bb5244c02b002a6f276a20de0b60054ddac45a9bc18c00a9bdd72882601580163a9bdd104c0d3002a6ed4f220981a6b2bb588b54b9306ce00b2b4d6a881b069ae2ed6222098360d3802b95376a20981a6
  | 6, 5, 0 => 0x54ddac4499306cc00a9bdd90882601580000a9bb51a6f05ad4e0ed3441306c1a70058ea6ed4ba2098c00a9c4d104c0d015801538abb5104c1b3002a6ed699bc981a60059acac45aa206cc00a9bc9104c1b079800ed4416c9836063002a6ed69a20de1a60054e5d26440d834c00acbb5104c1b0698015379220b64c05b002a6ed66aa06c1a6
  | 6, 5, 1 => 0x5eea6ff441306cc00a9bfdca88260d980174622d52e4c1b354ddacd5aa20de1a700002a70776a20b6a00a9d3e4ced1b0698015376a20de36063002a72688b106c1a60054dd888260d834c00b1d4dda8d2602d80163a9bb5004c0d3002aeed44130340c60054dda883e9bc34c00a9bb582b537869800ed6a9306c1a02b54dfed3441306c057
  | 6, 5, 2 => 0x5966cc4440d834c00b2b116a921b015adeff622d5104c1b38024c88260d8340c6003b5404c0f02c0ac00a9bc9244c1b06980180b4bb588b50d3002a7077fb116a4c60054ddab5441bc34c0076a20de4f0d02d8016f76a20b64c1b3002a7077fb116a886005a1da882602c0ac00a9d3dda882286980166a9bb5105b1b3002a6e5441305c1a6
  | 6, 5, 3 => 0x54dcac44416c6cc00a9c99da6f05815801537ba20981e02b002a6ed481306c1a6a9ba1a688260d834e0076b4c98461b06980153a4bb588b50d3002d35376a20b636600595da88278d834c00a9bb5004c0581580162a9b4d104c1b3001dad3441186c1a60054ddad0608d834c00b13c9104c1b069801807ba20983602b002e8ed441bc34056
  | 6, 5, 4 => 0x589da882d8d80ac00b13b588b5378698016f9322098360d300300ed62280981a60054e5092260d834c00a9c25ee882601580000a9bfdda8837a803016576b116a1a60054df0ed441306cc00a9c99105b058158015376a20de5b05b5d1feb5441306c0b70054ddadf440d834c00a9bb58892378158015376a20b636033002a6f25e220980b6
  | 6, 5, 5 => 0x601da883786816c00a9d31da882d8d980000ba3b5105b1b2802a6ed501308a1a60054e92ed440d834c00a9bdd244c0d01580153a044498360d3002cb26769306c1a6a9bb5a697260d80ae00a9c996a97260d980140769bc340b02b002a6ed5aab8de1a60058ea6ff76a2098c00b2d4dda882d8d98015383bfd104c1b300300ed44130721a6
  | 6, 5, 6 => 0x58aa6ed5aa20dec00a9bb588b7378698015376a48de360d3002a740769308a3660054e22a81b06816c00b2bb588bc1b0698015393220de1a05b00304ed5aa20de1a6005d1fec45a9306cc00a9c1dda88260318015376b4d82360d3002a74f792206c0b60058aaeed4413016c00b13dd104c0d01580169a9c9898360d3002caed441308a1a6
  | 6, 5, 7 => 0x54ddad3260d834c00a9bb550882d8d98015376a20a44f1b3002a6ed69a206c1a6003b5107c260d834c00a9bb5504c0d031adeed622d52e4c1b38018eb5441306c1a60054e6911440d834c00b13b5104c0f02d8016276a20de360d3002caff622d4160560054ddaa84406818c0076a20b6461b02d80163a9bb588882db002a74f69a206c1a6
  | 6, 5, 8 => 0x54dda882608c34c0079220de1a0581580153793b5105b05b002a727769306c1a600615da88260d834d7476ad52e4c1b02dea711622f910360d3803195376a20b6366a9bfd88b5541306ce00a9bdde488260d98018ea9bb5106f05b002a6ed441306c18600589da7e260d834c00b2bb5a6b51b0698015376aa0b64c1b3002a6ed441306c156
  | 6, 5, 9 => 0x54ddab94416c6cc00a9b416aa81b06980000a9bdd1a4c1b2801da88379308c1a600601daa8260d834c00a9bc9404c1b02d801539a3356a360d3002cac45aa206c0c600606a740769306cc00c03b550881b06980166b2bb588b51b3002a72e933b46c1a60054de4cb4413016c00a9bb55888260d980000a9c5dda880d2802a6ed441308a266
  | 6, 5, 10 => 0x54dee88260880ac00a9bb5888837831800c45c22098360d3002cad3441306c1a6003b5104c228880ac00a9c99504c1b0698015376a20b6360b3002a6ed449306c1a60054e4ca8440d834c00a9bb5105b1e02d801537922098451b3001daa026088160560054e4cff5a9306cc00b2bc9104c1b02daa70769b11104c0d3802caed4414834056
  | 6, 5, 11 => 0x3b5104c2286818d5383b116a8826069c0162a9bb5a6881b3002cb3676b106c1a60054ddac45a9bc8ac00b141dda882606980126769306c1a063001daa026068180b60054e4cf22606816c00a9bb5105b1b02d80181a9bb5104b1b3002a6ed64220b636600445404c0d02c0ac00a9c1dda92260698015376a20b636063002a71783bb5101a6
  | 6, 5, 12 => 0x606a6f2441306cd7483bb56a8826069c0157a9bb5105b1b3002a6ed62a20b63660054dda882d8d848c00a9d31dac4440d98013b76930340b02b54dfed3441306c1a70054e4cf7260d80ac00a9bb58288378698015376a20ac360d3000016576aa06c1a50054dee882606818d6f76b11504c1b069c0162a9bb5a64c1b3002f4ed441306c1a6
  | 6, 5, 13 => 0x55ea6f74413034c00a9bb5106f260698015376a20de451b3002deed441308a1a60054e0eff6222098c00a9bb5105b1b0798015376a209836183002df26769306c1a6003b510713786816c00a9bc91a4c1b06980165622d46c2f0d3002a731933106c1a60054e4ced2d82c0ac00a9b6da6881b0698016fa9bb5105b1b3002a6f74416c98366
  | 6, 5, 14 => 0x54dda8d2d8d80ac00a9bdd104c0f069ae95383ad5104c0d3d4ddad34416c9836700601ee88260d834c00a9d25dac44406980181a9bb588b537b002a6ed441ecde0b60059588b5490d834c00a9bb5104d1b069800ed501303c1a05b002a6ed551306c05600595dab5441bc34c00a9d0222ed1b0698018076ad5104c22b002a6ed5aa80de1a6
  | 6, 5, 15 => 0x54e9eed440d830c0076add106f0d015800ed63ad498360d300300ed4ba20983660054e12f74413034c00b13b58888378698015376a48b6360d300303537ba20980560054e9eed698d834c00c054d88b54b9318015376b11246f0d3002a6c45f220de1a60054dc2c45a9306cc00a9c99da6f0d02d8018176a80980b02b002a6ee441306c1a6
  | 6, 6, 0 => 0xa9bb5a697260d834e00c03b51a4c1b02d8018ea9bdd104c1b3002a6ed4a1306c1a600606a6ed441bc6cc00ae3b5104c0d0318015376ab8de4c0d3001da88261186c1a60054e4c97441306cc0069a2098360d0318015376ab9106f0d3002c4ed441308a0b6003b5105b290d80ac00b13b5105b1b0698015376a20de1a00b002a6f74693034056
  | 6, 6, 1 => 0xb7bb58897441306ce00b2bb588b51b03180162a9bb5106f263002a6ff76a20980c6bc3b58888260d834e00c13b5106f26069aa6f7622d52e4c1b3802a6ed699bc1605600602c4ed441300ac00a9c991a4c1b02d8015388c1d104c0d30031d5376a20b60b60054dda8d2607816c00a9bb51a6f1b06980180a9bb5244c02b54e4cd3441306c1a7
  | 6, 6, 2 => 0x54ddaa82611434c00b2bb5a64c1b0698015369ad52e4c1b30000180a9bb5105b50054ddaa84411434c00b2bb5a6881b0698015376b4d40360d3002a72676aa06c1a60054e80e5260d834c00a9cd2624c1b06980169769f498360d3002a6f244130720b60054e6931440d834c007922098360f02d8016f69a2098360d3002a70776a2098456
  | 6, 6, 3 => 0x589da88261186cc00a9c99fe88260d98015376a20b6361135e2e8ed441306c1a70054e68cd440d834c00a9be9104c05815800c45aa206c350d300300ff76a2098366003b56a883786818c00a9bb5106f230698016676a20b63605b00301537fb116a4c60054ddac44416c18c00b4d4da64c1b0698011176a80340b02b001dac45c1306c1a6
  | 6, 6, 4 => 0x54ddadb698d834c00a9c9a22360d0158015383bb51a4c0d3002cac45aa208a3660054dda88318d834c00a9bb5107b1b02d801537bbb5105b1b30018cb6441306c1a60054d88c15f0d834c00c0d4e0eed441318017488a2098360d30000153a03b4de1a50054ddab64416c6cc00b2d4da6881b0698015376a2098360d3002a6ed499306c056
  | 6, 6, 5 => 0x54dda88260d83ec00a9c9988882d8d98015376b11106f22b5bdfeed62220983670054ddaa02d8d816c00a9bb5106f1c82d800ed4916c6c0b02b002a6ff622f098366005d1da88261146cc00c03b588882d8d98016f76ad5106f0d3002a731622d4de1a60058ea7407693034c00a9bb56a883d8698016588a20340b02b002a74f76a20de1a6
  | 6, 6, 6 => 0x5eea6c45a9bc34c00a9b95105b1b0158015372b116a6f0d3003015376a20980c60054dfed35a9306cc00a9bb588bc260318015376ab910360d3002a6ed441ecb60b6b2c1d88b54413034e00a9bb588bc440318015369a2098360a3002a6f2541306c0b60054e6cc44b9306cc00a9bc950881b02d8015376a20b6451b3002caed4416c6c0b6
  | 6, 6, 7 => 0xb7d4dfec4441306ce00c03b5404c0d015801537c2d5104c0d30029eed441186c1a600606cac45aa206cc00a9bb5105b1b04d800e550130340b02b002a6f7441308a1a60054ddac45f1bc34c00a9be1104c1b02d8015369aa098360d3002a74076ad4b63660054e4cf7260d834c00a9be1104c1b0318015376ab898360d3002a6d3542206c1a6
  | 6, 6, 8 => 0x606a6ed62220dec00a9bb52692260d98016576a20de4c0d3002a72676a5c98366003b5a64c1b06818c00b154dda88260d98015376a80de4c0d3002c75379220981a60054de4d32606816c0076b4d10360d0318015376a81106f0d3003037476a209836600002a6f2491306ca00c13b5104c1b0698015376a9510360d3002cac45aa346c1a6
  | 6, 6, 9 => 0x5bddad3440d834c00b1d4dda882d815800ed441bc8c0b02b002a6db441306c1a60054dda8d2d8d834c00a9bb5104c07031801537bb4c983602b54e54c45aa5c983670054dca88378d834c00a9bb5888d378698015376b39105b1b3002a72779130340b6005f6a6ed4413034c00a9c460eed4406980181a9bb5105b1b3002a6ed551306c1a6
  | 6, 6, 10 => 0x54dda88260d82ec00b4d4ddad31b069801539a4996a360d3001daa0261186c1a600632a6ed441bc0ac00c056dda882601580153843c9104c05b002a6c45a98c160560054e5c88260d834c00a9bb56aa8378698015376ba9104c1b3002cad3440d8160560054e6cff621306cc00a9c995036058158016f76b4c98360d3001dac7441306c1a6
  | 6, 6, 11 => 0x54e24882606816d5383b4d104c0d015c016176a2098360d3002a6ed682a06c1a6003b588b51b0d434c00b2c4588b51b06980163a9bb5106f0d3003178076a20983660054e2aed440d816d6fa9bb58897260d9c015376b4cde1a05b003016276a20981a60054e9eed440d834c0076a20b6360602d80180a9bb5244c0d3003055376a20de1a6
  | 6, 6, 12 => 0x54dee88260e46cc00a9bb5106f058158016f76a20b63605b002a6ed441bc18056005eea7074413034c0076b15105b1b02d8015383b95104c0d3002a6d34ba209836600595dac45a9146cc0076b196c4c1b069801537fbb5104c22b002a700792209836600596a6ed698d834c00b33b5104c1b06980153933fdda4c1b3002e91176a206c1a6
  | 6, 6, 13 => 0x54dda93260d834c00a9bb5404c1b0698015393a34983605b003176276a20981a60054ddad3260d828c00a9bb4fc4c058158015376b11105b22b002a6ed65ad5401a60054ddad3440d828c00a9b116a883796d800ed4416c6c1e05b002a72676b10b6366003b5106f2606818d6f83b116a8826069c015369a34983605b001e48d260d8340b6
  | 6, 6, 14 => 0x54dda9a260d834c00a9bb5106f0f0158015376a20f64c0d3002a6ed441ec8a3660060aa6ed622d434c00b154e9eed440d980181b2bb588b51b30028eed441306c1a60054dda882993034c0076a34b636058158015372220983605b5d20eb544130340b700595da88260d834c00a9bb58ab537869801537ba20de4c02b002a74c76a206c056
  | 6, 6, 15 => 0x602a7114413034c00a9bfda688260d980153a03b4981a063002a74976a2034056005a6a6ed441bc34c00ba395104c1b069801537c3dd104c1b3002a6ed562a098366003c9104c2306816d5376b356aa81b069c015376ad52e8837b002a6ed562a1103660054e18ed4413034c00a9bb55c6f058158015383bfd104c02b002deed441bc981a6
  | 6, 7, 0 => 0x54ddac45e2208ac00a9bc9104c1e0d98015376a48de1a02b002a7407696c983660054e22a80d02c0ac007ba2098461b0158015376b6c98360d3002a6e54416c6c1a60054e80ed4416c6cc00a9bb5106f0d0198015376a2098360db002a6ed572806c1a60054dcac4441bc34c00a9bb56a8d3782d8018276a20de0b02b002a6ed4421498366
  | 6, 7, 1 => 0x58aa6ed501306cc00a9cb9da4c1b0698016576b4c6c0b02b54dfecd5aa20983670054e5ced440d834c00a9bb5268d260d980165a9bb5106f0d30030565622d5101a600589da88378680ac00b2b116a36130698015383bb56a882db001da88260f04405600602a6ed441308ac0076a20b646058158015376b11784c22b003195379220981a6
  | 6, 7, 2 => 0x3b5104c228f00ac009abb5104c1b069af0ed441306c1a02b802a6f7699306c1a60054e8126260d834c00a9bb558881b02d80174b1bb5104c0d3001da88260f0340c600632a6ed4416c0ac00c0501da4c1b069801539a3b5105b1b354e0ec45aaa0981a700596c6c45aa2034c00b2d89da88260d98015399bb5105b1b3000017476a20de1a5
  | 6, 7, 3 => 0x54ddaa8441bc34c00a9bc9105b260d980153932a06c1a05b001da88260d8340c600607015376a2098c0000589da882d8d94015376a209845073002a6f244130340b60058ea6ed4416c34c00a9bfddab5441bd801537ba20983c02b002a6ff622d4de1a6a9bb588be4416c6ce00a9bc9104c0d031800ed441bc8c1a05b002a6ed5e280981a6
  | 6, 7, 4 => 0x49a22360d02c0ac00a9bdd104c1b0158017476ad5105b1b3002a734931306c1a600632a6ed441bc34c00c056dda8826069801537bb2d6a4c02b002a6ed69a5c9836600602a6ed4693034c0076ad9105b1b02d8016569a206c1a05b002a6ed541bc981a60054e68d05a8d834c00a9bb5a697440d98015398b1182360d3002a6e3441306c056
  | 6, 7, 5 => 0x5eed2c45a8d834c00a7d1dda881b0698015376ae5106f0d3001daa04416c16056a9bb59ab54b9306ce00b2cc588b51b0698016f76a2098360d3002cb4f76a206c1a60059622c4440d834c00a9bb588b53796d801807922098360d3002a74f76a806c1a6003b5104c1e86818c00a9bb5105b05815adeed66a2098360d3802a6ed4416c18056
  | 6, 7, 6 => 0x54e62ed621bc34c00a9bb5384c1b069800ed541308c360d3001ca882d8d8160560054ddacf5a9bc34c00a9bdd105b26015800ed542208c360d3002a6f74416c6c0b6005aaa6ed441306cc00b2b116a971b0158015376a84983605b002a6ed441bc341660054dda88260d84ac00a9bddda8837815801536a22098360d3001daa02d93016056
  | 6, 7, 7 => 0xb7bfd8888260d816e00b2bb5106f058158017bb2b116a360d3002cae5622d46c1a60054dda92260d818c00a9bb5105e2d82d8015376a20983e0d3002a6ed441bc340b60054ddaa03782c0ac00a9bb5a0c42d8d98015376b21106f0d3002a711491306c056a9c1588b54413034e00c03b5105b1b0158018076b116a6f0d3002a6ed441bc340c6
  | 6, 7, 8 => 0x54deeb5469306cc00a9bfddad3260d980180abbb5104c05b003015388bb5101a6a9c1d88b54ba2098e00a9bfddad3440d98015376b29104c0d3002a6ed65a80981a60054dda882d91c6cc00a9b117cb54b8d98015376a20b63601b002a71776ad5101a60054e4c882d8d80ac00a9bb5106f2d8d98015376a20de4502b002c55379220980b6
  | 6, 7, 9 => 0x612a6ed441306cc00a9bb510671b069801537c3b5104c0d354e4cdb441306c1a70054d92b5260d834c00c03b5106f1b06980157a9bb5244c1b3002caed501306c1a6005bea6ed441bc34c00b13116a8826115801537ba20de4c0d3002a74c76a206c1a60055ea6ed441bc34c00a9bb58a88378698015376a20de240d354de4c45aa5c98367
  | 6, 7, 10 => 0x589da88260d83cc00b2bfd88b51b01580181a9bb5106f02b002a6ed441306c1460054dda97441bc98c00a9c992e4c1b02d801537baf1104c02b002a6ed571bc340b60054e0eff4413034c00a9c99106f1b0698016376a20b60b02b001da883096c6c0560060acaed622d434c00a9bb5106f0f0698015376b0550360d3002c55776a2098366
  | 6, 7, 11 => 0x54e0eed4416c98d6f76b112e4c1b02dc0153a03b498450d3001ee88261186c1a60058aa6ed441bc16c00a7bb510360d0318016576ad550360d3002a74f79220340b600609da883786816c00a9bb51a6f2602d8015376aa098360d3002a6ed46a20de0b60054dda8d378680ac00a9bb550881b069aa6ed69a20de4c0d3802cb6376b116a1a6
  | 6, 7, 12 => 0x5be9eed440d834c00b4bc9104c0d02d80169622d4981a063001da97441308c3660054de4882608834c00c054dca88260698015376a20a44f0d3002caed698d8340b600589da92260d834c00a9b117ca81b069aa7077fb116a88263802a74f7ba206c056003b588b55006818c0076a20de520d01580153793b5105b1b3002a6ff622f96a366
  | 6, 7, 13 => 0x54dee88260f034c00a9bb5a84c1b069801537fbb5106f263002cac45aa20340c60054dda882d8880ac00a9c99fe4c1b02d801539341d104c0d3002f0d3441306c1a6003b58c882d8d80ac0076a3498461b02d8016676a20b60b02b002a6ed4416c6c0760054e2288260d818c00a9bd9104c1b0698015376a20b63c1b3002a6f779220981a6
  | 6, 7, 14 => 0x531da881b02c0ac00b154ddaa8260d98015376a20b636093002cac45aa20b63660054e68d0260d834c00a9b8d104c1b0698015776a20de0b02b002a6f2441308a1a60054deeed4416c0ac00b154ddaa8440d98016976a20b60b02b001da93260d8340c6003b5404c1b06818c00b2bc9104c0d02d80153933c898360d3002a6f250130340b6
  | 6, 7, 15 => 0xba3b56e88260d834f6f83bb5888826069c00ed441bc3c0b02b0000180b13b5104c500595ee88260d80ac00a9bb5105b0d0318015376a7498360d3002a6f7441306c1a60054deea0260d80ac00ba3b5105b260d980153a03c8983605b002a71176a486c0560054ddac45a9ecdec0076b156a6f0d02d801537bb2d104c02b003195376a3498366
  | 6, 8, 0 => 0x589dac45aa208ac00a9bb52e88260d9801537bbb5106f0d3002a6ed491306c22600525da880d02c0ac00b43b5104c1b0698015376ad9106f0d3002a6ed46930780b6005bddaa0260d834c00a9bb5106f110698015376a20b64502b002caed4416c160560054e80d3260d834c00a9bb588883796d80153933b4b63602b5d1fec45aa2098367
  | 6, 8, 1 => 0x54de4882609816c00a9bb51a4c1b03180153622d49826063002a6ed60220de1a60054dda883d9bc6cd5376b4d104c1b069c017176a2098360d3002c4ed441306c2260054ddacf441bc34c00a9cb9504c1b06980153933dc981a02b002c4ed622d4984560059588b54b8d834c00b4c98981a0581580153972a110360d3001feed441308c366
  | 6, 8, 2 => 0x54e4cc4441bc34c00a9c99da6f1b0698018076a20984505b002a6ed501bc340b60054e2292260d834c00c03b5105b1b069800ed491bc340b02b002a6ed469306c0b60054e68d3260d834c00adbb5104c1b031801749322098360d35bea70762220981a700602a6ed5aa20b6c00a9bb5004c1b0698018076b11106f0d3002a73469a206c1a6
  | 6, 8, 3 => 0x56eaeed441306cc00b13b5104c228d98015372a20de1a02b002a6f746a209836600002a6ed499306ca00a9bb56888260d98015376a4898451b3001dac44416c8c3660054d88be4b9306cc00a9c5dda88260698015393220b6360d3002a6ed441bc8a1a60054e9eed540d834c00b1445104c1b0698016576a20de1a05b002a711622a06c1a6
  | 6, 8, 4 => 0x54e66ed5a9bc34c00c73b5404c0d02dae8ed5aa2098451b3802a6ed541bc16056ba3b588b54b9306ce00c754dda882d8d98015376a3498360f3002a6ed5e220b63660054dda883786826c000054e4d111b06940162a9bdd104c1b3002a6e5491306c0560054dda882d8d850d7488ad5104c1b069c0153a03b56a6f0d3002a6ef441306c1a6
  | 6, 8, 5 => 0x2a6e54416c6ca00b2bb550881b06980181a9bb5244c1b3002a72626098160560054ddaa8500d834c00a9c45da881b0318018ea9bdd104c0d3002caff622d46c1a600606a6ed441bc34c00a9cd1dab53786980163a9b116a97263002a6ed441305c1a60054e2ac45a9306cc00b4bb588b50d031801537fbb5104c1b3002f95376a2098366
  | 6, 8, 6 => 0x595dac45a86818c00b1d4dda922601580168622d4980b02b000018076a80981a50054dda88270d834c00b13b51a4c1b069801539341dda4c0d3002f0ed699306c1a60054de488378d816c00bc3b5a6881b069801538abb5100b02b002a70c83bb5104c600606c4ed441306cc00b2bb5504c1b06980000a9bb5246f02a802a6ed539306c1a6
  | 6, 8, 7 => 0x55dda882d82c0ac00a9b4d2e4c1b02d8016576b116a5b1b3002a6ed511306c0560054ddad74402c0ac0076a2098390d031801537322098360d3002a74f7ba206c1a60055dee88260d80ac00a9bc96a92260d9800d4441306c1a05b001dac450130340c60054ddac44416c6cc00a9bfd88be260d98015376a3898360d3001da883788816056
  | 6, 8, 8 => 0x54ddacb4416c6cc0076a20de450581580000b1d4dda882da802cb3176b106c1a60054df0c45a9306cc00b2c4510360d01580153a7bb52e881b3002a6ed441ccde0560054df0f2441306cc00a9d01dad31b069800ed441bc340c05b002a6f744130720560054dda88260d83ac00a9c9988c11b0698015376a20b63602354e5cd3441306c1a7
  | 6, 8, 9 => 0x54dda883d96c6cc00b7bb5106f0d02d8015372a209836063002a6ed44130701a60059588b54411434c00a9bb5107b0d02d8015376b11107b37b001dac5441bc340b6005d2a6ed4416c6cc00b1d4dfec45a93180153a7bb51a3605b002a6f7441bc160560054e2288261146cc00a9cd9da882d8d9801264416c6c0b02b002aeed44130721a6
  | 6, 8, 10 => 0x561da88260d834c00a9c99da5b1b0698015f76a2098360d3001da8837878340b60054d9ac45aa5c6cc00b2bdd104c1b06980153933b5886f0d3002a70779220980b60058a22ed440d834c00a9bdd404c1b0698017476a2098450d354e54c45aa20983670054e22ed490d834c007ba4898360d0158015388af910360d3002e926769306c1a6
  | 6, 8, 11 => 0x54ddaa04b9306cc00b13b58888261158015376a3098360d3001daa8260d8340c60054de4d3260d834c00c0d4e2288260d980153792a0981a05b001daa8440d8340c600605da883782c0ac00a9bddda8d260d9801537fb4c983605b002a70769a20981a60054de4a84406816c00a9bb5105b228698015b76a209836113002a6ed441306c216
  | 6, 8, 12 => 0x595da8d260d816d5383b356a8826069c01537baa0983602b002a74f7fbb51036600602a6ed4416c98c00a9c9de44c1b069801537baa1103602b002a6f844130340b6b2bb5a688260d834e000054dda88378314015376a20b2360d3002a711469306c1a60054df0882606818c00b2bb52e88260d9800ed469bc340b02b002a7407696c6c0b6
  | 6, 8, 13 => 0x54deed3260680ac00a9d01da6f260698016076a2098360d3002d2d326068160560054e80ed441bc34c000054e98ed440d94018ba9bb5104c1b3002deed541306c1a6003b5a6a00d02c0ac00b7bb550881b069800ed441306c230d3002a6c45aab0983660054ddaa9260d816c00a9bb51a4c228d980153622d49845133002c75376a20980c6
  | 6, 8, 14 => 0x54e4ca80d02c0ac00a9bb5506f0d02d8015394220983602b002cced62220b636600002a7077fa2098a00b1395104c1b069800f7441306c2202b002a73f769306c0b6005d1a688260d834d6f76b19104c1b069c01537fb3588b51b3003015393220981a60054dca92260d834c00a9bb590b5440318016599ad510360d3002d35376aa06c1a6
  | 6, 8, 15 => 0xa9bfda6b5441306ce007ba2098360d031801657fbb5104c1b3002cb5376aa06c1a60054e2488260d834c00a9bfddaa0260d98015376a20de3c02b0000153a4bb5101a5005e988b5260d834c00a9cd1da88378698013276a2098360d3003035376a34983660054e66ed441bc34c00b2b4d101a05815800ed6a1306c1a05b002a6ed699bc6c1a6
  | 6, 9, 0 => 0x54ddac45016c6cc00b1d4dda92260698015379220de4c0d3001da882d914160560054d88b5260d860c00a9c55da882d8d980153863fdda88263000016276a20de1a500499da5b1b02c0ac00a9c45da88228d9aa6ed622f9106f0d380280ed261186c1a6003b58cb5378680ac000054dda92378694015376b11107b1b35d1dabe441306c1a7
  | 6, 9, 1 => 0x5d1dab5441bc34c00a9c459ab51b069801537d22098360d3001daae260681605600595dac45a91434c00a9bb5444c1b06980153a93b510360d3001daae44068160560054e08882602c0ac00b1d4dda882406980163b13b5104c0d3002caed62220b63660054dda882d8e46cc00a9bdd105b05815800ed5b220de1a05b002a6f24922098366
  | 6, 9, 2 => 0x54e0eed6993034c00b7bb52e88260d98015383bb5a6880d3002a6ed441ccde1a60054df0c4441306cc00bc3b5104c1b0698015376a20de5b02b002a6ed451306c1a60054dda882603c16d747fad5104c1b015c015376b81104c0d3002a71776a2016056b7c1d88882606816f7483ad5104c1b069c0153699304c0b02b002a6ed62220f65b6
  | 6, 9, 3 => 0x54e62be440d834c00a9bb5a0c43786980169a9bb52e4c1b354ddad35aa5c9836700601da88378680ac00a9b91104c0d02d800e5441bc340b02b002a71176a346c1a6003c9104c230d834c00b13b56a882d8d9801537ba20de1a05b5bddad3441306c1a7a9c6d88b5260d834e00b2b4188b51b06980181a9c45da881b300300c45aa5c98366
  | 6, 9, 4 => 0x54dda883791c34c00a9b95104c228d98015376a20de1a01b002a711540d8340560054dda97441bc16c00a9c99106f0d0158018e76a20b63605b5d1d0b5441306c1a7003b51a4c1b07816d19622d5104c1b069c017376a2098360d3002a740769306c1a60054dda9b260d834c00c03b5244c1b0158015376a20f6450d3000015376a20b60c5
  | 6, 9, 5 => 0x54d9abe440d834c007ba2098460d0158016599bb56a360d3002a6ed4412c6c1a6005a5dad30d02c0ac000059588b54b8d94016576aa06c0b02b002a6f87ba20981a600595e4c45a8d816c00a9bb56e882d8d9acb11622d510360d3801da882d9186c056003b588b53791834c00a9c99244c1b015801537fbc9104c05b002a6ff622d4980c6
  | 6, 9, 6 => 0x2a7264416c6ca000054dda88379154016f7fbb5104c1b3001dac44416c6c0c600631daa0260680ac00a9ca1da4c1b015801537baa098360d3002c75388a20981a60054deea8440d834c00ba3b5a64c1b069ae8ed5aa5c983602b800018076a20b636500602a7267693034c00b2cd1dab51b0698015383bb5105b05b002e8ed69a206c1a6
  | 6, 9, 7 => 0x54ddaa84ba206cc00a9b951a4c1b069aa6ed69a2098360a3802c75376a20984560054de488260d834c00ad3b5104c1b06980181a9b95104c1b3003135376a20981a60054e78ed441306cc00b2bb5a61a05815800ed441bc8c360d3002a6ed5ca20980c60054dda882a02c0ac00a9c55dac4440d9801807fb116a4c1b3002a6ed69b10de1a6
  | 6, 9, 8 => 0x54ddac85aa208ac00a9bc9da92260d9800ed50130340c02b002a6ed4416c6c0560054ddac45a9bc34c00a9c99fe4c0581580153793b5106f0d3002deed62220b63660054dfeed441bc16c00a9bb558882d8d98015376b21104c063002a6ed441306c206a9bb5a6a8260d834e00b154e80ed260d980153622d4c6360d3002a6ed5425c98366
  | 6, 9, 9 => 0xba41d88b54413034e00c0d8ea6ed4413180180a9bc9104c05b002a6f2622f0980b60054dda88378680ec00a9bdd104c0d01580000a9bb51a6f0d2802a73188a206c1a60054dda88378f034c00ba3b5105b1b02d80000b2bfd88b51b28000181a9bb5106f5003b5404c0d02c0ac00a9b8d104c0d015800ed441307a360d3002a728441306c1a6
  | 6, 9, 10 => 0x58ea6ed4693034d5376b6d104c1b069c00ed63220de1a02b00300ed441306c0c6
  | 7, 0, 0 => 0x54ddac55a9306c1a70054d88b54416c983670054d88b544130340c70054dda88260d8160570054ddac85aa206c1a70054ddacb5a930160570054dda88260d8180570054ddacb5aa20160570054e22ed622206c1a70054dda88260f0160570058ea6ed441306c1a70054ddad3260d8340b7a9bb58cb5441306c1a80054ddad3440d8340b700002a6ed441bc6c1a600632a6ed441306c057
  | 7, 0, 1 => 0x54e4c8826068160570054dda8837930340b70054dda88260d8340670054dcac4441306c1a70054ddab5469306c0b7005a6a6ed441306c1a7a9bb5a6b5441306c1a80054ddab54ba20983670054d88b54b9306c1a70054dda88260d83c0570060188b5441306c1a7a9c1d88b544130340b80054dda882d9301605700002a70776a20981a60054ddacd622d46c1a70054deeb5441306c1a7
  | 7, 0, 2 => 0x632a6ed441306c1a70054e9eed440d8160570054ddaa8441306c1a70054dfeed5aa20983670054dfec45a9306c1a7003b5104c230d8340b70058ea6ed62220981a700002a6ed4416c6c1a600002a6ed62220de1a6ba3b56a88260d83405800002e8ed441306c1a60054ddabc441301605700002cac45aa206c1a600596a6ed441306c1a700589da88260d8340570054dda92260d834057
  | 7, 0, 3 => 0x54dda88260d8340c700601dac45aa206c1a70054e62ed621306c1a70054ddacb4413016057003156a88260d8340b70054e2288260d8340570054e62ed622206c1a70054dda88260d8341670054dda88260f0340b70054deeed441306c0570054ddab9441306c1a70054ddac45a96c983670054ddac45aa20b63670054de4ed44130340b70054ddac45a930340c70054ddac45aa20340c7
  | 7, 0, 4 => 0x54dda88260d83c1a700001da882d8d8160560054e4ced2606816057005bea6ed441306c1a70055ea6ed441306c1a70054ddacd622206c1a70054ddac5441306c1a70054dda88260d8481a70054d88b5441308a1a70054dda88261146c05700595da88260d8160570054e4cc45aa206c1a70054dda88260d8340b70054ddaa0260d8160570054ddac8441306c1a700601dac45a9306c1a7
  | 7, 0, 5 => 0x54ddac444130340c7003b58ab5260d8340b700003015376a20981a60054e9eed440d8340b70055dda88260d8160570054e22ed440d834057a9bb588b5491306c1a80054da68826068160570063aa6ed44130340b70054e66b5441306c1a7003b51052260d8340570058aa6ed441306c0b70054dda8d441306c0b70054dda8d260d83405700606a6ed441306c05700002caed622d46c1a6
  | 7, 0, 6 => 0x595da88260d8340b70054e4cc4441306c1a70054ddaa0260d8340b70054da0c45a9306c1a7003b5244c1b0681605700601dac4441306c1a70054deeed441306c1a70054ddab6441306c1a70054dda88260d8441a7a9bb588b7441306c1a80054ddac45a9308a1a70054ddac45aa208a1a70054ddac44416c983670054dda88260e4160570054e4ced622d46c1a7003b5104c1b07816057
  | 7, 0, 7 => 0x2a6ed441bc3405600606a6ed441306c1a70054e68ed5a9306c1a70054e66ed5a9306c1a70054e68ed5aa206c1a7a9bb588b5441308a3680054e66ed5aa206c1a700002a6c45aa5c983660054ddaa8260d8160570054ddaa8440d8160570054de4c45a9306c0b7a9c4588b5441306c1a80054dda88260d8341370054e80ed5a9306c1a70054dca88260d8340570054dda88261146c1a7
  | 7, 0, 8 => 0x54dee88260d816057003b56aa02606816057003b5104c228d81605700002a6ff622d498366003196a88260d8340570054ddab54416c6c057a9bb588b5469306c1a8003b5104c1b068180b700000015376a20b636500445104c1b068160570054de4b5441306c1a7003b5104c1b088160570058ea6ed44130340570054ddad3260681605700002a6ed491306c0560054ddad34406816057
  | 7, 0, 9 => 0x3b5104c23068160570054ddac45ca20160570054e80ed441306c1a7003116a88261186c1a700002a6ed441306c0c6003b51a4c1b0681605700605da88260d8160570054ddac4441308a1a70054d88b5441bc981a7003b5104c1b078340b70054e4ced621306c1a70054ddab5441bc6c1a70054ddad0622d46c1a7005bdda88260d8340b7003b58a88260d8340b70054deeb54413034057
  | 7, 0, 10 => 0x54d88b5441306c1a700002c4ed441306c1a6a9bb588be441306c1a8003b58cb5260d83405700002a6ed491306c1a60054d88c15a9306c1a700632a6ed44130340570054dda88260f06c05700445da881b068160570054e68ed441306c1a70054e66ed441306c1a70054da6c4441306c1a70054ddaa8260d8340b70054ddaa8440d8340b70054de4c4441306c0b70054e0eed5aa20981a7
  | 7, 0, 11 => 0x54dda88379306c1a70054ddad0621306c1a700601da88260d83405700395104c1b068160570054dee88260d8340b7a9bfd88b5441306c058003b540882606816057a9c1d88b5441306c1a80054ddab54416c6c1a70054dda882d9306c0570054ddac45a9bc981a70054ddac45aa20de1a70054dda8826068160570054dda882606818057005d1dab5441306c1a7003b56c88260d8340b7
  | 7, 0, 12 => 0xa9bb588b54b9306c0580054ddad3622206c1a70058dda882606816057b7bb58888260d8340580058aa6ed441301605700002a711441306c1a600001da883786816056a9ba188b5441306c1a8003b588b5261186c1a7a9bb5a688260d8340b80054dda882611c6c1a70058aa6c45aa2098367003b588b5441186c1a70054dda88260d8340370054dda97441306c0b70054e4c88260d834057
  | 7, 0, 13 => 0x54dda88260d8340770054d88c1441306c1a700002a6ed469306c1a60054dda88260f06c1a700003035376a20983660054e9eed44068160570054ddac45a9306c1a70054ddac45aa206c1a70054de4ed441306c1a70054dfeed441306c0b7003b56a882d8d8160570054e9ec45aa206c1a7a9bb58ab5441306c1a80054ddac460ad46c1a70054ddad3621306c1a700002a6ed441308a366
  | 7, 0, 14 => 0x58aa6ed622d49836700595da8826068160570058aa6ed622d5103670054ddac4441bc981a70054e4ced260d8340570054ddaa026068160570054dda88260d8341270059588b5441306c1a70054deeed4413034057005a5da8826068160570054dda8826088340570054dda88279306c0b70054ddacb5a9306c1a70054ddacb5aa206c1a7003b58c88260d8340570054ddac44416c6c0b7
  | 7, 0, 15 => 0x3116a88260d8340c70054de488260d8160570063aa6ed441306c1a70054ddabc441306c1a70054e9eed622d46c1a70054dda88260d8501a70054dda882609816057a9bb588b54416c98368003b58888261186c1a700602a6ed5aa20981a700002a71176a206c1a60054e80ed260d816057a9bfd88b5441306c1a8003116e88260d8340570054dda882d9306c1a70054dda882611434057
  | 7, 1, 0 => 0x54dda88378d8160570054dda88260d834047005a6a6c45a9306c1a70055dda88260681605700595dac45a9306c1a700595dac45aa206c1a70054ddac45aa806c1a70054ddac4441306c1a7003b5105b260d816057005bd88b5441306c1a700002a6e5441306c1a60054ddac45a9bc160570054ddac460a206c1a7a9c9988b5441306c1a8a9bb588b54b9306c1a80054da688260d834057
  | 7, 1, 1 => 0x54e0eed44130160570054d88b5541306c1a70054e80ed260d8340b70054d88b5542206c1a70058aa6ed622209836700002a6ed5aa20b6366005d2a6ed441306c1a7003b588b7260d83405700596a6c45aa206c1a70054e6ced441306c1a700499104c1b068160570054ddacb441306c1a700002c75376a20981a60054ddab5491306c0570054ddab5441bc3405700000015376a20de1a5
  | 7, 1, 2 => 0x54ddac4441bc16057005a6a6ed622d46c1a70059588b5440d8160570054de488260d8340b70054ddab5441306c0c7005bddac45a9306c1a7005bddac45aa206c1a70054e9eed622206c1a70054deec45a9306c0570054ddad3260d8340570054ddaa82606816057003b588b5260d8340c70054ddad3440d8340570054ddaa844068160570054de4c45a930340b7003b588b5440d8340c7
  | 7, 1, 3 => 0x54ddab5491306c1a70054dda92441306c0570054dda8837930340570054dda88378d8340b70054d88b5469306c0b700595dac4441306c1a70054d88b54ba20983670054dda88260e46c1a70054dee8826068160570054ddac4501306c1a7003b5104c228681605700596a6ed622d46c1a700499da4c1b06816057a9c1d88b544130340580054dda882d8d8160570054ddac45a9bc340b7
  | 7, 1, 4 => 0x54deec4441306c05700002a726441306c1a6003b58888260d8340c700595dac45a8d8160570054de4c444130340b70054dfeed44130160570000300ed441306c1a60054e0eed44130340b70054dfec45aa20983670034d104c1b068160570054ddab7441306c1a7003b5104c230d83405700002a6ed4416c9836600639da88260d8340b700002a6ed44130340c600589dab5441306c1a7
  | 7, 1, 5 => 0x54ddac45e220160570054ddab3441306c1a70054ddabe5aa206c1a70054dda882d8d8340b70054ddac4441bc340b7005d1da88260d8340b70054ddab5441308a3670054ddac45aa5c983670059588b5440d8340b70054ddac45aa5d103670054dda88260d8340570054e22b5441306c1a7005bddac4441306c1a7003b56a8837868160570054ddac44416c160570054deec45a9306c1a7
  | 7, 1, 6 => 0x2a726769306c1a60054dda88260d8340870054dda8826038160570054ddac4541306c1a70054ddac4542206c1a70054dfeed622d498367003b5a64c1b068160570054dda92441306c1a70054dfeed622d510367003b5a6881b068160570058aa6ed441306c0570054ddab5469306c1a700606a6ed5aa20983670054dda88260d85e1a700602a6ed44130160570054ddac45e13016057
  | 7, 1, 7 => 0x54ddac44ba20983670054ddaa0260d8340570054dda8827930340b70054e62b5441306c1a700002a6f2441306c0b6003b5106f26068160570054deec4441306c1a70054d88b6441306c1a7003b5104c1c8d8340b700595dac45a8d8340b70054e22ed5aa206c1a70054e9eed440d83405700002a6ed441308a1a6a9bb588b5441bc981a80054ddac45ca206c1a70054ddac2441306c1a7
  | 7, 1, 8 => 0x54dda8d441306c1a700631da88260d8340570056ea6ed441306c0570054e68c45a9306c1a700602a6ed44130340b70054e68c45aa206c1a70054e80ed2606816057a9bb588b5441306c1a80054ddabe441306c1a70054d9ab5441306c1a70054dcab5441306c1a70054e80c45a9306c1a70054ddac4469306c0b7a9bb5a6c4441306c1a800002a6d3441306c1a600595da88260d834057
  | 7, 1, 9 => 0x2a6ed69a206c1a60054dda88260d834097005bdda88260d8340570054e22ed441306c1a70055dda88260d8340570054ddac45b1306c1a7003b5104c1b06816057003b5104c1b068180570054de4882606816057ba54ddab5441306c1a8003b5104c1e068160570058ea6ed5aa20981a70054dda88291306c0570054dfeed62220983670058aa6ed441306c1a700002a6ed5aa20de1a6
  | 7, 1, 10 => 0x53dda881b068160570054e68c4441306c1a7b2bb588b5441306c1a80054ddaa8260d8340570054ddaa8440d8340570054de4c45a9306c1a70054dfec45a9306c0b70054e0ec45aa20981a700002a6ed4416c6c0b60054ddacd5a9306c1a70054dda92260d8160570054dda8837868160570054e80ed622d46c1a700002a6ed699306c1a60054dda88260e4340570054d88b54b9306c0b7
  | 7, 1, 11 => 0x3b5404c1b068160570059588b544068160570054ddab544130340c70054ddac45a9bc6c1a70054dda88260d8180b7005d188b5441306c1a70054e2288260d8160570054deec45a93034057003116c88260d8340b7005a588b52606816057003b5104c1b088340570054dda88291306c1a7003b588b5500681605700002a6ed441bc981a60056ea6ed441306c1a70054dda88260d84c1a7
  | 7, 1, 12 => 0x56dda88260d8160570054e80ed621306c1a70054dda8d260d8160570054d88b526098160570054dda88260d8340a7a9bb5a688260d8340580054e4cb5441306c1a70054dda97441306c05700601dab5441306c1a70054e62ed441306c1a70054dda882d868160570054dda88260d8340d70055ea6ed441306c0b70054dee88260d8340570054ddab54416c9836700001da88261186c1a6
  | 7, 1, 13 => 0x3b588b6260d8340b7005a5dac45a868160570054de4c4441306c1a70054dfeed441306c0570054e0eed441306c1a7ba3b56a88260d8340b80054dda88260d83402700002a6ed441306c1a600589da88260d8340b7b7bb588b5441306c1a80054e0eed622d4981a70054dda92260d8340b70054e0eed622d5101a70054ddacd441306c1a7005eea6ed441306c1a70054ddae5441306c1a7
  | 7, 1, 14 => 0x54dda88261146c0b70054d8cb5441306c1a70054ddac4441bc6c1a70054e2288260d8340b7a9bb588b5541306c1a80054deec444130340570054dda88260d8440b7003b5104c1c86816057003b588a026068160570054ddae8441306c1a700002c55376a209836600595dac45a868160570054ddac44416c6c057005d1dac45a9306c1a7005d1dac45aa206c1a70054e22ed440d816057
  | 7, 1, 15 => 0x54e0eed62220981a70058ea6ed44130160570056dda88260d8340b7a9bdd88b5441306c1a80054dda8d260d8340b700002a6ed441bc1605600606a6ed441306c0b7003b5504c1b068160570054dda97441306c1a7003b550881b068160570054da0b5441306c1a700602a6c45aa20981a700002a74f76a206c1a60054dca88260d8160570054ddab5441308a1a70054e4ced5a9306c1a7
  | 7, 2, 0 => 0xa9bfddac45aa20983680054dda88279306c1a70054e6cc4441306c1a70054d88b5491306c0570054ddac44416c6c1a70054ddac65a9306c1a7005d1dac4441306c1a70054e22ed440d8340b7003dd104c1b068160570054dfeed441306c1a70054ddac85aa20160570054da6b5441306c1a7a9bb588b54ba209836800002caed441306c1a600002a6ed501306c1a60054de4b5441306c0b7
  | 7, 2, 1 => 0x54dda88260d8541a70054dfec45a9301605700002deed441306c1a600602a6ed441306c1a70054ddac45e1306c1a700002a6ed4416c160560054ddac45e2206c1a70054dca88260d8340b70054e80ed260d83405700002a6f7441306c0560054e4ced441306c1a700001da88260d8340c600002a6f244130340b60054ddad05aa206c1a700602a6ed622d4981a700602a6ed622d5101a7
  | 7, 2, 2 => 0x54ddac45a9bc340570054ddac844130160570054dda8829130340570054de488260d8340570054ddab944130160570054d88b5441306c0c70054dda88260d8340070058ea6ed44130340b70054dda88260d8340e7003b588882d8d816057b7d4ddac4441306c1a8003b5104c1e0d83405700002a6ed441bc340b60056ea6ed44130340570054ddad35a9306c1a70054ddad35aa206c1a7
  | 7, 2, 3 => 0x54dda92260681605700602a6ed62220981a70058988b5441306c1a70054d88b5491306c1a70054ddab5441bc981a70054e4c88260d8160570054ddac6441306c1a70054dda8826078160570054dda88378d8340570054d88b5260d85e1a700601da88260d81605700002a6ed541306c1a600002a6ed542206c1a60054e6ced621306c1a70054ddab54416c6c0b70054e6ced622206c1a7
  | 7, 2, 4 => 0xa9bb59ab5441306c1a80054dda883e9306c1a70054ddac15a9306c1a700002a6ed469306c0b60054ddad3441306c1a700002a6ed4ba20983660054de4ed441306c0b70054ddac45a9306c0c70054ddac45aa206c0c70054e0eed441303405700002a6f7441306c1a6a9bb588b6441306c1a8003b56a88261186c1a70054d88b7441306c1a700589da8826068160570054ddad0441306c1a7
  | 7, 2, 5 => 0x589dac45aa206c1a700002a6ff76a20983660054dda882d9306c0b70054d88be5aa206c1a70054ddac4491306c0570054dda882d8d8340570054e4ced260d8160570054ddac4441bc340570054dda8826068180b70054e22882606816057005d1da88260d8340570054d88b5441308a3670054ddab5441306c1a7003b5104f260d8340b70059588b5440d8340570054dda882608816057
  | 7, 2, 6 => 0x56dda8826068160570054dda8d260681605700606a6ed44130160570058aa6ed5aa20983670054ddac45b9306c1a70054e4c88260d8340b700002a6ed62220b63660054dda8826078340b70054d88b5469306c1a700601da88260d8340b700606a6c45aa209836700501da4c1b068160570055ea6ed44130340b7a9bc988b5441306c1a800589dac45a9306c1a7a9bfd88b5441306c0b8
  | 7, 2, 7 => 0x3b5106f1b068160570054ddab5441bc160570054ddac1441306c1a70054e22ed44068160570054ddac45a9308a3670054ddac45aa208a36700595dac45a8d8340570054ddac4441306c0c70054e22c45a9306c1a70054e9eed5aa206c1a7003b588b53786816057a9bb588b54b9306c0b80054da688260d816057003c9104c1b06816057b7bb58888260d8340b80063aa6ed441306c0b7
  | 7, 2, 8 => 0xba3b588b5441306c1a800602a6ed44130340570054dca8826068160570054dda88260d834017003b56e88260d83405700589dac4441306c1a70054dda8826114340b70054ddac4491306c1a70054d88be441306c1a70054e4ced260d8340b700606a6ed622d49836700606a6ed622d51036700595dab5441306c1a70054ddab5501306c1a7a9c1ddac45aa20981a80054ddac45f2d46c1a7
  | 7, 2, 9 => 0x54e9eed441306c1a70054e22c4441306c1a70054e62c45aa206c1a70054ddab54416c16057003b58888378681605700002a740769306c1a60054deeb5441306c0570054da688260d8340b7003b56a88260d8340c70054dda88261186c1a70054de4b544130340b70054e22ed622d46c1a70058ea6c45aa20981a70054ddad3260d8160570054ddad3440d8160570054d88b5260d84c1a7
  | 7, 2, 10 => 0x2a6f2441306c1a60054ddac45f1306c1a70054ddab5441bc340b70054d9ac45aa206c1a70054dda883793016057005eea6c45a9306c1a70054d8ab5441306c1a70054dcac45a9306c1a7005eea6c45aa206c1a70054dcac45aa206c1a70054ddac4441308a3670054d88b54b9306c0570054dda88260e46c0b7005bddab5441306c1a70054e62c45a9306c1a7003b5105b1b06816057
  | 7, 2, 11 => 0x54ddab5541306c1a70054ddab5542206c1a700002a6f744130340560058ea6ed622d4981a70054dfec45a9306c05700001daa026068160560058ea6ed622d5101a7003b5104c230d81605700002a6ed4416c6c05600002a6ed622d4de1a60054ddac4469306c1a700606a6ed62220983670054ddaa0441306c1a7
  | 8, 0, 0 => 0x2a6ed622d498360d3800015376b116a881b069c015376ad5104c1b0681700076b11104c1b0681605800002a6ed44130340b02b8000153622d5104c1b069c015376ad5104c1b02c0b00076b116a4c1b06816058003b588b5440d8340b02c002a6ed6222098360d016000c45aa2098360d02c0b000a9bb588b5260d8340580054ddac45aa206c1a02c000015376a2098360d02dc0153622d5104c1b0680b0000054dda88260d816057
  | 8, 0, 1 => 0x3b56a88260d8340b02c002a6ed622d498360d02e0015376b116a881b06817000a9bb58888260d8160580054ddab5441306c1a02c002a6c45aa2098360d02e000000054dda88260d834c00a9bb588b5260d8160580054ddac45aa206c0b02c002a6c45aa209836058160000076a2098360d02c0ae00a9bb588b5441306c1a800002a6ed441306c1a02b802a6ed5aa20981a058162a6ed622d5104c1b0680b2000054ddac4441306c1a7
  | 8, 0, 2 => 0xa9bb588b5441306c1a05c802a6ed62220981a058160015376a2098360d02c0b000a9bb588b526068160580054ddac45aa20340b02c000015376ad5104c1b069c0153622d5104c0d02c0b000a9bb58888260d8340b8
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfff000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000
  | 0, 1 => 0xfff000000000000ffffffffffff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000ffffffffffff000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000
  | 0, 2 => 0xfff000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffff000000000000fffffffffffffff000000000000
  | 0, 3 => 0xffffff000000000000000000000000000000000ffffff000000000000ffffffffffff000000000ffffff000000000000fff000000000000000000ffffff000000000000000000000fff000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000ffffff000000000000000000000000
  | 0, 4 => 0xffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000ffffffffffffffffff000000000000000000000fffffffff000000000000000000000000000000ffffff000000000fff000000000000
  | 0, 5 => 0xfff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000
  | 0, 6 => 0xfff000000000000000000000000000000000000fff000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000fff000000ffffffffffffffffffffffff000000fff000000000000000000000000000000000000fffffffffffffff000fffffffff000fff000000ffffffffffff000fffffffff000ffffff000000fffffffff000000000000000000000000
  | 0, 7 => 0xfff000fff000000000000000000000000000000fff000000000000000000000000000000000000fff000000ffffffffffffffffffffffff000000fff000000ffffffffffff000000000000000000fff000000fff000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000ffffffffffff000000fff000000000000000000fff000000000
  | 0, 8 => 0xfffffffffffffffffffffffffffffffff000000fffffffff000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000
  | 0, 9 => 0xffffffffffff000000000000000000000000000fff000000000000000000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000
  | 0, 10 => 0xfff000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000ffffffffffff000000000000000000000000000fff000000000000000000000000000000000000000000000fff000000000000
  | 0, 11 => 0xffffff000000000fff000000000000000000000ffffff000000000000ffffffffffff000000000ffffff000000000000fff000000000000000000ffffff000000000000000000000fff000000000ffffff000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000000fff000000000000000000000000
  | 0, 12 => 0xffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000ffffffffffffffffff000000000000000000000fffffffff000000000000000000000
  | 0, 13 => 0xfff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000fffffffff000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000
  | 0, 14 => 0xfff000000000000000000000000000000000000fff000000000000000000000000000000000000fff000fff000000000000000000000000000000fff000000ffffffffffffffffffffffff000000fff000000ffffffffffff000000000000000000fff000000fff000000000000000000000000000fff000000000000000000ffffffffffff000000fff000000000000000000fff000000000
  | 0, 15 => 0xfff000000000000ffffffffffff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000fffffffff000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000fff000000000000000000000000000000
  | 1, 0 => 0xfff000000000fff000000000000000000000000fff000000000000000000000fff000000000ffffff000000000000000000000000000000000000fffffffffffffffffffffffffff000000000000fffffffffffffff000000000fff000000000000fffffffffffffff000000000000000000000000fff000000000fffffffffffffff000000000000fff000000000fff000000000fff
  | 1, 1 => 0xfff000000ffffff000000000fff000000000000fff000000000fff000000000fff000000000000fff000000000fffffffffffffff000000000000fff000000000ffffff000000fff000000000000fff000000000fff000fff000fff000000000000fff000000000fff000000ffffff000000000000fff000000000fff000000000fff000000000000fff000000000fff000000000fff
  | 1, 2 => 0xffffff000000000fff000000000fff000000000ffffff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000000fffffffffffffffffffffffffff000000000000fffffffffffffff000000000fff000000000000ffffff000000fff000000000fff000000000000fff000fff000fff000000000fff
  | 1, 3 => 0xfff000fff000000000000000000000000000000fff000000000000000000000000000000000000fff000fff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000ffffffffffffffffff000000000fff000000000ffffff000000000fffffffffffffff
  | 1, 4 => 0xfff000000000fff000000000fff000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffff000000000fff000000000fff000000fff000fffffffffffffffffffffffffff000000fff000fffffffffffffff000000000fff000000fff000fff000000000fffffffffffffff000000fff000fff000000000fff000000000fff
  | 1, 5 => 0xfff000fff000000000fffffffffffffff000000fff000fff000000000fff000000000fff000000fff000000000000000000000000000000000000000ffffff000000000fff000000000fff000000000000fffffffffffffffffffffffffff000000000000fffffffffffffff000000000fff000000000000fff000000000fffffffffffffff000000000000fff000000000fff000000000fff
  | 1, 6 => 0xfff000000000ffffffffffff000000fff000000fff000000000000000fff000ffffffffffff000fff000000000000000fff000000000fff000000fff000ffffff000000000000000000000000000fff000000000000000000000000000000000000000fffffffff000000000fff000000000fff000000fff000fffffffffffffffffffffffffff000000fff000fffffffffffffff000000000fff
  | 1, 7 => 0xfff000ffffff000000fff000000000fff000000fff000000000000000fff000000000fff000000ffffffffffffffffffffffffffffffffffff000ffffff000000000000fff000000000fff000000ffffff000000000000000000000000000000000fff000000000000000fff000000000fff000000fff000ffffff000000fff000000000fff000000fff000000000ffffffffffffffffffffffff
  | 1, 8 => 0xfff000000000000fffffffffffffffffffffffffff000000000000ffffffffffff000fff000000fff000000000000000fff000000fffffffffffffff000000000000000fff000000000fff000000fff000000ffffff000000000000000000000000fff000000000000000000000000000000000000000fff000000fff000000ffffff000000ffffff000ffffff000000000000fff000000000fff000
  | 1, 9 => 0xfff000fff000000000fff000000000fff000000fff000000ffffff000fff000000000fff000000fff000000000000000fff000000000fff000000fff000ffffffffffffffffffffffffffffffffffff000fff000000000fff000000000fff000000fff000fff000000000000000000000000000000fff000000000000000fff000000000fff000000fff000000ffffff000fff000000000fff000000
  | 1, 10 => 0xffffff000ffffff000ffffff000000ffffff000ffffff000000000ffffffffffffffffffffffffffffff000000000ffffffffffff000ffffff000ffffff000000000000ffffff000ffffffffffffffffff000000000000ffffff000000ffffff000ffffff000000000000ffffff000000ffffff000ffffff000000000000000000000000000000000fff000000000fff000fff000fff000fff000fff
  | 1, 11 => 0xffffff000000fff000fffffffff000fffffffffffffff000000000000fffffffff000fffffffffffffff000000fff000fffffffff000ffffffffffffffffff000000000ffffff000000ffffff000ffffff000000000000ffffff000000ffffff000fffffffff000000000ffffff000000ffffff000fffffffff000000000000000000000000000000ffffff000000000000ffffff000000ffffff000
  | 1, 12 => 0xffffff000000fffffffffffffff000fffffffffffffff000000fff000fffffffffffffffffffffffffff000000fff000fffffffff000fffffffffffffff000000fff000fffffffff000000000000ffffff000000fff000000000000000fffffffffffffff000000fff000000000000000000000000ffffff000000000000fffffffff000fffffffffffffff000000fff000fffffffff000fffffffff
  | 1, 13 => 0xffffff000fff000000000fff000000fff000000ffffff000fff000000000fff000000000000000ffffff000fff000000000fff000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000fff000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 14 => 0xffffff000fffffffffffffff000000000000000ffffff000ffffff000000fff000000000000000ffffff000fff000fff000fff000000000000000ffffff000fff000000ffffff000000000000000ffffff000fff000000000fff000000000000000ffffff000fff000000000ffffffffffff000000ffffff000fff000000000ffffff000000000000ffffff000fff000000000fff000fff000
  | 1, 15 => 0xffffffffffff000000000fff000000000000000ffffff000fff000000000fff000000000000000fffffffffffffffffffffffffffffffff000000ffffffffffffffffffffffff000000000000000ffffffffffff000000000ffffffffffff000000ffffffffffff000000000fff000000000000000ffffff000fff000000000fff000000000000000ffffff000ffffffffffffffffffffffff
  | 2, 0 => 0xffffff000fff000000000fff000000000000000fff000000000000000000000000000000000000fff000000000000000000000000000000000000ffffff000fff000000000fff000000000000000ffffff000fff000000000fff000000000000000fffffffffffffffffffffffffffffffff000000ffffffffffffffffffffffff000000000000000ffffffffffff000000000ffffffffffff
  | 2, 1 => 0xffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000fff000000000000000ffffff000fff000000000fff000000000000000ffffff000ffffffffffffffffffffffff000000ffffff000fffffffffffffff000000000000000ffffff000fff000000000ffffffffffff
  | 2, 2 => 0xffffff000fff000000000fff000000000000000fff000000000000000000000000000000000000ffffffffffff000000000fff000000000000000ffffff000ffffffffffffffffffffffff000000ffffff000fffffffffffffff000000000000000ffffff000fff000000000ffffffffffff000000ffffff000fff000000000fff000000000000000ffffff000fff000000000fff000000000
  | 2, 3 => 0xffffffffffff000000000fff000000000000000ffffff000fff000000000fff000000000000000000ffffff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000000fff000000000fff000000000fff000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000fff000000000
  | 2, 4 => 0xffffffffffff000000fffffffffffffff000000ffffffffffff000000ffffff000000fff000000fffffffffffffffffffffffffffffffff000000ffffffffffffffffffffffff000000fff000000ffffffffffffffffffffffff000000000000000ffffffffffff000000fffffffffffffff000000ffffffffffff000000ffffff000000fff000000ffffffffffff000000000ffffffffffff
  | 2, 5 => 0xffffffffffff000000ffffff000000fff000000ffffffffffff000000ffffff000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000ffffff000000fff000000ffffffffffff000000ffffff000000fff000000fffffffffffffffffffffffffffffffff000000ffffffffffffffffffffffff000000fff
  | 2, 6 => 0xffffff000fff000fffffffff000fffffffff000fff000fffffffffffffff000fffffffff000ffffff000000000000000000000000000000000000fff000ffffff000ffffff000000ffffff000000000fffffffffffffff000fffffffff000ffffff000fff000000000000000000000000000000000000fffffffff000fff000fff000fff000fff000000000ffffffffffff000000ffffff000000fff
  | 2, 7 => 0xffffffffffff000fffffffff000000000000000ffffffffffff000000000000000fffffffff000ffffffffffff000000000000000000000000000fffffffff000000fffffffff000fffffffff000ffffff000fff000fffffffff000fffffffff000ffffff000fff000000000000000000000000000ffffffffffff000fffffffff000fffffffff000fffffffff000000fffffffff000fffffffff000
  | 2, 8 => 0xffffff000000000000000000000000000000000ffffffffffff000fffffffff000fffffffff000ffffffffffff000fffffffff000000000000000ffffffffffff000000000000000fffffffff000ffffffffffff000000000000000000000000000ffffffffffff000fffffffffffffffffffff000ffffffffffff000fffffffff000ffffffffffffffffffffffff000fffffffff000fffffffff000
  | 2, 9 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffff000fffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffff000000000ffffffffffffffffffffffff
  | 2, 10 => 0xffffff000000000000000000000ffffffffffffffffff000000000000000000000000fff000000ffffff000000000000000000000000000fff000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 11 => 0xffffff000000000000000000000000000000000ffffff000000fff000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000ffffffffffffffffffffffffffffff000000000ffffffffffff000000000000ffffff000000000000fff000000000000000000ffffff000000000000000fff000000000000000ffffff000000000000000000000000000000000
  | 2, 12 => 0xffffff000ffffffffffffffffffffffffffffffffffff000ffffff000000000000000000000000ffffff000000000000000000000000000000000ffffff000000000000000000000000000000000ffffff000ffffffffffffffffffffffffffffffffffff000ffffff000000000000000000000000ffffff000fff000000000000000000000000000ffffff000000000000000000000000000000000
  | 2, 13 => 0xffffff000000000000000fff000000000fff000ffffff000000000000000000000000000000000ffffff000ffffff000000000fff000000000fffffffff000000fff000000000fff000000000fffffffff000000000000000000000000000000000ffffff000ffffff000000000fff000000000fffffffff000000fff000000000fff000000000fffffffff000000000000000000000000000000000
  | 2, 14 => 0xffffff000ffffff000fff000000000fff000000ffffff000000000000fff000000000fff000000ffffff000ffffff000fff000000000fff000000ffffff000000000000fff000000000fff000000ffffff000000000000000000000000000000000ffffff000ffffff000000fff000000000fff000ffffff000000000000000fff000000000fff000ffffff000ffffff000000fff000000000fff000
  | 2, 15 => 0xffffffffffffffffff000000000fff000000000ffffffffffff000fff000000000fff000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000fff000000000ffffffffffff000fff000000000fff000000000fffffffff000000000000000000000000000000ffffff000000000000ffffff000000ffffff000ffffff000000000000ffffff000000ffffff000
  | 3, 0 => 0xfffffffff000000000fff000000000fff000000fffffffff000000000000fff000000000fff000fffffffff000000000000fff000000000fff000fffffffff000ffffffffffffffffffffffffffffffffffff000000fffffffffffffffffffffffffffffffff000000000000000000000000000000fffffffff000000fffffffffffffffffffffffffffffffff000000000000000000000000000000
  | 3, 1 => 0xfffffffffffffffffffffffffff000000000000fffffffffffffff000000000000000000000000fffffffffffffff000000000000fffffffffffffffffffffffffff000000000000000000000000ffffffffffff000ffffffffffffffffffffffffffffffffffff000fff000000000fff000000000fffffffff000000000fff000000000fff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2002002002002002002002002002002002002001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001001001001001001001001001001001001
  | 0, 1 => 0x1001001001001001001001001001001001001000000000000000000000000000000000000000004004004004004004004004004004004004004003003003003003003003003003003003003003002002002002002002002002002002002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 2 => 0x1c01c01c01c01c01c01c01c01c01c01c01c01c00000000000000000000000000000000000000001c01c01c01c01c01c01c01c01c01c01c01c01c018018018018018018018018018018018018018010010010010010010010010010010010010010008008008008008008008008008008008008008003003003003003003003003003003003003003002002002002002002002002002002002002002
  | 0, 3 => 0x1e01e01e01e01e01e01e01e01e01e01e01e01e01d01d01d01d01d01d01d01d01d01d01d01d01d01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01d01d01d01d01d01d01d01d01d01d01d01d01d01c01c01c01c01c01c01c01c01c01c01c01c01c018018018018018018018018018018018018018018018018018018018018018018018018018018
  | 0, 4 => 0x5c05c05c05c05c05c05c05c05c05c05c05c05c04004004004004004004004004004004004004003c03c03c03c03c03c03c03c03c03c03c03c03c02002002002002002002002002002002002002001f01f01f01f01f01f01f01f01f01f01f01f01f01e01e01e01e01e01e01e01e01e01e01e01e01e01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c
  | 0, 5 => 0x1e01e01e01e01e01e01e01e01e01e01e01e01e01c01c01c01c01c01c01c01c01c01c01c01c01c019819819819819819819819819819819819819811c11c11c11c11c11c11c11c11c11c11c11c11c10010010010010010010010010010010010010009c09c09c09c09c09c09c09c09c09c09c09c09c080080080080080080080080080080080080080
  | 0, 6 => 0x1e11e11e11e11e11e11e11e11e11e11e11e11e11e01e01e01e01e01e01e01e01e01e01e01e01e01d81d81d81d81d81d81d81d81d81d81d81d81d81c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01771771771771771771771771771771771771770ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef01c01c01c01c01c01c01c01c01c01c01c01c01c
  | 0, 7 => 0x1e01e01e01e01e01e01e01e01e01e01e01e01e01e41e41e41e41e41e41e41e41e41e41e41e41e41e31e31e31e31e31e31e31e31e31e31e31e31e31e21e21e21e21e21e21e21e21e21e21e21e21e21e01e01e01e01e01e01e01e01e01e01e01e01e01e21e21e21e21e21e21e21e21e21e21e21e21e21e11e11e11e11e11e11e11e11e11e11e11e11e11e01e01e01e01e01e01e01e01e01e01e01e01e0
  | 0, 8 => 0x2002002002002002002002002002002002002001ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1e01e01e01e01e01e01e01e01e01e01e01e01e01f81f81f81f81f81f81f81f81f81f81f81f81f81f01f01f01f01f01f01f01f01f01f01f01f01f01e81e81e81e81e81e81e81e81e81e81e81e81e8
  | 0, 9 => 0x22722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722722322322322322322322322322322322322322321f21f21f21f21f21f21f21f21f21f21f21f21f21c21c21c21c21c21c21c21c21c21c21c21c21c207207207207207207207207207207207207207
  | 0, 10 => 0x23f23f23f23f23f23f23f23f23f23f23f23f23f23723723723723723723723723723723723723722f22f22f22f22f22f22f22f22f22f22f22f22f227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227227
  | 0, 11 => 0x23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f22722722722722722722722722722722722722723f23f23f23f23f23f23f23f23f23f23f23f23f
  | 0, 12 => 0x3273273273273273273273273273273273273272bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2a72a72a72a72a72a72a72a72a72a72a72a72a727f27f27f27f27f27f27f27f27f27f27f27f27f26726726726726726726726726726726726726723f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f23f
  | 0, 13 => 0x3e73e73e73e73e73e73e73e73e73e73e73e73e73e33e33e33e33e33e33e33e33e33e33e33e33e33e03e03e03e03e03e03e03e03e03e03e03e03e023f23f23f23f23f23f23f23f23f23f23f23f23f2272272272272272272272272272272272272273e73e73e73e73e73e73e73e73e73e73e73e73e73bf3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf33f33f33f33f33f33f33f33f33f33f33f33f33f
  | 0, 14 => 0x3f73f73f73f73f73f73f73f73f73f73f73f73f73ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e73e7
  | 0, 15 => 0x4014014014014014014014014014014014014014004004004004004004004004004004004004004004004004004004004004004004004004004003ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3e73e73e73e73e73e73e73e73e73e73e73e73e73ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff
  | 1, 0 => 0x44044044044044044044044044044044044044044044044044044044044044044044044044044041c41c41c41c41c41c41c41c41c41c41c41c41c403403403403403403403403403403403403403402402402402402402402402402402402402402402402402402402402402402402402402402402401401401401401401401401401401401401401400400400400400400400400400400400400400
  | 1, 1 => 0x440440440440440440440440440440440440440442442442442442442442442442442442442442441441441441441441441441441441441441441440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440440441441441441441441441441441441441441441440440440440440440440440440440440440440
  | 1, 2 => 0x45c45c45c45c45c45c45c45c45c45c45c45c45c440440440440440440440440440440440440440458458458458458458458458458458458458458444444444444444444444444444444444444444443443443443443443443443443443443443443442442442442442442442442442442442442442440440440440440440440440440440440440440440440440440440440440440440440440440440
  | 1, 3 => 0x5e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e05e04404404404404404404404404404404404404405405405405405405405405405405405405405404c04c04c04c04c04c04c04c04c04c04c04c04c046046046046046046046046046046046046046045e45e45e45e45e45e45e45e45e45e45e45e45e45d45d45d45d45d45d45d45d45d45d45d45d45d
  | 1, 4 => 0x64064064064064064064064064064064064064063f63f63f63f63f63f63f63f63f63f63f63f63f6276276276276276276276276276276276276275fc5fc5fc5fc5fc5fc5fc5fc5fc5fc5fc5fc5fc5e35e35e35e35e35e35e35e35e35e35e35e35e35e25e25e25e25e25e25e25e25e25e25e25e25e25e15e15e15e15e15e15e15e15e15e15e15e15e15e05e05e05e05e05e05e05e05e05e05e05e05e0
  | 1, 5 => 0x7e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e767f67f67f67f67f67f67f67f67f67f67f67f67f667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667667
  | 1, 6 => 0x8a08a08a08a08a08a08a08a08a08a08a08a08a08908908908908908908908908908908908908908808808808808808808808808808808808808801c01c01c01c01c01c01c01c01c01c01c01c01c0000000000000000000000000000000000000007ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e7
  | 1, 7 => 0x2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2bf2af2af2af2af2af2af2af2af2af2af2af2af2af1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1e81e81e81e81e81e81e81e81e81e81e81e81e81e01e01e01e01e01e01e01e01e01e01e01e01e00c80c80c80c80c80c80c80c80c80c80c80c80c809c09c09c09c09c09c09c09c09c09c09c09c09c08b08b08b08b08b08b08b08b08b08b08b08b08b
  | 1, 8 => 0x11311311311311311311311311311311311311311211211211211211211211211211211211211211111111111111111111111111111111111111111011011011011011011011011011011011011001c01c01c01c01c01c01c01c01c01c01c01c01c0000000000000000000000000000000000000004c84c84c84c84c84c84c84c84c84c84c84c84c83ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef
  | 1, 9 => 0x3f73f73f73f73f73f73f73f73f73f73f73f73f733f33f33f33f33f33f33f33f33f33f33f33f33f3373373373373373373373373373373373373371ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1f01f01f01f01f01f01f01f01f01f01f01f01f01e01e01e01e01e01e01e01e01e01e01e01e01e015015015015015015015015015015015015015011c11c11c11c11c11c11c11c11c11c11c11c11c
  | 1, 10 => 0x19c19c19c19c19c19c19c19c19c19c19c19c19c19b19b19b19b19b19b19b19b19b19b19b19b19b19a19a19a19a19a19a19a19a19a19a19a19a19a199199199199199199199199199199199199199198198198198198198198198198198198198198180180180180180180180180180180180180180018018018018018018018018018018018018018550550550550550550550550550550550550550
  | 1, 11 => 0x5d85d85d85d85d85d85d85d85d85d85d85d85d85c05c05c05c05c05c05c05c05c05c05c05c05c04184184184184184184184184184184184184183ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf3bf1f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81d81d81d81d81d81d81d81d81d81d81d81d81d8
  | 1, 12 => 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7e37e37e37e37e37e37e37e37e37e37e37e37e361f61f61f61f61f61f61f61f61f61f61f61f61f
  | 1, 13 => 0x80080080080080080080080080080080080080080180180180180180180180180180180180180180080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080081c81c81c81c81c81c81c81c81c81c81c81c81c818818818818818818818818818818818818818800800800800800800800800800800800800800
  | 1, 14 => 0x802802802802802802802802802802802802802800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800802802802802802802802802802802802802802801801801801801801801801801801801801801800800800800800800800800800800800800800800800800800800800800800800800800800800
  | 1, 15 => 0x81c81c81c81c81c81c81c81c81c81c81c81c81c818818818818818818818818818818818818818803803803803803803803803803803803803803802802802802802802802802802802802802802801801801801801801801801801801801801801800800800800800800800800800800800800800804804804804804804804804804804804804804803803803803803803803803803803803803803
  | 2, 0 => 0x9e09e09e09e09e09e09e09e09e09e09e09e09e09f89f89f89f89f89f89f89f89f89f89f89f89f89e09e09e09e09e09e09e09e09e09e09e09e09e084084084084084084084084084084084084084082082082082082082082082082082082082082081f81f81f81f81f81f81f81f81f81f81f81f81f81e81e81e81e81e81e81e81e81e81e81e81e81e81d81d81d81d81d81d81d81d81d81d81d81d81d
  | 2, 1 => 0xa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa27a27a27a27a27a27a27a27a27a27a27a27a279fc9fc9fc9fc9fc9fc9fc9fc9fc9fc9fc9fc9fc9f89f89f89f89f89f89f89f89f89f89f89f89f89e39e39e39e39e39e39e39e39e39e39e39e39e39e29e29e29e29e29e29e29e29e29e29e29e29e29e19e19e19e19e19e19e19e19e19e19e19e19e1
  | 2, 2 => 0xbe7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7be7a3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fa27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a00a00a00a00a00a00a00a00a00a00a00a00a00
  | 2, 3 => 0xc00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc58c58c58c58c58c58c58c58c58c58c58c58c58c40c40c40c40c40c40c40c40c40c40c40c40c40c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00bffbffbffbffbffbffbffbffbffbffbffbffbff
  | 2, 4 => 0xc41c41c41c41c41c41c41c41c41c41c41c41c41c40c40c40c40c40c40c40c40c40c40c40c40c40c03c03c03c03c03c03c03c03c03c03c03c03c03c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c01c01c01c01c01c01c01c01c01c01c01c01c01c00c00c00c00c00c00c00c00c00c00c00c00c00c01c01c01c01c01c01c01c01c01c01c01c01c01
  | 2, 5 => 0xe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe67e67e67e67e67e67e67e67e67e67e67e67e67e27e27e27e27e27e27e27e27e27e27e27e27e27e00e00e00e00e00e00e00e00e00e00e00e00e00de0de0de0de0de0de0de0de0de0de0de0de0de0c5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc5cc43c43c43c43c43c43c43c43c43c43c43c43c43c42c42c42c42c42c42c42c42c42c42c42c42c42
  | 2, 6 => 0x818818818818818818818818818818818818818f77f77f77f77f77f77f77f77f77f77f77f77f77e00e00e00e00e00e00e00e00e00e00e00e00e00910910910910910910910910910910910910910eefeefeefeefeefeefeefeefeefeefeefeefeefe00e00e00e00e00e00e00e00e00e00e00e00e00888888888888888888888888888888888888888fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7
  | 2, 7 => 0xbbebbebbebbebbebbebbebbebbebbebbebbebbebbdbbdbbdbbdbbdbbdbbdbbdbbdbbdbbdbbdbbdbbcbbcbbcbbcbbcbbcbbcbbcbbcbbcbbcbbcbbcba3ba3ba3ba3ba3ba3ba3ba3ba3ba3ba3ba3ba3a1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1ca1ca1ca1ca1ca1ca1ca1ca1ca1ca1ca1ca1c998998998998998998998998998998998998998980980980980980980980980980980980980980
  | 2, 8 => 0xc00c00c00c00c00c00c00c00c00c00c00c00c00bffbffbffbffbffbffbffbffbffbffbffbffbffbfebfebfebfebfebfebfebfebfebfebfebfebfebfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbf
  | 2, 9 => 0xdd8dd8dd8dd8dd8dd8dd8dd8dd8dd8dd8dd8dd8dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0c18c18c18c18c18c18c18c18c18c18c18c18c18c1cc1cc1cc1cc1cc1cc1cc1cc1cc1cc1cc1cc1cc18c18c18c18c18c18c18c18c18c18c18c18c18c00c00c00c00c00c00c00c00c00c00c00c00c00
  | 2, 10 => 0xe01e01e01e01e01e01e01e01e01e01e01e01e01e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e01e01e01e01e01e01e01e01e01e01e01e01e01e00e00e00e00e00e00e00e00e00e00e00e00e00df8df8df8df8df8df8df8df8df8df8df8df8df8de0de0de0de0de0de0de0de0de0de0de0de0de0ddcddcddcddcddcddcddcddcddcddcddcddcddc
  | 2, 11 => 0xe08e08e08e08e08e08e08e08e08e08e08e08e08e00e00e00e00e00e00e00e00e00e00e00e00e00e04e04e04e04e04e04e04e04e04e04e04e04e04e03e03e03e03e03e03e03e03e03e03e03e03e03e02e02e02e02e02e02e02e02e02e02e02e02e02e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e02e02e02e02e02e02e02e02e02e02e02e02e02
  | 2, 12 => 0xe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe27e27e27e27e27e27e27e27e27e27e27e27e27e20e20e20e20e20e20e20e20e20e20e20e20e20e1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce00e00e00e00e00e00e00e00e00e00e00e00e00e10e10e10e10e10e10e10e10e10e10e10e10e10
  | 2, 13 => 0xe88e88e88e88e88e88e88e88e88e88e88e88e88e80e80e80e80e80e80e80e80e80e80e80e80e80e7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e5ce5ce5ce5ce5ce5ce5ce5ce5ce5ce5ce5ce5ce40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40
  | 2, 14 => 0xf3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff37f37f37f37f37f37f37f37f37f37f37f37f37f1cf1cf1cf1cf1cf1cf1cf1cf1cf1cf1cf1cf1cf10f10f10f10f10f10f10f10f10f10f10f10f10f00f00f00f00f00f00f00f00f00f00f00f00f00ebfebfebfebfebfebfebfebfebfebfebfebfebfeafeafeafeafeafeafeafeafeafeafeafeafeafe9ce9ce9ce9ce9ce9ce9ce9ce9ce9ce9ce9ce9c
  | 2, 15 => 0xe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe27e27e27e27e27e27e27e27e27e27e27e27e27e1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00fbffbffbffbffbffbffbffbffbffbffbffbffbff98f98f98f98f98f98f98f98f98f98f98f98f98
  | 3, 0 => 0xff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0feffeffeffeffeffeffeffeffeffeffeffeffeffe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0
  | 3, 1 => 0xffeffeffeffeffeffeffeffeffeffeffeffeffefffffffffffffffffffffffffffffffffffffffffdffdffdffdffdffdffdffdffdffdffdffdffdffcffcffcffcffcffcffcffcffcffcffcffcffcfe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 156 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 156 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 399 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 399 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 399 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 399 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_1 : ∀ i, 32 ≤ i → i < 47 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 47 → Z 3 i = true := range_split (z3_0) z3_1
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
private theorem z4_17 : ∀ i, 544 ≤ i → i < 557 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 544 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 557 → Z 4 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z4_0) z4_1) z4_2) z4_3) z4_4) z4_5) z4_6) z4_7) z4_8) z4_9) z4_10) z4_11) z4_12) z4_13) z4_14) z4_15) z4_16) z4_17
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
private theorem z5_74 : ∀ i, 2368 ≤ i → i < 2383 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 2368 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2383 → Z 5 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z5_0) z5_1) z5_2) z5_3) z5_4) z5_5) z5_6) z5_7) z5_8) z5_9) z5_10) z5_11) z5_12) z5_13) z5_14) z5_15) z5_16) z5_17) z5_18) z5_19) z5_20) z5_21) z5_22) z5_23) z5_24) z5_25) z5_26) z5_27) z5_28) z5_29) z5_30) z5_31) z5_32) z5_33) z5_34) z5_35) z5_36) z5_37) z5_38) z5_39) z5_40) z5_41) z5_42) z5_43) z5_44) z5_45) z5_46) z5_47) z5_48) z5_49) z5_50) z5_51) z5_52) z5_53) z5_54) z5_55) z5_56) z5_57) z5_58) z5_59) z5_60) z5_61) z5_62) z5_63) z5_64) z5_65) z5_66) z5_67) z5_68) z5_69) z5_70) z5_71) z5_72) z5_73) z5_74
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
private theorem z6_77 : ∀ i, 2464 ≤ i → i < 2468 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 2464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2468 → Z 6 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z6_0) z6_1) z6_2) z6_3) z6_4) z6_5) z6_6) z6_7) z6_8) z6_9) z6_10) z6_11) z6_12) z6_13) z6_14) z6_15) z6_16) z6_17) z6_18) z6_19) z6_20) z6_21) z6_22) z6_23) z6_24) z6_25) z6_26) z6_27) z6_28) z6_29) z6_30) z6_31) z6_32) z6_33) z6_34) z6_35) z6_36) z6_37) z6_38) z6_39) z6_40) z6_41) z6_42) z6_43) z6_44) z6_45) z6_46) z6_47) z6_48) z6_49) z6_50) z6_51) z6_52) z6_53) z6_54) z6_55) z6_56) z6_57) z6_58) z6_59) z6_60) z6_61) z6_62) z6_63) z6_64) z6_65) z6_66) z6_67) z6_68) z6_69) z6_70) z6_71) z6_72) z6_73) z6_74) z6_75) z6_76) z6_77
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
private theorem z7_21 : ∀ i, 672 ≤ i → i < 701 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 29 672 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 701 → Z 7 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z7_0) z7_1) z7_2) z7_3) z7_4) z7_5) z7_6) z7_7) z7_8) z7_9) z7_10) z7_11) z7_12) z7_13) z7_14) z7_15) z7_16) z7_17) z7_18) z7_19) z7_20) z7_21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1 : ∀ i, 32 ≤ i → i < 40 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 40 → Z 8 i = true := range_split (z8_0) z8_1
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

theorem main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427809 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hfan, _hrb, hsz, hrep⟩
  have h := lower_to_side (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427809 (5 * i.val + j.val)) 20427809 9 (by decide +kernel) (by unfold IsConst; decide) low_F C hfan hrep
  have h2 : C.gates.length ≤ 8 := hsz
  omega

end PEqualNP.Outside.L_meta_120225_aux

theorem PEqualNP.Outside.L_meta_120225 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427809 (5 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_120225_aux.main
