import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25452_aux

theorem int_const {α : Type} (g : ℤ → α) (h : ∀ n, g (n + 1) = g n) : ∀ n, g n = g 0 := by
  intro n
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [h, ih]
  | pred i ih =>
    rw [← ih]
    have := h (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    exact this.symm

theorem int_const2 {α : Type} (g : ℤ → ℤ → α) (h1 : ∀ x y, g (x + 1) y = g x y)
    (h2 : ∀ x y, g x (y + 1) = g x y) : ∀ x y, g x y = g 0 0 :=
  fun x y => (int_const (fun x => g x y) (fun n => h1 n y) x).trans (int_const (fun y => g 0 y) (fun n => h2 0 n) y)

/-- the signed sum of f from 0 to n -/
def isum (f : ℤ → ℤ) (n : ℤ) : ℤ := (Finset.Ico 0 n).sum f - (Finset.Ico n 0).sum f

theorem isum_zero (f : ℤ → ℤ) : isum f 0 = 0 := by
  simp [isum]

theorem isum_succ (f : ℤ → ℤ) (n : ℤ) : isum f (n + 1) = isum f n + f n := by
  unfold isum
  rcases le_or_gt 0 n with hn | hn
  · have e1 : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have e2 : Finset.Ico (n + 1) (0 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico n (0 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [e1, e2, e3, Finset.sum_insert (by simp)]
    simp only [Finset.sum_empty]
    ring
  · have e1 : Finset.Ico (0 : ℤ) (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have e2 : Finset.Ico (0 : ℤ) n = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico n (0 : ℤ) = insert n (Finset.Ico (n + 1) 0) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [e1, e2, e3, Finset.sum_insert (by simp)]
    simp only [Finset.sum_empty]
    ring

theorem lipN (f : ℤ → ℤ) (h : ∀ n, |f (n + 1) - f n| ≤ 1) : ∀ (i : ℕ) (x : ℤ), |f (x + i) - f x| ≤ i := by
  intro i
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    have h1 := h (x + i)
    have h2 := ih x
    rw [abs_le] at h1 h2 ⊢
    push_cast
    rw [← add_assoc]
    constructor <;> linarith

theorem lipZ (f : ℤ → ℤ) (h : ∀ n, |f (n + 1) - f n| ≤ 1) (n : ℤ) : |f n - f 0| ≤ |n| := by
  rcases le_total 0 n with hn | hn
  · have := lipN f h n.toNat 0
    rw [Int.toNat_of_nonneg hn, zero_add] at this
    rwa [abs_of_nonneg hn]
  · have := lipN f h (-n).toNat n
    rw [Int.toNat_of_nonneg (by omega), add_neg_cancel] at this
    rw [abs_sub_comm, abs_of_nonpos hn]
    exact this

/-- the step of height that a change d of colour stands for -/
def dl (d : ZMod 3) : ℤ := if d = 1 then 1 else -1

theorem dl_pm (d : ZMod 3) : dl d = 1 ∨ dl d = -1 := by
  unfold dl
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem dl_cast : ∀ d : ZMod 3, d ≠ 0 → ((dl d : ℤ) : ZMod 3) = d := by
  intro d hd
  fin_cases d
  · exact absurd rfl hd
  · rfl
  · rfl

theorem three_dvd (t : ℤ) (h : ((t : ℤ) : ZMod 3) = 0) : ∃ k : ℤ, t = 3 * k := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by simpa using hk⟩

theorem plaq_lemma (e1 e2 e3 e4 : ℤ) (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1)
    (h3 : e3 = 1 ∨ e3 = -1) (h4 : e4 = 1 ∨ e4 = -1)
    (h : ((e1 + e2 : ℤ) : ZMod 3) = ((e3 + e4 : ℤ) : ZMod 3)) : e1 + e2 = e3 + e4 := by
  obtain ⟨k, hk⟩ := three_dvd (e1 + e2 - (e3 + e4)) (by
    rw [Int.cast_sub, h, sub_self])
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> omega

theorem heights (c : ℤ → ℤ → ZMod 3) (hx : ∀ x y, c (x + 1) y ≠ c x y) (hy : ∀ x y, c x (y + 1) ≠ c x y) :
    ∃ h : ℤ → ℤ → ℤ, (∀ x y, ((h x y : ℤ) : ZMod 3) = c x y) ∧
      (∀ x y, h (x + 1) y - h x y = dl (c (x + 1) y - c x y)) ∧
      (∀ x y, h x (y + 1) - h x y = dl (c x (y + 1) - c x y)) := by
  have plaq : ∀ x y, dl (c (x + 1) y - c x y) + dl (c (x + 1) (y + 1) - c (x + 1) y) =
      dl (c x (y + 1) - c x y) + dl (c (x + 1) (y + 1) - c x (y + 1)) := by
    intro x y
    apply plaq_lemma _ _ _ _ (dl_pm _) (dl_pm _) (dl_pm _) (dl_pm _)
    rw [Int.cast_add, Int.cast_add, dl_cast _ (sub_ne_zero.2 (hx x y)), dl_cast _ (sub_ne_zero.2 (hy (x + 1) y)),
      dl_cast _ (sub_ne_zero.2 (hy x y)), dl_cast _ (sub_ne_zero.2 (hx x (y + 1)))]
    ring
  have hsy : ∀ x y, ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) (y + 1)) -
      ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) y) = dl (c x (y + 1) - c x y) := by
    intro x y
    rw [isum_succ]
    ring
  have hsx : ∀ x y, ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) (x + 1) +
        isum (fun j => dl (c (x + 1) (j + 1) - c (x + 1) j)) y) -
      ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) y) = dl (c (x + 1) y - c x y) := by
    intro x y
    have := int_const (fun y => ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) (x + 1) +
        isum (fun j => dl (c (x + 1) (j + 1) - c (x + 1) j)) y) -
      ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) y) - dl (c (x + 1) y - c x y)) (by
      intro n
      simp only [isum_succ]
      linarith [plaq x n]) y
    simp only [isum_succ, isum_zero] at this ⊢
    linarith
  refine ⟨fun x y => (ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
    isum (fun j => dl (c x (j + 1) - c x j)) y, ?_, hsx, hsy⟩
  intro x y
  have := int_const2 (fun x y => (((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
    isum (fun j => dl (c x (j + 1) - c x j)) y : ℤ) : ZMod 3) - c x y) (by
      intro x y
      have e := hsx x y
      have e' : ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) (x + 1) +
        isum (fun j => dl (c (x + 1) (j + 1) - c (x + 1) j)) y) =
        ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) y) + dl (c (x + 1) y - c x y) := by linarith
      rw [e', Int.cast_add, dl_cast _ (sub_ne_zero.2 (hx x y))]
      ring) (by
      intro x y
      have e := hsy x y
      have e' : ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) (y + 1)) =
        ((ZMod.val (c 0 0) : ℤ) + isum (fun i => dl (c (i + 1) 0 - c i 0)) x +
        isum (fun j => dl (c x (j + 1) - c x j)) y) + dl (c x (y + 1) - c x y) := by linarith
      rw [e', Int.cast_add, dl_cast _ (sub_ne_zero.2 (hy x y))]
      ring) x y
  simp only [isum_zero, add_zero, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self] at this
  exact sub_eq_zero.1 this

theorem forward (p q r s : ℤ) (c : ℤ → ℤ → ZMod 3)
    (hx : ∀ x y, c (x + 1) y ≠ c x y) (hy : ∀ x y, c x (y + 1) ≠ c x y)
    (hp1 : ∀ x y, c (x + p) (y + q) = c x y) (hp2 : ∀ x y, c (x + r) (y + s) = c x y) :
    ∃ w1 w2 : ℤ, w1 % 3 = 0 ∧ w2 % 3 = 0 ∧
      (w1 - (p + q)) % 2 = 0 ∧ (w2 - (r + s)) % 2 = 0 ∧
      |w1 * s - w2 * q| ≤ |p * s - q * r| ∧ |w2 * p - w1 * r| ≤ |p * s - q * r| := by
  obtain ⟨h, hc, hsx, hsy⟩ := heights c hx hy
  have trans : ∀ a b : ℤ, (∀ x y, c (x + a) (y + b) = c x y) →
      (∀ x y, h (x + a) (y + b) - h x y = h a b - h 0 0) ∧
      (∀ (k : ℤ) x y, h (x + k * a) (y + k * b) = h x y + k * (h a b - h 0 0)) ∧
      (h a b - h 0 0) % 3 = 0 := by
    intro a b hab
    have T : ∀ x y, h (x + a) (y + b) - h x y = h a b - h 0 0 := by
      intro x y
      have := int_const2 (fun x y => h (x + a) (y + b) - h x y) (by
        intro x y
        have e1 := hsx (x + a) (y + b)
        have e2 := hsx x y
        have e3 : x + a + 1 = x + 1 + a := by ring
        rw [e3, hab (x + 1) y, hab x y] at e1
        linarith) (by
        intro x y
        have e1 := hsy (x + a) (y + b)
        have e2 := hsy x y
        have e3 : y + b + 1 = y + 1 + b := by ring
        rw [e3, hab x (y + 1), hab x y] at e1
        linarith) x y
      simpa using this
    refine ⟨T, ?_, ?_⟩
    · intro k x y
      have := int_const (fun k => h (x + k * a) (y + k * b) - k * (h a b - h 0 0)) (by
        intro n
        have e := T (x + n * a) (y + n * b)
        have e1 : x + (n + 1) * a = x + n * a + a := by ring
        have e2 : y + (n + 1) * b = y + n * b + b := by ring
        rw [e1, e2]
        linarith) k
      simp only [zero_mul, add_zero, sub_zero] at this
      linarith
    · obtain ⟨k, hk⟩ := three_dvd (h a b - h 0 0) (by
        have := hab 0 0
        rw [zero_add, zero_add] at this
        rw [Int.cast_sub, hc, hc, this, sub_self])
      omega
  obtain ⟨_, M1, m1⟩ := trans p q hp1
  obtain ⟨_, M2, m2⟩ := trans r s hp2
  have par := int_const2 (fun x y => (h x y - x - y) % 2) (by
    intro x y
    have e := hsx x y
    rcases dl_pm (c (x + 1) y - c x y) with e' | e' <;> omega) (by
    intro x y
    have e := hsy x y
    rcases dl_pm (c x (y + 1) - c x y) with e' | e' <;> omega)
  have par1 := par p q
  have par2 := par r s
  have hD0 : h (p * s - q * r) 0 - h 0 0 = s * (h p q - h 0 0) - q * (h r s - h 0 0) := by
    have a := M1 s 0 0
    have b := M2 (-q) (s * p) (s * q)
    have e1 : s * p + -q * r = p * s - q * r := by ring
    have e2 : s * q + -q * s = 0 := by ring
    rw [e1, e2] at b
    simp only [zero_add] at a
    linarith
  have h0D : h 0 (p * s - q * r) - h 0 0 = p * (h r s - h 0 0) - r * (h p q - h 0 0) := by
    have a := M2 p 0 0
    have b := M1 (-r) (p * r) (p * s)
    have e1 : p * r + -r * p = 0 := by ring
    have e2 : p * s + -r * q = p * s - q * r := by ring
    rw [e1, e2] at b
    simp only [zero_add] at a
    linarith
  have L1 := lipZ (fun x => h x 0) (by
    intro n
    have e := hsx n 0
    rcases dl_pm (c (n + 1) 0 - c n 0) with e' | e' <;> rw [e, e'] <;> simp) (p * s - q * r)
  have L2 := lipZ (fun y => h 0 y) (by
    intro n
    have e := hsy 0 n
    rcases dl_pm (c 0 (n + 1) - c 0 n) with e' | e' <;> rw [e, e'] <;> simp) (p * s - q * r)
  rw [hD0] at L1
  rw [h0D] at L2
  refine ⟨h p q - h 0 0, h r s - h 0 0, m1, m2, by omega, by omega, ?_, ?_⟩
  · have e : (h p q - h 0 0) * s - (h r s - h 0 0) * q = s * (h p q - h 0 0) - q * (h r s - h 0 0) := by ring
    rw [e]
    exact L1
  · have e : (h r s - h 0 0) * p - (h p q - h 0 0) * r = p * (h r s - h 0 0) - r * (h p q - h 0 0) := by ring
    rw [e]
    exact L2

theorem divstep (t a M : ℤ) (hM : 0 < M) (ha0 : 0 ≤ a) (haM : a ≤ M) :
    (t + a) / M = t / M ∨ (t + a) / M = t / M + 1 := by
  have h1 := Int.mul_ediv_add_emod t M
  have h2 := Int.emod_nonneg t (ne_of_gt hM)
  have h3 := Int.emod_lt_of_pos t hM
  by_cases hc : t % M + a < M
  · left
    exact (Int.ediv_emod_unique hM).2 ⟨by linarith, by linarith, hc⟩ |>.1
  · right
    refine ((Int.ediv_emod_unique hM (r := t % M + a - M)).2 ⟨?_, by linarith, by linarith⟩).1
    rw [mul_add, mul_one]
    linarith

theorem cast_ne (u v : ℤ) (h : u - v = 1 ∨ u - v = -1) : ((u : ℤ) : ZMod 3) ≠ ((v : ℤ) : ZMod 3) := by
  intro e
  obtain ⟨k, hk⟩ := three_dvd (u - v) (by rw [Int.cast_sub, e, sub_self])
  omega

theorem cast_eq (u v k : ℤ) (h : u = v + 3 * k) : ((u : ℤ) : ZMod 3) = ((v : ℤ) : ZMod 3) := by
  rw [h, Int.cast_add, Int.cast_mul]
  have : ((3 : ℤ) : ZMod 3) = 0 := by decide
  rw [this, zero_mul, add_zero]

theorem stair (a b M : ℤ) (hM : 0 < M) (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M)
    (p q r s w1 w2 e1 e2 k1 k2 : ℤ)
    (h1 : a * p + b * q = M * e1) (h2 : a * r + b * s = M * e2)
    (he1 : p + q - w1 = 2 * e1) (he2 : r + s - w2 = 2 * e2) (hk1 : w1 = 3 * k1) (hk2 : w2 = 3 * k2) :
    ∃ col : ℤ → ℤ → ZMod 3,
      (∀ x y : ℤ, col (x + 1) y ≠ col x y ∧ col x (y + 1) ≠ col x y) ∧
      (∀ x y : ℤ, col (x + p) (y + q) = col x y ∧ col (x + r) (y + s) = col x y) := by
  refine ⟨fun x y => ((x + y - 2 * ((a * x + b * y) / M) : ℤ) : ZMod 3), ?_, ?_⟩
  · intro x y
    constructor
    · apply cast_ne
      have e : a * (x + 1) + b * y = (a * x + b * y) + a := by ring
      rw [e]
      rcases divstep (a * x + b * y) a M hM ha0 haM with h | h <;> rw [h]
      · left; ring
      · right; ring
    · apply cast_ne
      have e : a * x + b * (y + 1) = (a * x + b * y) + b := by ring
      rw [e]
      rcases divstep (a * x + b * y) b M hM hb0 hbM with h | h <;> rw [h]
      · left; ring
      · right; ring
  · intro x y
    constructor
    · apply cast_eq _ _ k1
      have e : a * (x + p) + b * (y + q) = (a * x + b * y) + M * e1 := by linear_combination h1
      rw [e, Int.add_mul_ediv_left _ _ (ne_of_gt hM)]
      linarith
    · apply cast_eq _ _ k2
      have e : a * (x + r) + b * (y + s) = (a * x + b * y) + M * e2 := by linear_combination h2
      rw [e, Int.add_mul_ediv_left _ _ (ne_of_gt hM)]
      linarith

theorem backward (p q r s w1 w2 : ℤ) (hD : p * s - q * r ≠ 0) (h3a : w1 % 3 = 0) (h3b : w2 % 3 = 0)
    (h2a : (w1 - (p + q)) % 2 = 0) (h2b : (w2 - (r + s)) % 2 = 0)
    (hA : |w1 * s - w2 * q| ≤ |p * s - q * r|) (hB : |w2 * p - w1 * r| ≤ |p * s - q * r|) :
    ∃ col : ℤ → ℤ → ZMod 3,
      (∀ x y : ℤ, col (x + 1) y ≠ col x y ∧ col x (y + 1) ≠ col x y) ∧
      (∀ x y : ℤ, col (x + p) (y + q) = col x y ∧ col (x + r) (y + s) = col x y) := by
  have hDD : 0 < (p * s - q * r) * (p * s - q * r) := mul_self_pos.2 hD
  have bnd : ∀ A : ℤ, |A| ≤ |p * s - q * r| →
      0 ≤ ((p * s - q * r) - A) * (p * s - q * r) ∧
      ((p * s - q * r) - A) * (p * s - q * r) ≤ 2 * ((p * s - q * r) * (p * s - q * r)) := by
    intro A hA'
    have h1 : |A * (p * s - q * r)| ≤ (p * s - q * r) * (p * s - q * r) := by
      rw [abs_mul]
      calc |A| * |p * s - q * r| ≤ |p * s - q * r| * |p * s - q * r| :=
            mul_le_mul_of_nonneg_right hA' (abs_nonneg _)
        _ = (p * s - q * r) * (p * s - q * r) := abs_mul_abs_self _
    rw [abs_le] at h1
    constructor <;> nlinarith [h1.1, h1.2]
  obtain ⟨ha0, haM⟩ := bnd _ hA
  obtain ⟨hb0, hbM⟩ := bnd _ hB
  obtain ⟨e1, he1⟩ : ∃ e1 : ℤ, p + q - w1 = 2 * e1 := ⟨(p + q - w1) / 2, by omega⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : ℤ, r + s - w2 = 2 * e2 := ⟨(r + s - w2) / 2, by omega⟩
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, w1 = 3 * k1 := ⟨w1 / 3, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, w2 = 3 * k2 := ⟨w2 / 3, by omega⟩
  exact stair _ _ (2 * ((p * s - q * r) * (p * s - q * r))) (by linarith) ha0 haM hb0 hbM p q r s w1 w2 e1 e2 k1 k2
    (by linear_combination ((p * s - q * r) * (p * s - q * r)) * he1)
    (by linear_combination ((p * s - q * r) * (p * s - q * r)) * he2) he1 he2 hk1 hk2

end PEqualNP.Outside.L_lib_25452_aux

theorem PEqualNP.Outside.L_lib_25452 : ∀ p q r s : ℤ, p * s - q * r ≠ 0 →
  ((∃ col : ℤ → ℤ → Fin 3,
      (∀ x y : ℤ, col (x + 1) y ≠ col x y ∧ col x (y + 1) ≠ col x y) ∧
      (∀ x y : ℤ, col (x + p) (y + q) = col x y ∧ col (x + r) (y + s) = col x y)) ↔
    ∃ w1 w2 : ℤ, w1 % 3 = 0 ∧ w2 % 3 = 0 ∧
      (w1 - (p + q)) % 2 = 0 ∧ (w2 - (r + s)) % 2 = 0 ∧
      |w1 * s - w2 * q| ≤ |p * s - q * r| ∧ |w2 * p - w1 * r| ≤ |p * s - q * r|) := by
  intro p q r s hD
  constructor
  · rintro ⟨col, hcol, hper⟩
    exact PEqualNP.Outside.L_lib_25452_aux.forward p q r s col (fun x y => (hcol x y).1) (fun x y => (hcol x y).2)
      (fun x y => (hper x y).1) (fun x y => (hper x y).2)
  · rintro ⟨w1, w2, h3a, h3b, h2a, h2b, hA, hB⟩
    exact PEqualNP.Outside.L_lib_25452_aux.backward p q r s w1 w2 hD h3a h3b h2a h2b hA hB
