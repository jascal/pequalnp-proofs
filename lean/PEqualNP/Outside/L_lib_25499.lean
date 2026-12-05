import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25499_aux

/- The statement is one of the eleven we proposed in Discussion 214682 (jascal, 5 December); the row records it with the clauses
   of the test in another order. The proof is our own file of that proposal plus the two bridge lemmas at the end of this section.
   Shapes of the test and of the relation Z follow checked row L-lib-25380 (seat-d4alg-1). -/
/-- the low part does not see multiples of n^e: digit j below e -/
theorem low_dig (n K r0 e j : ℕ) (hn : 0 < n) (hj : j < e) :
    (K * n ^ e + r0) / n ^ j % n = r0 / n ^ j % n := by
  have e2 : K * n ^ e = n ^ j * (n * (n ^ (e - j - 1) * K)) := by
    have e3 : n ^ e = n ^ j * (n * n ^ (e - j - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [e3]
    ring
  rw [e2, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos hn), Nat.add_mul_mod_self_left]

/-- digit e and above of K * n^e + r0 with r0 below n^e are the digits of K -/
theorem high_dig (n K r0 e j : ℕ) (hr : r0 < n ^ e) (hj : e ≤ j) :
    (K * n ^ e + r0) / n ^ j = K / n ^ (j - e) := by
  have e3 : n ^ j = n ^ e * n ^ (j - e) := by
    rw [← pow_add]
    congr 1
    omega
  have hp : 0 < n ^ e := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  rw [e3, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- setDig as quotient, new digit, remainder -/
theorem setDig_form (n t a v : ℕ) :
    PEqualNP.UniformTemplate.setDig n t a v
      = (n * (t / n ^ (a - 1) / n) + v) * n ^ (a - 1) + t % n ^ (a - 1) := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  have h1 := Nat.div_add_mod t (n ^ (a - 1))
  have h2 := Nat.div_add_mod (t / n ^ (a - 1)) n
  generalize n ^ (a - 1) = P at *
  generalize t % P = r0 at *
  generalize t / P = q at *
  generalize q / n = qq at *
  generalize q % n = d at *
  have h3 : t = d * P + (n * qq * P + r0) := by
    rw [← h1, ← h2]
    ring
  rw [h3, Nat.add_sub_cancel_left]
  ring

/-- the digits of setDig n t a v, for v below n -/
theorem dig_setDig (n t a v b : ℕ) (hv : v < n) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b
      = if b - 1 = a - 1 then v else PEqualNP.UniformTemplate.dig n t b := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  have hr : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ (Nat.pow_pos hn)
  have ht : t = t / n ^ (a - 1) * n ^ (a - 1) + t % n ^ (a - 1) := (Nat.div_add_mod' t _).symm
  rw [setDig_form]
  unfold PEqualNP.UniformTemplate.dig
  rcases Nat.lt_trichotomy (b - 1) (a - 1) with h | h | h
  · rw [if_neg (Nat.ne_of_lt h), low_dig n _ _ _ _ hn h]
    conv_rhs => rw [ht, low_dig n _ _ _ _ hn h]
  · rw [if_pos h, h, high_dig n _ _ _ _ hr (Nat.le_refl _), Nat.sub_self, pow_zero, Nat.div_one,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  · rw [if_neg (Nat.ne_of_gt h), high_dig n _ _ _ _ hr (Nat.le_of_lt h)]
    conv_rhs => rw [ht, high_dig n _ _ _ _ hr (Nat.le_of_lt h)]
    have e4 : n ^ (b - 1 - (a - 1)) = n * n ^ (b - 1 - (a - 1) - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e4, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]

/-- setDig keeps a tuple code below n^r -/
theorem setDig_lt (n r t a v : ℕ) (ht : t < n ^ r) (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    PEqualNP.UniformTemplate.setDig n t a v < n ^ r := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hr : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hP
  have e : n ^ r = n ^ (r - a) * n * n ^ (a - 1) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [setDig_form, e]
  have hq : t / n ^ (a - 1) / n < n ^ (r - a) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hn)]
    calc t < n ^ r := ht
      _ = n ^ (r - a) * (n ^ (a - 1) * n) := by rw [e]; ring
  have h5 : n * (t / n ^ (a - 1) / n) + v + 1 ≤ n ^ (r - a) * n := by
    have : n * (t / n ^ (a - 1) / n + 1) ≤ n * n ^ (r - a) := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_comm (n ^ (r - a)) n]
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  calc (n * (t / n ^ (a - 1) / n) + v) * n ^ (a - 1) + t % n ^ (a - 1)
      < (n * (t / n ^ (a - 1) / n) + v) * n ^ (a - 1) + n ^ (a - 1) := Nat.add_lt_add_left hr _
    _ = (n * (t / n ^ (a - 1) / n) + v + 1) * n ^ (a - 1) := by ring
    _ ≤ n ^ (r - a) * n * n ^ (a - 1) := Nat.mul_le_mul_right _ h5

/-- digits 1..r are not changed by reducing modulo n^r -/
theorem dig_mod (n r t b : ℕ) (hn : 0 < n) (hb1 : 1 ≤ b) (hbr : b ≤ r) :
    PEqualNP.UniformTemplate.dig n (t % n ^ r) b = PEqualNP.UniformTemplate.dig n t b := by
  unfold PEqualNP.UniformTemplate.dig
  conv_rhs => rw [← Nat.div_add_mod' t (n ^ r), low_dig n _ _ _ _ hn (by omega : b - 1 < r)]

/-- two tuple codes below n^r with the same digits 1..r are equal -/
theorem dig_ext (n : ℕ) (hn : 0 < n) : ∀ (r s t : ℕ), s < n ^ r → t < n ^ r →
    (∀ b : ℕ, 1 ≤ b → b ≤ r →
      PEqualNP.UniformTemplate.dig n s b = PEqualNP.UniformTemplate.dig n t b) → s = t
  | 0, s, t, hs, ht, _ => by
    simp only [pow_zero, Nat.lt_one_iff] at hs ht
    rw [hs, ht]
  | r + 1, s, t, hs, ht, h => by
    have hP : 0 < n ^ r := Nat.pow_pos hn
    have ih := dig_ext n hn r (s % n ^ r) (t % n ^ r) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) (by
      intro b hb1 hbr
      rw [dig_mod n r s b hn hb1 hbr, dig_mod n r t b hn hb1 hbr]
      exact h b hb1 (by omega))
    have htop := h (r + 1) (by omega) (Nat.le_refl _)
    unfold PEqualNP.UniformTemplate.dig at htop
    simp only [Nat.add_sub_cancel] at htop
    have es := Nat.mod_pow_succ (x := s) (b := n) (k := r)
    have et := Nat.mod_pow_succ (x := t) (b := n) (k := r)
    rw [Nat.mod_eq_of_lt hs] at es
    rw [Nat.mod_eq_of_lt ht] at et
    rw [es, et, ih, htop]

/-- setDig commutes with reducing modulo n^r, for a digit among 1..r -/
theorem setDig_mod (n r t a v : ℕ) (hn : 0 < n) (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    PEqualNP.UniformTemplate.setDig n (t % n ^ r) a v
      = PEqualNP.UniformTemplate.setDig n t a v % n ^ r := by
  apply dig_ext n hn r _ _
    (setDig_lt n r _ a v (Nat.mod_lt _ (Nat.pow_pos hn)) ha1 har hv) (Nat.mod_lt _ (Nat.pow_pos hn))
  intro b hb1 hbr
  rw [dig_mod n r _ b hn hb1 hbr, dig_setDig _ _ _ _ _ hv, dig_setDig _ _ _ _ _ hv,
    dig_mod n r t b hn hb1 hbr]

/-- the existential r-pebble game on tuple codes: Duplicator keeps a proper colouring of the pebbled entries (the desk row L-lib-25380 shape, one-sided, target three colours) -/
def Pass (r n m : ℕ) : Prop :=
  ∃ W : ℕ → ℕ → Prop,
    (∀ t c : ℕ, W t c → t < n ^ r ∧ c < 3 ^ r) ∧
    (∀ t c : ℕ, W t c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
       (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))) ∧
    (∀ t c : ℕ, W t c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ x : ℕ, x < 3 ∧ W (PEqualNP.UniformTemplate.setDig n t a v) (PEqualNP.UniformTemplate.setDig 3 c a x)) ∧
    (∃ t c : ℕ, W t c)

/-- four pebbles refute four mutually adjacent vertices: pebble them one by one, four different colours below 3 are needed -/
theorem k4 (r n m : ℕ) (f : ℕ → ℕ) (hr : 4 ≤ r) (hf : ∀ i : ℕ, i < 4 → f i < n)
    (hadj : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → PEqualNP.UniformTemplate.adj m (f i) (f j) = true) :
    ¬ Pass r n m := by
  rintro ⟨W, _, h2, h3, t0, c0, h4⟩
  obtain ⟨x1, _, w1⟩ := h3 t0 c0 h4 1 (f 0) (by omega) (by omega) (hf 0 (by omega))
  obtain ⟨x2, _, w2⟩ := h3 _ _ w1 2 (f 1) (by omega) (by omega) (hf 1 (by omega))
  obtain ⟨x3, _, w3⟩ := h3 _ _ w2 3 (f 2) (by omega) (by omega) (hf 2 (by omega))
  obtain ⟨x4, _, w4⟩ := h3 _ _ w3 4 (f 3) (by omega) (by omega) (hf 3 (by omega))
  have d : ∀ b : ℕ, 1 ≤ b → b ≤ 4 →
      PEqualNP.UniformTemplate.dig n
        (PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n
          (PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t0 1 (f 0)) 2 (f 1)) 3 (f 2)) 4 (f 3)) b
        = f (b - 1) := by
    intro b hb1 hb4
    rw [dig_setDig _ _ _ _ _ (hf 3 (by omega)), dig_setDig _ _ _ _ _ (hf 2 (by omega)),
      dig_setDig _ _ _ _ _ (hf 1 (by omega)), dig_setDig _ _ _ _ _ (hf 0 (by omega))]
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases hb with e | e | e | e <;> subst e <;> simp
  have ne : ∀ a b : ℕ, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 → a ≠ b →
      PEqualNP.UniformTemplate.dig 3 (PEqualNP.UniformTemplate.setDig 3 (PEqualNP.UniformTemplate.setDig 3
          (PEqualNP.UniformTemplate.setDig 3 (PEqualNP.UniformTemplate.setDig 3 c0 1 x1) 2 x2) 3 x3) 4 x4) a
        ≠ PEqualNP.UniformTemplate.dig 3 (PEqualNP.UniformTemplate.setDig 3 (PEqualNP.UniformTemplate.setDig 3
          (PEqualNP.UniformTemplate.setDig 3 (PEqualNP.UniformTemplate.setDig 3 c0 1 x1) 2 x2) 3 x3) 4 x4) b := by
    intro a b ha1 ha4 hb1 hb4 hab
    have h5 := (h2 _ _ w4 a b ha1 (by omega) hb1 (by omega)).2
    rw [d a ha1 ha4, d b hb1 hb4] at h5
    exact h5 (hadj _ _ (by omega) (by omega) (by omega))
  have l : ∀ a : ℕ, PEqualNP.UniformTemplate.dig 3 (PEqualNP.UniformTemplate.setDig 3 (PEqualNP.UniformTemplate.setDig 3
          (PEqualNP.UniformTemplate.setDig 3 (PEqualNP.UniformTemplate.setDig 3 c0 1 x1) 2 x2) 3 x3) 4 x4) a < 3 :=
    fun a => Nat.mod_lt _ (by norm_num)
  have n12 := ne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have n13 := ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have n14 := ne 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have n23 := ne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have n24 := ne 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have n34 := ne 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have l1 := l 1
  have l2 := l 2
  have l3 := l 3
  have l4 := l 4
  omega

/-- the test as the row records it (nonempty clause first) is the same family W as Pass above -/
theorem toP {r n m : ℕ} (h : ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))) : Pass r n m := by
  obtain ⟨W, h4, h1, h2, h3⟩ := h
  exact ⟨W, h1, h2, h3, h4⟩

theorem ofP {r n m : ℕ} (h : Pass r n m) : ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k)) := by
  obtain ⟨W, h1, h2, h3, h4⟩ := h
  exact ⟨W, h4, h1, h2, h3⟩

end PEqualNP.Outside.L_lib_25499_aux

theorem PEqualNP.Outside.L_lib_25499 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), 4 ≤ r →
    (∃ x : Fin 4 → ℕ, (∀ i, x i < n) ∧ ∀ i j, i ≠ j → PEqualNP.UniformTemplate.adj m (x i) (x j) = true) →
    ¬ Passes r n m := by
  intro Passes r n m hr hx hP
  obtain ⟨x, hx1, hx2⟩ := hx
  refine PEqualNP.Outside.L_lib_25499_aux.k4 r n m (fun i => if h : i < 4 then x ⟨i, h⟩ else 0) hr ?_ ?_ (PEqualNP.Outside.L_lib_25499_aux.toP hP)
  · intro i hi
    simp only [dif_pos hi]
    exact hx1 _
  · intro i j hi hj hij
    simp only [dif_pos hi, dif_pos hj]
    exact hx2 _ _ (fun e => hij (congrArg Fin.val e))
