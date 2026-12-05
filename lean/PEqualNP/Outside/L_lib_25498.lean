import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25498_aux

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

/-- adjacency of a pair mask is symmetric -/
theorem adj_symm (m u v : ℕ) :
    PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
  unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx
  rw [Nat.min_comm u v, Nat.max_comm u v]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [ne_comm]

/-- adjacency of a pair mask has no loop -/
theorem adj_irrefl (m u : ℕ) : PEqualNP.UniformTemplate.adj m u u = false := by
  unfold PEqualNP.UniformTemplate.adj
  simp

/-- the base-3 code of the first n values of col -/
def enc (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => enc col n + col n * 3 ^ n

theorem enc_lt (col : ℕ → ℕ) (h : ∀ u, col u < 3) : ∀ n, enc col n < 3 ^ n
  | 0 => by simp [enc]
  | n + 1 => by
    have h1 := enc_lt col h n
    have h2 : col n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (h n))
    simp only [enc, pow_succ]
    generalize col n * 3 ^ n = Q at *
    generalize 3 ^ n = P at *
    omega

theorem enc_dig (col : ℕ → ℕ) (h : ∀ u, col u < 3) :
    ∀ n u, u < n → enc col n / 3 ^ u % 3 = col u
  | 0, u, hu => absurd hu (Nat.not_lt_zero _)
  | n + 1, u, hu => by
    simp only [enc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · have e : col n * 3 ^ n = 3 ^ u * (3 * (col n * 3 ^ (n - u - 1))) := by
        have e2 : 3 ^ n = 3 ^ u * (3 * 3 ^ (n - u - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        rw [e2]
        ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.add_mul_mod_self_left]
      exact enc_dig col h n u hlt
    · subst heq
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)),
        Nat.div_eq_of_lt (enc_lt col h u), Nat.zero_add]
      exact Nat.mod_eq_of_lt (h u)

/-- threeCol of the definitions root says: some map to Fin 3 separates adjacent vertices below n.
    One direction is the content of checked row L-lib-25379 (seat-d4alg-1); proved here again from scratch. -/
theorem threeCol_iff (n m : ℕ) :
    PEqualNP.UniformTemplate.threeCol n m = true ↔
      ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n →
        PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v := by
  unfold PEqualNP.UniformTemplate.threeCol
  constructor
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨c, _, hc⟩ := h
    refine ⟨fun u => ⟨PEqualNP.UniformTemplate.dig 3 c (u + 1), Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    intro u v hu hv hadj heq
    rw [List.all_eq_true] at hc
    have h1 := hc u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    have h3 : PEqualNP.UniformTemplate.dig 3 c (u + 1) = PEqualNP.UniformTemplate.dig 3 c (v + 1) :=
      congrArg Fin.val heq
    simp [hadj, h3] at h2
  · rintro ⟨c, hc⟩
    rw [List.any_eq_true]
    have hlt : ∀ u, (fun u => (c u).val) u < 3 := fun u => (c u).isLt
    refine ⟨enc (fun u => (c u).val) n, List.mem_range.mpr (enc_lt _ hlt n), ?_⟩
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have du : PEqualNP.UniformTemplate.dig 3 (enc (fun u => (c u).val) n) (u + 1) = (c u).val := by
      unfold PEqualNP.UniformTemplate.dig
      simp only [Nat.add_sub_cancel]
      exact enc_dig _ hlt n u hu
    have dv : PEqualNP.UniformTemplate.dig 3 (enc (fun u => (c u).val) n) (v + 1) = (c v).val := by
      unfold PEqualNP.UniformTemplate.dig
      simp only [Nat.add_sub_cancel]
      exact enc_dig _ hlt n v hv
    rw [du, dv]
    by_cases ha : PEqualNP.UniformTemplate.adj m u v = true
    · have := hc u v hu hv ha
      simp [ha, Fin.val_inj, this]
    · simp [ha]

/-- the existential r-pebble game on tuple codes: Duplicator keeps a proper colouring of the pebbled entries (the desk row L-lib-25380 shape, one-sided, target three colours) -/
def Pass (r n m : ℕ) : Prop :=
  ∃ W : ℕ → ℕ → Prop,
    (∀ t c : ℕ, W t c → t < n ^ r ∧ c < 3 ^ r) ∧
    (∀ t c : ℕ, W t c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
       (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))) ∧
    (∀ t c : ℕ, W t c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ x : ℕ, x < 3 ∧ W (PEqualNP.UniformTemplate.setDig n t a v) (PEqualNP.UniformTemplate.setDig 3 c a x)) ∧
    (∃ t c : ℕ, W t c)

theorem avoid2 (p q : ℕ) : ∃ x : ℕ, x < 3 ∧ x ≠ p ∧ x ≠ q := by
  by_cases h0 : 0 ≠ p ∧ 0 ≠ q
  · exact ⟨0, by norm_num, h0.1, h0.2⟩
  · by_cases h1 : 1 ≠ p ∧ 1 ≠ q
    · exact ⟨1, by norm_num, h1.1, h1.2⟩
    · refine ⟨2, by norm_num, ?_, ?_⟩ <;> omega

/-- the proper-colouring clause for a pair (tuple code, colour code) -/
def Hom (r n m t c : ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b →
        PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) = true →
        PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))

/-- a colour for the moved pebble that fits every other pebble keeps the clause (any r) -/
theorem hom_move (r n m t c a v x : ℕ) (h : Hom r n m t c) (hv : v < n) (hx : x < 3) (ha1 : 1 ≤ a)
    (R : ∀ b : ℕ, 1 ≤ b → b ≤ r → b ≠ a →
      (PEqualNP.UniformTemplate.dig n t b = v → x = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj m v (PEqualNP.UniformTemplate.dig n t b) = true →
        x ≠ PEqualNP.UniformTemplate.dig 3 c b)) :
    Hom r n m (PEqualNP.UniformTemplate.setDig n t a v) (PEqualNP.UniformTemplate.setDig 3 c a x) := by
  intro p q hp1 hpr hq1 hqr
  rw [dig_setDig n t a v p hv, dig_setDig n t a v q hv, dig_setDig 3 c a x p hx, dig_setDig 3 c a x q hx]
  by_cases ep : p - 1 = a - 1 <;> by_cases eq : q - 1 = a - 1
  · rw [if_pos ep, if_pos eq, if_pos ep, if_pos eq]
    exact ⟨fun _ => rfl, fun hadj => by rw [adj_irrefl] at hadj; exact absurd hadj (by decide)⟩
  · rw [if_pos ep, if_neg eq, if_pos ep, if_neg eq]
    obtain ⟨r1, r2⟩ := R q hq1 hqr (by omega)
    exact ⟨fun e => r1 e.symm, r2⟩
  · rw [if_neg ep, if_pos eq, if_neg ep, if_pos eq]
    obtain ⟨r1, r2⟩ := R p hp1 hpr (by omega)
    exact ⟨fun e => (r1 e).symm, fun hadj e => r2 (by rw [adj_symm]; exact hadj) e.symm⟩
  · rw [if_neg ep, if_neg eq, if_neg ep, if_neg eq]
    exact h p q hp1 hpr hq1 hqr

/-- with at most three pebbles nothing is ever refuted: the moved pebble meets at most two others -/
theorem trivial3 (r n m : ℕ) (hr : r ≤ 3) (hn : 1 ≤ n) : Pass r n m := by
  refine ⟨fun t c => t < n ^ r ∧ c < 3 ^ r ∧ Hom r n m t c, fun t c h => ⟨h.1, h.2.1⟩,
    fun t c h => h.2.2, ?_, ⟨0, 0, Nat.pow_pos hn, Nat.pow_pos (by norm_num), ?_⟩⟩
  · rintro t c ⟨ht, hc, h⟩ a v ha1 har hv
    have key : ∃ x : ℕ, x < 3 ∧ ∀ b : ℕ, 1 ≤ b → b ≤ r → b ≠ a →
        (PEqualNP.UniformTemplate.dig n t b = v → x = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m v (PEqualNP.UniformTemplate.dig n t b) = true →
          x ≠ PEqualNP.UniformTemplate.dig 3 c b) := by
      by_cases hex : ∃ b0 : ℕ, 1 ≤ b0 ∧ b0 ≤ r ∧ PEqualNP.UniformTemplate.dig n t b0 = v
      · obtain ⟨b0, h01, h0r, e0⟩ := hex
        refine ⟨PEqualNP.UniformTemplate.dig 3 c b0, Nat.mod_lt _ (by norm_num), ?_⟩
        intro b hb1 hbr _
        obtain ⟨q1, q2⟩ := h b0 b h01 h0r hb1 hbr
        exact ⟨fun e => q1 (e0.trans e.symm), fun hadj => q2 (by rw [e0]; exact hadj)⟩
      · obtain ⟨x, hx, n1, n2⟩ := avoid2
          (PEqualNP.UniformTemplate.dig 3 c (if a = 1 then 2 else 1))
          (PEqualNP.UniformTemplate.dig 3 c (if a = 3 then 2 else 3))
        refine ⟨x, hx, ?_⟩
        intro b hb1 hbr hba
        refine ⟨fun e => absurd ⟨b, hb1, hbr, e⟩ hex, fun _ => ?_⟩
        have hb : b = (if a = 1 then 2 else 1) ∨ b = (if a = 3 then 2 else 3) := by
          split_ifs <;> omega
        rcases hb with e | e
        · rw [e]; exact n1
        · rw [e]; exact n2
    obtain ⟨x, hx, R⟩ := key
    exact ⟨x, hx, setDig_lt n r t a v ht ha1 har hv, setDig_lt 3 r c a x hc ha1 har hx,
      hom_move r n m t c a v x h hv hx ha1 R⟩
  · intro a b _ _ _ _
    refine ⟨fun _ => by unfold PEqualNP.UniformTemplate.dig; simp, fun hadj => ?_⟩
    have e : PEqualNP.UniformTemplate.dig n 0 a = PEqualNP.UniformTemplate.dig n 0 b := by
      unfold PEqualNP.UniformTemplate.dig
      simp
    rw [e, adj_irrefl] at hadj
    exact absurd hadj (by decide)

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

end PEqualNP.Outside.L_lib_25498_aux

theorem PEqualNP.Outside.L_lib_25498 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), r ≤ 3 → 1 ≤ n → Passes r n m := by
  intro Passes r n m hr hn
  exact PEqualNP.Outside.L_lib_25498_aux.ofP (PEqualNP.Outside.L_lib_25498_aux.trivial3 r n m hr hn)
