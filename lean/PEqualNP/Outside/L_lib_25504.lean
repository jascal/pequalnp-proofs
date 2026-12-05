import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25504_aux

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

/-- a three-colourable graph on at least one vertex is never refuted: Duplicator answers with a fixed colouring -/
theorem sound (r n m : ℕ) (hn : 1 ≤ n) (h : PEqualNP.UniformTemplate.threeCol n m = true) :
    Pass r n m := by
  obtain ⟨col, hcol⟩ := (threeCol_iff n m).mp h
  refine ⟨fun t c => t < n ^ r ∧ c < 3 ^ r ∧ ∀ a : ℕ, 1 ≤ a → a ≤ r →
    PEqualNP.UniformTemplate.dig 3 c a = (col (PEqualNP.UniformTemplate.dig n t a)).val, ?_, ?_, ?_, ?_⟩
  · intro t c hW
    exact ⟨hW.1, hW.2.1⟩
  · intro t c hW a b ha1 har hb1 hbr
    have hda : PEqualNP.UniformTemplate.dig n t a < n := Nat.mod_lt _ hn
    have hdb : PEqualNP.UniformTemplate.dig n t b < n := Nat.mod_lt _ hn
    refine ⟨fun e => by rw [hW.2.2 a ha1 har, hW.2.2 b hb1 hbr, e], fun hadj e => ?_⟩
    rw [hW.2.2 a ha1 har, hW.2.2 b hb1 hbr] at e
    exact hcol _ _ hda hdb hadj (Fin.ext e)
  · intro t c hW a v ha1 har hv
    refine ⟨(col v).val, (col v).isLt, setDig_lt n r t a v hW.1 ha1 har hv,
      setDig_lt 3 r c a _ hW.2.1 ha1 har (col v).isLt, ?_⟩
    intro b hb1 hbr
    rw [dig_setDig 3 c a _ b (col v).isLt, dig_setDig n t a v b hv]
    by_cases hb : b - 1 = a - 1
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact hW.2.2 b hb1 hbr
  · refine ⟨0, enc (fun _ => (col 0).val) r, Nat.pow_pos hn,
      enc_lt _ (fun _ => (col 0).isLt) r, ?_⟩
    intro a ha1 har
    unfold PEqualNP.UniformTemplate.dig
    rw [enc_dig _ (fun _ => (col 0).isLt) r (a - 1) (by omega)]
    simp

/-- in a winning family every tuple below n^r has an answer: place the entries of s one at a time -/
theorem reach (r n : ℕ) (W : ℕ → ℕ → Prop)
    (h1 : ∀ t c : ℕ, W t c → t < n ^ r ∧ c < 3 ^ r)
    (h3 : ∀ t c : ℕ, W t c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ x : ℕ, x < 3 ∧
      W (PEqualNP.UniformTemplate.setDig n t a v) (PEqualNP.UniformTemplate.setDig 3 c a x))
    (h4 : ∃ t c : ℕ, W t c) : ∀ s : ℕ, s < n ^ r → ∃ c : ℕ, W s c := by
  intro s hs
  obtain ⟨t0, c0, h40⟩ := h4
  rcases Nat.eq_zero_or_pos n with e | hn
  · subst e
    have ht := (h1 t0 c0 h40).1
    cases r with
    | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at hs ht
      rw [ht] at h40
      rw [hs]
      exact ⟨c0, h40⟩
    | succ r => simp at hs
  · have key : ∀ j : ℕ, j ≤ r → ∃ t c : ℕ, W t c ∧ ∀ a : ℕ, 1 ≤ a → a ≤ j →
        PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n s a := by
      intro j
      induction j with
      | zero => intro _; exact ⟨t0, c0, h40, fun a h1 h0 => by omega⟩
      | succ j ih =>
        intro hj
        obtain ⟨t, c, hW, hd⟩ := ih (by omega)
        have hv : PEqualNP.UniformTemplate.dig n s (j + 1) < n := Nat.mod_lt _ hn
        obtain ⟨x, _, hW'⟩ := h3 t c hW (j + 1) _ (by omega) hj hv
        refine ⟨_, _, hW', ?_⟩
        intro a ha1 haj
        rw [dig_setDig n t (j + 1) _ a hv]
        by_cases e : a - 1 = j + 1 - 1
        · rw [if_pos e]
          congr 1
          omega
        · rw [if_neg e]
          exact hd a ha1 (by omega)
    obtain ⟨t, c, hW, hd⟩ := key r (Nat.le_refl _)
    have e := dig_ext n hn r t s (h1 t c hW).1 hs hd
    rw [e] at hW
    exact ⟨c, hW⟩

/-- a back-and-forth relation (only its range, pattern, back and nonempty clauses) carries a winning family across -/
theorem transfer (r n m m' : ℕ) (Z : ℕ → ℕ → Prop)
    (z1 : ∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r)
    (z2 : ∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔
          PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
        PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b)
          = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b)))
    (z4 : ∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧
      Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w))
    (z5 : ∃ s t : ℕ, Z s t) (h : Pass r n m) : Pass r n m' := by
  obtain ⟨W, h1, h2, h3, h4⟩ := h
  obtain ⟨s0, t0, hz⟩ := z5
  obtain ⟨c0, hc0⟩ := reach r n W h1 h3 h4 s0 (z1 s0 t0 hz).1
  refine ⟨fun t c => ∃ s : ℕ, Z s t ∧ W s c, ?_, ?_, ?_, ⟨t0, c0, s0, hz, hc0⟩⟩
  · rintro t c ⟨s, hZ, hW⟩
    exact ⟨(z1 s t hZ).2, (h1 s c hW).2⟩
  · rintro t c ⟨s, hZ, hW⟩ a b ha1 har hb1 hbr
    obtain ⟨p1, p2⟩ := z2 s t hZ a b ha1 har hb1 hbr
    obtain ⟨q1, q2⟩ := h2 s c hW a b ha1 har hb1 hbr
    exact ⟨fun e => q1 (p1.mpr e), fun e => q2 (p2.trans e)⟩
  · rintro t c ⟨s, hZ, hW⟩ a w ha1 har hw
    obtain ⟨v, hv, hZ'⟩ := z4 s t hZ a w ha1 har hw
    obtain ⟨x, hx, hW'⟩ := h3 s c hW a v ha1 har hv
    exact ⟨x, hx, _, hZ', hW'⟩

/-- both directions -/
theorem backforth (r n m m' : ℕ) (Z : ℕ → ℕ → Prop)
    (z1 : ∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r)
    (z2 : ∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔
          PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
        PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b)
          = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b)))
    (z3 : ∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧
      Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w))
    (z4 : ∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧
      Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w))
    (z5 : ∃ s t : ℕ, Z s t) : Pass r n m ↔ Pass r n m' := by
  constructor
  · exact transfer r n m m' Z z1 z2 z4 z5
  · refine transfer r n m' m (fun s t => Z t s) (fun s t h => ⟨(z1 t s h).2, (z1 t s h).1⟩) ?_ ?_ ?_
    · intro s t h a b ha1 har hb1 hbr
      obtain ⟨p1, p2⟩ := z2 t s h a b ha1 har hb1 hbr
      exact ⟨p1.symm, p2.symm⟩
    · intro s t h a w ha1 har hw
      exact z3 t s h a w ha1 har hw
    · obtain ⟨s, t, h⟩ := z5
      exact ⟨t, s, h⟩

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

end PEqualNP.Outside.L_lib_25504_aux

theorem PEqualNP.Outside.L_lib_25504 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m m' : ℕ) (Z : ℕ → ℕ → Prop), 1 ≤ n →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) →
  (∃ s t : ℕ, Z s t) →
  PEqualNP.UniformTemplate.threeCol n m = true → Passes r n m' := by
  intro Passes r n m m' Z hn z1 z2 z3 z4 z5 h
  exact PEqualNP.Outside.L_lib_25504_aux.ofP (PEqualNP.Outside.L_lib_25504_aux.transfer r n m m' Z z1 z2 z4 z5 (PEqualNP.Outside.L_lib_25504_aux.sound r n m hn h))
