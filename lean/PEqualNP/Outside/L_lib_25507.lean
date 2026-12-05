import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25507_aux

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

/-- from the tuple form to the textbook form: a family of colourings of at most r vertices, closed under restriction,
    in which every member with fewer than r vertices extends to any further vertex -/
theorem family_of_pass (r n m : ℕ) (hn : 1 ≤ n) (h : Pass r n m) :
    ∃ H : Finset ℕ → (ℕ → ℕ) → Prop,
      (∃ col : ℕ → ℕ, H ∅ col) ∧
      (∀ (S S' : Finset ℕ) (col : ℕ → ℕ), H S col → S' ⊆ S → H S' col) ∧
      (∀ (S : Finset ℕ) (col : ℕ → ℕ), H S col → (∀ u ∈ S, u < n ∧ col u < 3) ∧
        ∀ u ∈ S, ∀ v ∈ S, PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v) ∧
      (∀ (S : Finset ℕ) (col : ℕ → ℕ), H S col → S.card < r → ∀ v : ℕ, v < n →
        ∃ col' : ℕ → ℕ, (∀ u ∈ S, col' u = col u) ∧ H (insert v S) col') := by
  obtain ⟨W, _, h2, h3, t0, c0, h4⟩ := h
  refine ⟨fun S col => ∃ t c : ℕ, W t c ∧ ∀ u ∈ S, ∃ a : ℕ, 1 ≤ a ∧ a ≤ r ∧
    PEqualNP.UniformTemplate.dig n t a = u ∧ PEqualNP.UniformTemplate.dig 3 c a = col u, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => 0, t0, c0, h4, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  · rintro S S' col ⟨t, c, hW, hc⟩ hsub
    exact ⟨t, c, hW, fun u hu => hc u (hsub hu)⟩
  · rintro S col ⟨t, c, hW, hc⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨a, _, _, e1, e2⟩ := hc u hu
      exact ⟨e1 ▸ Nat.mod_lt _ hn, e2 ▸ Nat.mod_lt _ (by norm_num)⟩
    · intro u hu v hv hadj
      obtain ⟨a, ha1, har, e1, e2⟩ := hc u hu
      obtain ⟨b, hb1, hbr, e3, e4⟩ := hc v hv
      have h5 := (h2 t c hW a b ha1 har hb1 hbr).2
      rw [e1, e3, e2, e4] at h5
      exact h5 hadj
  · rintro S col ⟨t, c, hW, hc⟩ hcard v hv
    by_cases hvS : v ∈ S
    · exact ⟨col, fun _ _ => rfl, by rw [Finset.insert_eq_of_mem hvS]; exact ⟨t, c, hW, hc⟩⟩
    · choose p hp1 hpr hpd hpc using hc
      have hfree : ∃ a : ℕ, a ∈ Finset.Icc 1 r ∧ a ∉ S.attach.image (fun u => p u.1 u.2) := by
        by_contra hcon
        have hsub : Finset.Icc 1 r ⊆ S.attach.image (fun u => p u.1 u.2) := by
          intro a ha
          by_contra hna
          exact hcon ⟨a, ha, hna⟩
        have c1 := Finset.card_le_card hsub
        have c2 := Finset.card_image_le (s := S.attach) (f := fun u => p u.1 u.2)
        rw [Nat.card_Icc] at c1
        rw [Finset.card_attach] at c2
        omega
      obtain ⟨a, haI, haP⟩ := hfree
      rw [Finset.mem_Icc] at haI
      have hpa : ∀ (u : ℕ) (hu : u ∈ S), p u hu ≠ a := by
        intro u hu e
        exact haP (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, e⟩)
      obtain ⟨x, hx, hW'⟩ := h3 t c hW a v haI.1 haI.2 hv
      refine ⟨fun u => if u = v then x else col u, ?_, _, _, hW', ?_⟩
      · intro u hu
        have : u ≠ v := fun e => hvS (e ▸ hu)
        simp [this]
      · intro u hu
        rw [Finset.mem_insert] at hu
        by_cases huv : u = v
        · refine ⟨a, haI.1, haI.2, ?_, ?_⟩
          · rw [dig_setDig n t a v a hv, if_pos rfl, huv]
          · rw [dig_setDig 3 c a x a hx, if_pos rfl]
            show x = (if u = v then x else col u)
            rw [if_pos huv]
        · have huS : u ∈ S := hu.resolve_left huv
          have hb := hpa u huS
          have hb1 := hp1 u huS
          refine ⟨p u huS, hb1, hpr u huS, ?_, ?_⟩
          · rw [dig_setDig n t a v _ hv, if_neg (by omega)]
            exact hpd u huS
          · rw [dig_setDig 3 c a x _ hx, if_neg (by omega)]
            show _ = (if u = v then x else col u)
            rw [if_neg huv]
            exact hpc u huS

/-- from the textbook form back to the tuple form: the vertex set of a tuple is the image of its r entries -/
theorem pass_of_family (r n m : ℕ) (hn : 1 ≤ n) (H : Finset ℕ → (ℕ → ℕ) → Prop)
    (hi : ∃ col : ℕ → ℕ, H ∅ col)
    (hii : ∀ (S S' : Finset ℕ) (col : ℕ → ℕ), H S col → S' ⊆ S → H S' col)
    (hiii : ∀ (S : Finset ℕ) (col : ℕ → ℕ), H S col → (∀ u ∈ S, u < n ∧ col u < 3) ∧
      ∀ u ∈ S, ∀ v ∈ S, PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v)
    (hiv : ∀ (S : Finset ℕ) (col : ℕ → ℕ), H S col → S.card < r → ∀ v : ℕ, v < n →
      ∃ col' : ℕ → ℕ, (∀ u ∈ S, col' u = col u) ∧ H (insert v S) col') : Pass r n m := by
  refine ⟨fun t c => t < n ^ r ∧ c < 3 ^ r ∧ ∃ col : ℕ → ℕ,
    H ((Finset.Icc 1 r).image (PEqualNP.UniformTemplate.dig n t)) col ∧
    ∀ a : ℕ, 1 ≤ a → a ≤ r → PEqualNP.UniformTemplate.dig 3 c a = col (PEqualNP.UniformTemplate.dig n t a),
    fun t c h => ⟨h.1, h.2.1⟩, ?_, ?_, ?_⟩
  · rintro t c ⟨_, _, col, hH, hcol⟩ a b ha1 har hb1 hbr
    have ma : PEqualNP.UniformTemplate.dig n t a ∈ (Finset.Icc 1 r).image (PEqualNP.UniformTemplate.dig n t) :=
      Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, har⟩, rfl⟩
    have mb : PEqualNP.UniformTemplate.dig n t b ∈ (Finset.Icc 1 r).image (PEqualNP.UniformTemplate.dig n t) :=
      Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨hb1, hbr⟩, rfl⟩
    rw [hcol a ha1 har, hcol b hb1 hbr]
    exact ⟨fun e => by rw [e], fun hadj => (hiii _ _ hH).2 _ ma _ mb hadj⟩
  · rintro t c ⟨ht, hc, col, hH, hcol⟩ a v ha1 har hv
    have haI : a ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨ha1, har⟩
    have hsub : ((Finset.Icc 1 r).erase a).image (PEqualNP.UniformTemplate.dig n t)
        ⊆ (Finset.Icc 1 r).image (PEqualNP.UniformTemplate.dig n t) :=
      Finset.image_subset_image (Finset.erase_subset _ _)
    have hH' := hii _ _ col hH hsub
    have hcard : (((Finset.Icc 1 r).erase a).image (PEqualNP.UniformTemplate.dig n t)).card < r := by
      have c1 := Finset.card_image_le (s := (Finset.Icc 1 r).erase a) (f := PEqualNP.UniformTemplate.dig n t)
      rw [Finset.card_erase_of_mem haI, Nat.card_Icc] at c1
      omega
    obtain ⟨col', hagree, hH''⟩ := hiv _ col hH' hcard v hv
    have hx : col' v < 3 := ((hiii _ _ hH'').1 v (Finset.mem_insert_self _ _)).2
    refine ⟨col' v, hx, setDig_lt n r t a v ht ha1 har hv, setDig_lt 3 r c a _ hc ha1 har hx, col', ?_, ?_⟩
    · refine hii _ _ col' hH'' ?_
      intro u hu
      obtain ⟨b, hbI, e⟩ := Finset.mem_image.mp hu
      rw [dig_setDig n t a v b hv] at e
      rw [Finset.mem_insert]
      by_cases hb : b - 1 = a - 1
      · rw [if_pos hb] at e
        exact Or.inl e.symm
      · rw [if_neg hb] at e
        refine Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨fun e2 => hb (by rw [e2]), hbI⟩, e⟩)
    · intro b hb1 hbr
      rw [dig_setDig 3 c a _ b hx, dig_setDig n t a v b hv]
      by_cases hb : b - 1 = a - 1
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb, hcol b hb1 hbr]
        refine (hagree _ (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨fun e2 => hb (by rw [e2]), ?_⟩, rfl⟩)).symm
        exact Finset.mem_Icc.mpr ⟨hb1, hbr⟩
  · obtain ⟨col0, h0⟩ := hi
    have hd0 : ∀ a : ℕ, PEqualNP.UniformTemplate.dig n 0 a = 0 := by
      intro a
      unfold PEqualNP.UniformTemplate.dig
      simp
    rcases Nat.eq_zero_or_pos r with e | hr
    · subst e
      refine ⟨0, 0, by simp, by simp, col0, ?_, fun a h1 h0' => by omega⟩
      rw [Finset.Icc_eq_empty (by omega), Finset.image_empty]
      exact h0
    · obtain ⟨col', _, hH⟩ := hiv ∅ col0 h0 (by simpa using hr) 0 hn
      have hlt : col' 0 < 3 := ((hiii _ _ hH).1 0 (Finset.mem_insert_self _ _)).2
      refine ⟨0, enc (fun _ => col' 0) r, Nat.pow_pos hn, enc_lt _ (fun _ => hlt) r, col', ?_, ?_⟩
      · refine hii _ _ col' hH ?_
        intro u hu
        obtain ⟨b, _, e⟩ := Finset.mem_image.mp hu
        rw [hd0] at e
        rw [← e]
        exact Finset.mem_insert_self _ _
      · intro a ha1 har
        rw [hd0]
        unfold PEqualNP.UniformTemplate.dig
        exact enc_dig _ (fun _ => hlt) r (a - 1) (by omega)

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

end PEqualNP.Outside.L_lib_25507_aux

theorem PEqualNP.Outside.L_lib_25507 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), 1 ≤ n →
    (Passes r n m ↔
      ∃ F : Finset ℕ → (ℕ → ℕ) → Prop,
        (∃ X f, F X f) ∧
        (∀ X f, F X f → X ⊆ Finset.range n ∧ X.card ≤ r ∧ (∀ u ∈ X, f u < 3) ∧
          ∀ u ∈ X, ∀ v ∈ X, PEqualNP.UniformTemplate.adj m u v = true → f u ≠ f v) ∧
        (∀ X f Y, F X f → Y ⊆ X → F Y f) ∧
        (∀ X f v, F X f → X.card < r → v < n → v ∉ X →
          ∃ k : ℕ, k < 3 ∧ F (insert v X) (Function.update f v k))) := by
  intro Passes r n m hn
  constructor
  · intro h
    obtain ⟨H, hi, hii, hiii, hiv⟩ := PEqualNP.Outside.L_lib_25507_aux.family_of_pass r n m hn (PEqualNP.Outside.L_lib_25507_aux.toP h)
    obtain ⟨col0, h0⟩ := hi
    refine ⟨fun X f => X.card ≤ r ∧ ∃ col : ℕ → ℕ, H X col ∧ ∀ u ∈ X, f u = col u, ?_, ?_, ?_, ?_⟩
    · exact ⟨∅, col0, by simp, col0, h0, fun _ _ => rfl⟩
    · rintro X f ⟨hc, col, hH, hf⟩
      obtain ⟨q1, q2⟩ := hiii X col hH
      refine ⟨fun u hu => Finset.mem_range.mpr (q1 u hu).1, hc, fun u hu => by rw [hf u hu]; exact (q1 u hu).2, ?_⟩
      intro u hu v hv e
      rw [hf u hu, hf v hv]
      exact q2 u hu v hv e
    · rintro X f Y ⟨hc, col, hH, hf⟩ hsub
      exact ⟨Nat.le_trans (Finset.card_le_card hsub) hc, col, hii X Y col hH hsub, fun u hu => hf u (hsub hu)⟩
    · rintro X f v ⟨hc, col, hH, hf⟩ hlt hv hnot
      obtain ⟨col', hag, hH'⟩ := hiv X col hH hlt v hv
      obtain ⟨q1, _⟩ := hiii (insert v X) col' hH'
      refine ⟨col' v, (q1 v (Finset.mem_insert_self v X)).2, ?_, col', hH', ?_⟩
      · rw [Finset.card_insert_of_notMem hnot]
        omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with e | hu'
        · subst e
          simp
        · have hne : u ≠ v := fun e => hnot (e ▸ hu')
          rw [Function.update_of_ne hne, hf u hu', hag u hu']
  · rintro ⟨F, ⟨X0, f0, h0⟩, hv, hres, hext⟩
    refine PEqualNP.Outside.L_lib_25507_aux.ofP (PEqualNP.Outside.L_lib_25507_aux.pass_of_family r n m hn F ⟨f0, hres X0 f0 ∅ h0 (Finset.empty_subset _)⟩ ?_ ?_ ?_)
    · intro S S' col hH hsub
      exact hres S col S' hH hsub
    · intro S col hH
      obtain ⟨q1, _, q3, q4⟩ := hv S col hH
      exact ⟨fun u hu => ⟨Finset.mem_range.mp (q1 hu), q3 u hu⟩, q4⟩
    · intro S col hH hlt v hvn
      by_cases hmem : v ∈ S
      · exact ⟨col, fun _ _ => rfl, by rw [Finset.insert_eq_of_mem hmem]; exact hH⟩
      · obtain ⟨k, _, hF⟩ := hext S col v hH hlt hvn hmem
        refine ⟨Function.update col v k, ?_, hF⟩
        intro u hu
        have hne : u ≠ v := fun e => hmem (e ▸ hu)
        exact Function.update_of_ne hne _ _
