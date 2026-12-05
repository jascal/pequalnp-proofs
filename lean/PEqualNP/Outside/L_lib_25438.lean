import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25438_aux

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

/-- a base-3 digit below position b is not changed by reducing modulo 3^b -/
theorem mod_pow_dig (a b j : ℕ) (hj : j < b) : (a % 3 ^ b) / 3 ^ j % 3 = a / 3 ^ j % 3 := by
  have e : 3 ^ b * (a / 3 ^ b) = 3 ^ j * (3 * (3 ^ (b - j - 1) * (a / 3 ^ b))) := by
    have e2 : 3 ^ b = 3 ^ j * (3 * 3 ^ (b - j - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [e2]
    ring
  conv_rhs => rw [← Nat.mod_add_div a (3 ^ b), e,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.add_mul_mod_self_left]

/-- pushing a digit x below a code w: digit 0 is x and digit j is the old digit j - 1 -/
theorem push_dig (w x b j : ℕ) (hx : x < 3) (hj : j < b) :
    ((3 * w + x) % 3 ^ b) / 3 ^ j % 3 = if j = 0 then x else w / 3 ^ (j - 1) % 3 := by
  rw [mod_pow_dig _ _ _ hj]
  by_cases h0 : j = 0
  · subst h0
    simp only [pow_zero, Nat.div_one, ite_true]
    omega
  · simp only [h0, ite_false]
    have e : 3 ^ j = 3 * 3 ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e, ← Nat.div_div_eq_div_mul]
    have e2 : (3 * w + x) / 3 = w := by omega
    rw [e2]

/-- the window code after i vertices: the last b colours, newest lowest -/
def win (col : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (3 * win col b i + col i) % 3 ^ b

theorem win_dig (col : ℕ → ℕ) (b : ℕ) (h : ∀ u, col u < 3) :
    ∀ i j : ℕ, j < b → j + 1 ≤ i → win col b i / 3 ^ j % 3 = col (i - 1 - j)
  | 0, j, _, hji => absurd hji (by omega)
  | i + 1, j, hj, hji => by
    show ((3 * win col b i + col i) % 3 ^ b) / 3 ^ j % 3 = col (i + 1 - 1 - j)
    rw [push_dig _ _ _ _ (h i) hj]
    by_cases h0 : j = 0
    · subst h0
      simp
    · simp only [h0, ite_false]
      rw [win_dig col b h i (j - 1) (by omega) (by omega)]
      congr 1
      omega

/-- the sweep step over a symmetric loopless relation A read in label order with a window of B colours -/
def stepG (A : ℕ → ℕ → Bool) (B n : ℕ) : ℕ × ℕ → ℕ × ℕ → Prop := fun s t =>
  s.1 < n ∧ t.1 = s.1 + 1 ∧
    ∃ x : ℕ, x < 3 ∧
      (∀ j : ℕ, j < B → j + 1 ≤ s.1 → A (s.1 - 1 - j) s.1 = true → s.2 / 3 ^ j % 3 ≠ x) ∧
      t.2 = (3 * s.2 + x) % 3 ^ B

theorem sweep_bound (A : ℕ → ℕ → Bool) (B n : ℕ) :
    ∀ s : ℕ × ℕ, Relation.ReflTransGen (stepG A B n) (0, 0) s → s.1 ≤ n ∧ s.2 < 3 ^ B := by
  intro s hs
  induction hs with
  | refl => exact ⟨Nat.zero_le n, Nat.pow_pos (by norm_num)⟩
  | tail _ hbc _ =>
    obtain ⟨h1, h2, x, _, _, h3⟩ := hbc
    refine ⟨by omega, ?_⟩
    rw [h3]
    exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))

/-- the sweep reaches the end exactly when the relation has a proper colouring in three colours on the labels below n,
    provided related labels are at most B apart -/
theorem sweep_iff (A : ℕ → ℕ → Bool) (B n : ℕ)
    (Asymm : ∀ p q : ℕ, A p q = A q p) (Airr : ∀ p : ℕ, A p p = false)
    (band : ∀ p q : ℕ, p < n → q < n → A p q = true → p ≤ q + B) :
    (∃ w : ℕ, Relation.ReflTransGen (stepG A B n) (0, 0) (n, w)) ↔
      ∃ c : ℕ → Fin 3, ∀ p q : ℕ, p < n → q < n → A p q = true → c p ≠ c q := by
  constructor
  · rintro ⟨w, hw⟩
    have key : ∀ s : ℕ × ℕ, Relation.ReflTransGen (stepG A B n) (0, 0) s →
        ∃ col : ℕ → Fin 3,
          (∀ u v : ℕ, u < s.1 → v < s.1 → A u v = true → col u ≠ col v) ∧
          (∀ j : ℕ, j < B → j + 1 ≤ s.1 → s.2 / 3 ^ j % 3 = (col (s.1 - 1 - j)).val) := by
      intro s hs
      induction hs with
      | refl =>
        exact ⟨fun _ => 0, fun u v hu => absurd hu (Nat.not_lt_zero u),
          fun j _ hj => absurd hj (by show ¬ (j + 1 ≤ 0); omega)⟩
      | @tail s t _ hst ih =>
        obtain ⟨col, hprop, hdig⟩ := ih
        obtain ⟨h1, h2, x, hx, hcond, h3⟩ := hst
        have newedge : ∀ u : ℕ, u < s.1 → A u s.1 = true → col u ≠ ⟨x, hx⟩ := by
          intro u hu hadj heq
          have hb : s.1 ≤ u + B := by
            apply band s.1 u h1 (by omega)
            rw [Asymm]; exact hadj
          have e : s.1 - 1 - (s.1 - 1 - u) = u := by omega
          have hadj2 : A (s.1 - 1 - (s.1 - 1 - u)) s.1 = true := by
            rw [e]; exact hadj
          have := hcond (s.1 - 1 - u) (by omega) (by omega) hadj2
          rw [hdig (s.1 - 1 - u) (by omega) (by omega), e, heq] at this
          exact this rfl
        refine ⟨fun u => if u = s.1 then ⟨x, hx⟩ else col u, ?_, ?_⟩
        · intro u v hu hv hadj heq
          rw [h2] at hu hv
          by_cases a1 : u = s.1
          · by_cases a2 : v = s.1
            · rw [a1, a2, Airr] at hadj
              exact Bool.noConfusion hadj
            · simp only [a1, a2, ite_true, ite_false] at heq
              rw [a1, Asymm] at hadj
              exact newedge v (by omega) hadj heq.symm
          · by_cases a2 : v = s.1
            · simp only [a1, a2, ite_true, ite_false] at heq
              rw [a2] at hadj
              exact newedge u (by omega) hadj heq
            · simp only [a1, a2, ite_false] at heq
              exact hprop u v (by omega) (by omega) hadj heq
        · intro j hj hjt
          rw [h2] at hjt
          rw [h3, push_dig _ _ _ _ hx hj, h2]
          by_cases h0 : j = 0
          · subst h0
            simp
          · have e1 : s.1 + 1 - 1 - j ≠ s.1 := by omega
            have e2 : s.1 - 1 - (j - 1) = s.1 + 1 - 1 - j := by omega
            simp only [h0, e1, ite_false, hdig (j - 1) (by omega) (by omega), e2]
    obtain ⟨col, hprop, _⟩ := key (n, w) hw
    exact ⟨col, hprop⟩
  · rintro ⟨c, hc⟩
    have hlt : ∀ u, (fun u => (c u).val) u < 3 := fun u => (c u).isLt
    have reach : ∀ i : ℕ, i ≤ n →
        Relation.ReflTransGen (stepG A B n) (0, 0) (i, win (fun u => (c u).val) B i) := by
      intro i
      induction i with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ i ih =>
        intro hi
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        refine ⟨by show i < n; omega, rfl, (c i).val, (c i).isLt, ?_, rfl⟩
        intro j hj hji hadj
        show win (fun u => (c u).val) B i / 3 ^ j % 3 ≠ (c i).val
        rw [win_dig _ B hlt i j hj hji]
        have hadj' : A (i - 1 - j) i = true := hadj
        exact fun e => hc (i - 1 - j) i (by omega) (by omega) hadj' (Fin.ext e)
    exact ⟨_, reach n (Nat.le_refl n)⟩

end PEqualNP.Outside.L_lib_25438_aux

theorem PEqualNP.Outside.L_lib_25438 : ∀ (b n m : ℕ), 1 ≤ n →
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → u ≤ v + b) →
  let step : ℕ × ℕ → ℕ × ℕ → Prop := fun s t =>
    s.1 < n ∧ t.1 = s.1 + 1 ∧
    ∃ x : ℕ, x < 3 ∧
      (∀ j : ℕ, j < b → j + 1 ≤ s.1 →
        PEqualNP.UniformTemplate.adj m (s.1 - 1 - j) s.1 = true → s.2 / 3 ^ j % 3 ≠ x) ∧
      t.2 = (3 * s.2 + x) % 3 ^ b
  ((∀ s : ℕ × ℕ, Relation.ReflTransGen step (0, 0) s → s.1 ≤ n ∧ s.2 < 3 ^ b) ∧
   (PEqualNP.UniformTemplate.threeCol n m = true ↔ ∃ w : ℕ, Relation.ReflTransGen step (0, 0) (n, w))) := by
  intro b n m hn band step
  have hstep : step = L_lib_25438_aux.stepG
      (fun p q => PEqualNP.UniformTemplate.adj m p q) b n := rfl
  rw [hstep]
  refine ⟨L_lib_25438_aux.sweep_bound _ _ _, ?_⟩
  rw [L_lib_25438_aux.threeCol_iff]
  exact (L_lib_25438_aux.sweep_iff _ _ _ (fun p q => L_lib_25438_aux.adj_symm m p q)
    (fun p => L_lib_25438_aux.adj_irrefl m p) band).symm
