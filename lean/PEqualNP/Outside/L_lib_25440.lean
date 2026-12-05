import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25440_aux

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

theorem enc_high (col : ℕ → ℕ) (h : ∀ u, col u < 3) (n u : ℕ) (hu : n ≤ u) :
    enc col n / 3 ^ u % 3 = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (enc_lt col h n) (Nat.pow_le_pow_right (by norm_num) hu))]

/-- two numbers with the same base-3 digits are equal -/
theorem dig_ext : ∀ (N a b : ℕ), a + b ≤ N → (∀ u : ℕ, a / 3 ^ u % 3 = b / 3 ^ u % 3) → a = b
  | 0, a, b, hN, _ => by omega
  | N + 1, a, b, hN, h => by
    have h0 : a % 3 = b % 3 := by simpa using h 0
    have hs : ∀ u : ℕ, (a / 3) / 3 ^ u % 3 = (b / 3) / 3 ^ u % 3 := by
      intro u
      have := h (u + 1)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    by_cases hz : a + b = 0
    · omega
    · have := dig_ext N (a / 3) (b / 3) (by omega) hs
      omega

/-- the code whose digit u is c u on the set f and 0 elsewhere -/
def fcode (n : ℕ) (f : ℕ → Prop) [DecidablePred f] (c : ℕ → ℕ) : ℕ :=
  enc (fun u => if f u then c u else 0) n

theorem fcode_dig (n : ℕ) (f : ℕ → Prop) [DecidablePred f] (c : ℕ → ℕ) (hc : ∀ u, c u < 3)
    (hf : ∀ u, f u → u < n) (u : ℕ) : fcode n f c / 3 ^ u % 3 = if f u then c u else 0 := by
  have hlt : ∀ v, (fun v => if f v then c v else 0) v < 3 := by
    intro v
    dsimp only
    split_ifs
    · exact hc v
    · norm_num
  unfold fcode
  by_cases hun : u < n
  · exact enc_dig _ hlt n u hun
  · rw [enc_high _ hlt n u (by omega)]
    have : ¬ f u := fun h => hun (hf u h)
    simp only [this, ite_false]

end PEqualNP.Outside.L_lib_25440_aux

theorem PEqualNP.Outside.L_lib_25440 : ∀ (k n m : ℕ), 1 ≤ n →
  (∀ i : ℕ, i ≤ n →
    ((Finset.range i).filter (fun u => ∃ v : ℕ, v < n ∧ i ≤ v ∧ PEqualNP.UniformTemplate.adj m u v = true)).card ≤ k) →
  let fr : ℕ → ℕ → Prop := fun i u =>
    u < i ∧ ∃ v : ℕ, v < n ∧ i ≤ v ∧ PEqualNP.UniformTemplate.adj m u v = true
  let step : ℕ × ℕ → ℕ × ℕ → Prop := fun s t =>
    s.1 < n ∧ t.1 = s.1 + 1 ∧
    ∃ x : ℕ, x < 3 ∧
      (∀ u : ℕ, u < s.1 → PEqualNP.UniformTemplate.adj m u s.1 = true → s.2 / 3 ^ u % 3 ≠ x) ∧
      (∀ u : ℕ, fr t.1 u → t.2 / 3 ^ u % 3 = if u = s.1 then x else s.2 / 3 ^ u % 3) ∧
      (∀ u : ℕ, ¬ fr t.1 u → t.2 / 3 ^ u % 3 = 0)
  ∃ R : Finset (ℕ × ℕ),
    R.card ≤ (n + 1) * 3 ^ k ∧
    (∀ s : ℕ × ℕ, Relation.ReflTransGen step (0, 0) s → s ∈ R) ∧
    (PEqualNP.UniformTemplate.threeCol n m = true ↔ ∃ w : ℕ, Relation.ReflTransGen step (0, 0) (n, w)) := by
  intro k n m hn hfr fr step
  classical
  have frfst : ∀ i u : ℕ, fr i u → u < i := by
    intro i u h
    obtain ⟨h1, _⟩ := h
    exact h1
  have frlt : ∀ i u : ℕ, i ≤ n → fr i u → u < n := by
    intro i u hi h
    have := frfst i u h
    omega
  have frdown : ∀ i u : ℕ, fr (i + 1) u → u ≠ i → fr i u := by
    rintro i u ⟨h1, v, hv, hiv, hadj⟩ hne
    exact ⟨by omega, v, hv, by omega, hadj⟩
  have frnew : ∀ i u : ℕ, i < n → u < i → PEqualNP.UniformTemplate.adj m u i = true → fr i u :=
    fun i u hi hu hadj => ⟨hu, i, hi, Nat.le_refl i, hadj⟩
  have inv : ∀ s : ℕ × ℕ, Relation.ReflTransGen step (0, 0) s →
      s.1 ≤ n ∧ (∀ u : ℕ, ¬ fr s.1 u → s.2 / 3 ^ u % 3 = 0) ∧
      ∃ col : ℕ → Fin 3,
        (∀ u v : ℕ, u < s.1 → v < s.1 → PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v) ∧
        (∀ u : ℕ, fr s.1 u → s.2 / 3 ^ u % 3 = (col u).val) := by
    intro s hs
    induction hs with
    | refl =>
      refine ⟨Nat.zero_le n, fun u _ => by simp, fun _ => 0,
        fun u v hu => absurd hu (Nat.not_lt_zero u), ?_⟩
      intro u h
      exact absurd (frfst 0 u h) (Nat.not_lt_zero u)
    | @tail s t _ hst ih =>
      obtain ⟨hsn, _, col, hprop, hdig⟩ := ih
      obtain ⟨h1, h2, x, hx, hcond, hfd, hnf⟩ := hst
      have newedge : ∀ u : ℕ, u < s.1 → PEqualNP.UniformTemplate.adj m u s.1 = true →
          col u ≠ ⟨x, hx⟩ := by
        intro u hu hadj heq
        have := hcond u hu hadj
        rw [hdig u (frnew s.1 u h1 hu hadj), heq] at this
        exact this rfl
      refine ⟨by omega, fun u hu => hnf u hu, fun u => if u = s.1 then ⟨x, hx⟩ else col u, ?_, ?_⟩
      · intro u v hu hv hadj heq
        rw [h2] at hu hv
        by_cases a1 : u = s.1
        · by_cases a2 : v = s.1
          · rw [a1, a2, L_lib_25440_aux.adj_irrefl] at hadj
            exact Bool.noConfusion hadj
          · simp only [a1, a2, ite_true, ite_false] at heq
            rw [a1, L_lib_25440_aux.adj_symm] at hadj
            exact newedge v (by omega) hadj heq.symm
        · by_cases a2 : v = s.1
          · simp only [a1, a2, ite_true, ite_false] at heq
            rw [a2] at hadj
            exact newedge u (by omega) hadj heq
          · simp only [a1, a2, ite_false] at heq
            exact hprop u v (by omega) (by omega) hadj heq
      · intro u hu
        rw [hfd u hu]
        by_cases e : u = s.1
        · simp only [e, ite_true]
        · simp only [e, ite_false]
          rw [h2] at hu
          exact hdig u (frdown s.1 u hu e)
  have hF : ∀ i : ℕ, i ≤ n → ((Finset.range i).filter (fun u => fr i u)).card ≤ k := by
    intro i hi
    refine le_trans (Finset.card_le_card ?_) (hfr i hi)
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    obtain ⟨hu1, _, hu3⟩ := hu
    exact ⟨hu1, hu3⟩
  refine ⟨(Finset.range (n + 1)).biUnion (fun i =>
      (((Finset.range i).filter (fun u => fr i u)).pi (fun _ => Finset.range 3)).image
        (fun g => (i, L_lib_25440_aux.enc
          (fun u => if h : u ∈ (Finset.range i).filter (fun u => fr i u) then g u h else 0) n))), ?_, ?_, ?_⟩
  · refine le_trans Finset.card_biUnion_le ?_
    have each : ∀ i ∈ Finset.range (n + 1),
        ((((Finset.range i).filter (fun u => fr i u)).pi (fun _ => Finset.range 3)).image
        (fun g => (i, L_lib_25440_aux.enc
          (fun u => if h : u ∈ (Finset.range i).filter (fun u => fr i u) then g u h else 0) n))).card
        ≤ 3 ^ k := by
      intro i hi
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_pi]
      simp only [Finset.card_range, Finset.prod_const]
      exact Nat.pow_le_pow_right (by norm_num) (hF i (by rw [Finset.mem_range] at hi; omega))
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ each) ?_
    simp [Finset.card_range]
  · intro s hs
    obtain ⟨hsn, hz, col, _, hd⟩ := inv s hs
    rw [Finset.mem_biUnion]
    refine ⟨s.1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun u _ => s.2 / 3 ^ u % 3, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro a _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
    · refine Prod.ext rfl ?_
      show L_lib_25440_aux.enc
        (fun u => if h : u ∈ (Finset.range s.1).filter (fun u => fr s.1 u) then s.2 / 3 ^ u % 3 else 0) n = s.2
      have hlt : ∀ u, (fun u => if h : u ∈ (Finset.range s.1).filter (fun u => fr s.1 u)
          then s.2 / 3 ^ u % 3 else 0) u < 3 := by
        intro u
        dsimp only
        split_ifs
        · exact Nat.mod_lt _ (by norm_num)
        · norm_num
      apply L_lib_25440_aux.dig_ext _ _ _ (Nat.le_refl _)
      intro u
      by_cases hun : u < n
      · rw [L_lib_25440_aux.enc_dig _ hlt n u hun]
        by_cases hm : u ∈ (Finset.range s.1).filter (fun u => fr s.1 u)
        · simp only [hm, dite_true]
        · simp only [hm, dite_false]
          have : ¬ fr s.1 u := fun h =>
            hm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (frfst s.1 u h), h⟩)
          exact (hz u this).symm
      · rw [L_lib_25440_aux.enc_high _ hlt n u (by omega)]
        have : ¬ fr s.1 u := fun h => hun (frlt s.1 u hsn h)
        exact (hz u this).symm
  · rw [L_lib_25440_aux.threeCol_iff]
    constructor
    · rintro ⟨c, hc⟩
      have hc3 : ∀ u, (fun u => (c u).val) u < 3 := fun u => (c u).isLt
      have Wdig : ∀ i u : ℕ, i ≤ n →
          L_lib_25440_aux.fcode n (fr i) (fun u => (c u).val) / 3 ^ u % 3 =
            if fr i u then (c u).val else 0 :=
        fun i u hi => L_lib_25440_aux.fcode_dig n (fr i) _ hc3 (fun u h => frlt i u hi h) u
      have W0 : L_lib_25440_aux.fcode n (fr 0) (fun u => (c u).val) = 0 := by
        apply L_lib_25440_aux.dig_ext _ _ _ (Nat.le_refl _)
        intro u
        rw [Wdig 0 u (Nat.zero_le n)]
        have : ¬ fr 0 u := fun h => absurd (frfst 0 u h) (Nat.not_lt_zero u)
        simp [this]
      have reach : ∀ i : ℕ, i ≤ n → Relation.ReflTransGen step (0, 0)
          (i, L_lib_25440_aux.fcode n (fr i) (fun u => (c u).val)) := by
        intro i
        induction i with
        | zero =>
          intro _
          rw [W0]
        | succ i ih =>
          intro hi
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          refine ⟨by show i < n; omega, rfl, (c i).val, (c i).isLt, ?_, ?_, ?_⟩
          · intro u hu hadj
            have hu' : u < i := hu
            have hadj' : PEqualNP.UniformTemplate.adj m u i = true := hadj
            have hf : fr i u := frnew i u (by omega) hu' hadj'
            show L_lib_25440_aux.fcode n (fr i) (fun u => (c u).val) / 3 ^ u % 3 ≠ (c i).val
            rw [Wdig i u (by omega)]
            simp only [hf, ite_true]
            exact fun e => hc u i (by omega) (by omega) hadj' (Fin.ext e)
          · intro u hu
            have hu' : fr (i + 1) u := hu
            show L_lib_25440_aux.fcode n (fr (i + 1)) (fun u => (c u).val) / 3 ^ u % 3 =
              if u = i then (c i).val else L_lib_25440_aux.fcode n (fr i) (fun u => (c u).val) / 3 ^ u % 3
            rw [Wdig (i + 1) u hi, Wdig i u (by omega)]
            simp only [hu', ite_true]
            by_cases e : u = i
            · simp only [e, ite_true]
            · simp only [e, ite_false, frdown i u hu' e, ite_true]
          · intro u hu
            have hu' : ¬ fr (i + 1) u := hu
            show L_lib_25440_aux.fcode n (fr (i + 1)) (fun u => (c u).val) / 3 ^ u % 3 = 0
            rw [Wdig (i + 1) u hi]
            simp only [hu', ite_false]
      exact ⟨_, reach n (Nat.le_refl n)⟩
    · rintro ⟨w, hw⟩
      obtain ⟨_, _, col, hprop, _⟩ := inv (n, w) hw
      exact ⟨col, hprop⟩
