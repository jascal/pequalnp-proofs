import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25444_aux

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

theorem two_free : ∀ p q : Fin 3, ∃ k : Fin 3, k ≠ p ∧ k ≠ q := by decide

theorem third_eq : ∀ p q r s : Fin 3, p ≠ r → p ≠ s → r ≠ s → q ≠ r → q ≠ s → p = q := by decide

theorem inj3 : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
    Function.Injective (fun i : Fin 3 => if i = 0 then p else if i = 1 then q else r) := by decide

theorem perm3 (p q r : Fin 3) (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = p ∧ π 1 = q ∧ π 2 = r :=
  ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj3 p q r h1 h2 h3)), rfl, rfl, rfl⟩

end PEqualNP.Outside.L_lib_25444_aux

theorem PEqualNP.Outside.L_lib_25444 : ∀ n m : ℕ, 3 ≤ n →
  PEqualNP.UniformTemplate.adj m 0 1 = true → PEqualNP.UniformTemplate.adj m 0 2 = true → PEqualNP.UniformTemplate.adj m 1 2 = true →
  (∀ v : ℕ, 3 ≤ v → v < n →
    ∃ a b : ℕ, a < b ∧ b < v ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
      ∀ w : ℕ, w < v → (PEqualNP.UniformTemplate.adj m v w = true ↔ (w = a ∨ w = b))) →
  ∃ c : ℕ → Fin 3,
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) ∧
    (∀ c' : ℕ → Fin 3,
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c' u ≠ c' v) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v : ℕ, v < n → c' v = π (c v)) ∧
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)).card + 3 = 2 * n := by
  intro n m hn h01 h02 h12 H
  have main : ∀ d : ℕ, 3 + d ≤ n → ∃ c : ℕ → Fin 3,
      (∀ u v : ℕ, u < 3 + d → v < 3 + d → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) ∧
      (∀ c' : ℕ → Fin 3,
        (∀ u v : ℕ, u < 3 + d → v < 3 + d → PEqualNP.UniformTemplate.adj m u v = true → c' u ≠ c' v) →
        ∃ π : Equiv.Perm (Fin 3), ∀ v : ℕ, v < 3 + d → c' v = π (c v)) ∧
      ((Finset.range (3 + d) ×ˢ Finset.range (3 + d)).filter
        (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)).card + 3 = 2 * (3 + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, ?_, ?_, ?_⟩
      · intro u v hu hv hadj heq
        have hne : u ≠ v := by
          intro e
          rw [e, L_lib_25444_aux.adj_irrefl] at hadj
          exact Bool.noConfusion hadj
        have hu' : u < 3 := hu
        have hv' : v < 3 := hv
        interval_cases u <;> interval_cases v <;> first | exact hne rfl | exact absurd heq (by decide)
      · intro c' hc'
        have d01 := hc' 0 1 (by omega) (by omega) h01
        have d02 := hc' 0 2 (by omega) (by omega) h02
        have d12 := hc' 1 2 (by omega) (by omega) h12
        obtain ⟨π, p0, p1, p2⟩ := L_lib_25444_aux.perm3 (c' 0) (c' 1) (c' 2) d01 d02 d12
        refine ⟨π, ?_⟩
        intro v hv
        have hv' : v < 3 := hv
        interval_cases v
        · exact p0.symm
        · exact p1.symm
        · exact p2.symm
      · have hE : ((Finset.range (3 + 0) ×ˢ Finset.range (3 + 0)).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)) =
            {(0, 1), (0, 2), (1, 2)} := by
          ext ⟨p, q⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hp, hq⟩, hlt, _⟩
            omega
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨by omega, by omega⟩, by omega, h01⟩
            · exact ⟨⟨by omega, by omega⟩, by omega, h02⟩
            · exact ⟨⟨by omega, by omega⟩, by omega, h12⟩
        rw [hE]
        rfl
    | succ d ih =>
      intro hd
      obtain ⟨c, hp, hu, hcard⟩ := ih (by omega)
      obtain ⟨a, b, hab, hbj, hadjab, hN⟩ := H (3 + d) (by omega) (by omega)
      have haj : a < 3 + d := by omega
      have hja : PEqualNP.UniformTemplate.adj m (3 + d) a = true := (hN a haj).mpr (Or.inl rfl)
      have hjb : PEqualNP.UniformTemplate.adj m (3 + d) b = true := (hN b hbj).mpr (Or.inr rfl)
      obtain ⟨k, hka, hkb⟩ := L_lib_25444_aux.two_free (c a) (c b)
      have nb : ∀ w : ℕ, w < 3 + d → PEqualNP.UniformTemplate.adj m (3 + d) w = true → c w ≠ k := by
        intro w hw hadj
        rcases (hN w hw).mp hadj with e | e
        · rw [e]; exact fun e2 => hka e2.symm
        · rw [e]; exact fun e2 => hkb e2.symm
      have e1 : 3 + (d + 1) = 3 + d + 1 := by omega
      rw [e1]
      refine ⟨fun v => if v = 3 + d then k else c v, ?_, ?_, ?_⟩
      · intro u v hu' hv' hadj heq
        by_cases a1 : u = 3 + d
        · by_cases a2 : v = 3 + d
          · rw [a1, a2, L_lib_25444_aux.adj_irrefl] at hadj
            exact Bool.noConfusion hadj
          · simp only [a1, a2, ite_true, ite_false] at heq
            rw [a1] at hadj
            exact nb v (by omega) hadj heq.symm
        · by_cases a2 : v = 3 + d
          · simp only [a1, a2, ite_true, ite_false] at heq
            rw [a2, L_lib_25444_aux.adj_symm] at hadj
            exact nb u (by omega) hadj heq
          · simp only [a1, a2, ite_false] at heq
            exact hp u v (by omega) (by omega) hadj heq
      · intro c' hc'
        obtain ⟨π, hπ⟩ := hu c' (fun u v hu' hv' hadj => hc' u v (by omega) (by omega) hadj)
        refine ⟨π, ?_⟩
        intro v hv
        by_cases a1 : v = 3 + d
        · simp only [a1, ite_true]
          apply L_lib_25444_aux.third_eq (c' (3 + d)) (π k) (c' a) (c' b)
          · exact hc' (3 + d) a (by omega) (by omega) hja
          · exact hc' (3 + d) b (by omega) (by omega) hjb
          · exact hc' a b (by omega) (by omega) hadjab
          · rw [hπ a haj]; exact fun e => hka (π.injective e)
          · rw [hπ b hbj]; exact fun e => hkb (π.injective e)
        · simp only [a1, ite_false]
          exact hπ v (by omega)
      · have hE : ((Finset.range (3 + d + 1) ×ˢ Finset.range (3 + d + 1)).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)) =
            insert (a, 3 + d) (insert (b, 3 + d) ((Finset.range (3 + d) ×ˢ Finset.range (3 + d)).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true))) := by
          ext ⟨p, q⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hp', hq'⟩, hlt, hadj⟩
            by_cases hq : q = 3 + d
            · rw [hq, L_lib_25444_aux.adj_symm] at hadj
              rcases (hN p (by omega)).mp hadj with e | e
              · exact Or.inl ⟨e, hq⟩
              · exact Or.inr (Or.inl ⟨e, hq⟩)
            · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hlt, hadj⟩)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨hp', hq'⟩, hlt, hadj⟩)
            · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
              rw [L_lib_25444_aux.adj_symm]; exact hja
            · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
              rw [L_lib_25444_aux.adj_symm]; exact hjb
            · exact ⟨⟨by omega, by omega⟩, hlt, hadj⟩
        have n1 : (b, 3 + d) ∉ ((Finset.range (3 + d) ×ˢ Finset.range (3 + d)).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)) := by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          rintro ⟨⟨_, h⟩, _⟩
          omega
        have n2 : (a, 3 + d) ∉ insert (b, 3 + d) ((Finset.range (3 + d) ×ˢ Finset.range (3 + d)).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ PEqualNP.UniformTemplate.adj m p.1 p.2 = true)) := by
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨⟨_, h⟩, _⟩)
          · omega
          · omega
        rw [hE, Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1]
        omega
  obtain ⟨c, h1, h2, h3⟩ := main (n - 3) (by omega)
  have e : 3 + (n - 3) = n := by omega
  rw [e] at h1 h2 h3
  exact ⟨c, h1, h2, h3⟩
