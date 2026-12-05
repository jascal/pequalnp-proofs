import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25453_aux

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

/-- colour x is free at v given the colours g of the labels below k -/
def ok (k m : ℕ) (g : ℕ → Fin 3) (v : ℕ) (x : Fin 3) : Prop :=
  ∀ t : ℕ, t < k → PEqualNP.UniformTemplate.adj m v t = true → g t ≠ x

/-- the implication steps of the two-clause test -/
def step (k n m : ℕ) (g : ℕ → Fin 3) (p q : (ℕ × Fin 3) × Bool) : Prop :=
    k ≤ p.1.1 ∧ p.1.1 < n ∧ k ≤ q.1.1 ∧ q.1.1 < n ∧
    ((p.2 = true ∧ q.2 = false ∧ p.1 = q.1 ∧ ¬ ok k m g p.1.1 p.1.2) ∨
     (p.2 = false ∧ q.2 = true ∧ p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2 ∧
       ∀ z : Fin 3, z ≠ p.1.2 → z ≠ q.1.2 → ¬ ok k m g p.1.1 z) ∨
     (p.2 = true ∧ q.2 = false ∧ p.1.2 = q.1.2 ∧
       PEqualNP.UniformTemplate.adj m p.1.1 q.1.1 = true))

theorem contraRT {α : Type} (R : α × Bool → α × Bool → Prop)
    (hcontra : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) (p q : α × Bool)
    (h : Relation.ReflTransGen R p q) : Relation.ReflTransGen R (q.1, !q.2) (p.1, !p.2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact Relation.ReflTransGen.head (hcontra _ _ hcd) ih

/-- the two-clause theorem: an implication relation closed under contraposition, with no variable on a
cycle with its negation, has a consistent closed set of literals deciding every variable of W -/
theorem twosat {α : Type} [DecidableEq α] (R : α × Bool → α × Bool → Prop)
    (hcontra : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2))
    (hno : ∀ a : α, ¬ (Relation.TransGen R (a, true) (a, false) ∧ Relation.TransGen R (a, false) (a, true)))
    (W : Finset α) :
    ∃ S : α × Bool → Prop, (∀ a, ¬ (S (a, true) ∧ S (a, false))) ∧ (∀ p q, S p → R p q → S q) ∧
      (∀ a ∈ W, S (a, true) ∨ S (a, false)) := by
  induction W using Finset.induction_on with
  | empty => exact ⟨fun _ => False, fun _ h => h.1, fun _ _ h _ => h, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a W _ ih =>
    obtain ⟨S, hcons, hclosed, htot⟩ := ih
    by_cases hS : S (a, true) ∨ S (a, false)
    · refine ⟨S, hcons, hclosed, ?_⟩
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hS
      · exact htot c hc
    · have hclRT : ∀ p q, S p → Relation.ReflTransGen R p q → S q := by
        intro p q hp h
        induction h with
        | refl => exact hp
        | tail _ hcd ih => exact hclosed _ _ ih hcd
      obtain ⟨b, hb⟩ : ∃ b : Bool, ¬ Relation.TransGen R (a, b) (a, !b) := by
        by_cases h : Relation.TransGen R (a, true) (a, false)
        · exact ⟨false, fun h' => hno a ⟨h, h'⟩⟩
        · exact ⟨true, h⟩
      have hSnb : ¬ S (a, !b) := by
        intro h
        apply hS
        cases b
        · exact Or.inl h
        · exact Or.inr h
      refine ⟨fun q => S q ∨ Relation.ReflTransGen R (a, b) q, ?_, ?_, ?_⟩
      · intro c hc
        rcases hc with ⟨h1 | h1, h2 | h2⟩
        · exact hcons c ⟨h1, h2⟩
        · exact hSnb (hclRT _ _ h1 (contraRT R hcontra _ _ h2))
        · exact hSnb (hclRT _ _ h2 (contraRT R hcontra _ _ h1))
        · have h3 : Relation.ReflTransGen R (a, b) (a, !b) := h1.trans (contraRT R hcontra _ _ h2)
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 h3 with h4 | h4
          · have : (!b) = b := congrArg Prod.snd h4
            cases b <;> simp at this
          · exact hb h4
      · intro p q hp hpq
        rcases hp with hp | hp
        · exact Or.inl (hclosed p q hp hpq)
        · exact Or.inr (Relation.ReflTransGen.tail hp hpq)
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · cases b
          · exact Or.inr (Or.inr Relation.ReflTransGen.refl)
          · exact Or.inl (Or.inr Relation.ReflTransGen.refl)
        · rcases htot c hc with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)

theorem step_contra (k n m : ℕ) (g : ℕ → Fin 3) (p q : (ℕ × Fin 3) × Bool) (h : step k n m g p q) :
    step k n m g (q.1, !q.2) (p.1, !p.2) := by
  obtain ⟨⟨v, x⟩, b⟩ := p
  obtain ⟨⟨u, y⟩, b'⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  refine ⟨h3, h4, h1, h2, ?_⟩
  rcases h5 with ⟨rfl, rfl, heq, hnok⟩ | ⟨rfl, rfl, hvu, hxy, hz⟩ | ⟨rfl, rfl, hxy, hadj⟩
  · left
    rw [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨rfl, rfl, rfl, hnok⟩
  · right
    left
    subst hvu
    exact ⟨rfl, rfl, rfl, Ne.symm hxy, fun z hz1 hz2 => hz z hz2 hz1⟩
  · right
    right
    refine ⟨rfl, rfl, hxy.symm, ?_⟩
    simp only
    rw [adj_symm]
    exact hadj

theorem others3 : ∀ z : Fin 3, ∃ x y : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ w : Fin 3, w ≠ x → w ≠ y → w = z := by
  decide

theorem final (k n m : ℕ) (hk : k ≤ n)
    (hdom : ∀ v : ℕ, k ≤ v → v < n → ∃ t : ℕ, t < k ∧ PEqualNP.UniformTemplate.adj m v t = true) :
    (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ∃ g : ℕ → Fin 3,
      (∀ s t : ℕ, s < k → t < k → PEqualNP.UniformTemplate.adj m s t = true → g s ≠ g t) ∧
      ¬ ∃ (v : ℕ) (x : Fin 3),
          Relation.TransGen (step k n m g) ((v, x), true) ((v, x), false) ∧
          Relation.TransGen (step k n m g) ((v, x), false) ((v, x), true)) := by
  rw [threeCol_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s t hs ht => hc s t (lt_of_lt_of_le hs hk) (lt_of_lt_of_le ht hk), ?_⟩
    rintro ⟨v, x, h1, h2⟩
    have hnok : ∀ v : ℕ, v < n → ∀ x : Fin 3, ¬ ok k m c v x → c v ≠ x := by
      intro v hv x hnok hcv
      apply hnok
      intro t ht hadj hct
      exact hc v t hv (lt_of_lt_of_le ht hk) hadj (hcv.trans hct.symm)
    have hpres : ∀ p q : (ℕ × Fin 3) × Bool, step k n m c p q →
        decide (c p.1.1 = p.1.2) = p.2 → decide (c q.1.1 = q.1.2) = q.2 := by
      rintro ⟨⟨v, x⟩, b⟩ ⟨⟨u, y⟩, b'⟩ ⟨h1, h2, h3, h4, h5⟩ hp
      simp only at h1 h2 h3 h4 h5 hp ⊢
      rcases h5 with ⟨rfl, rfl, heq, hno⟩ | ⟨rfl, rfl, hvu, hxy, hz⟩ | ⟨rfl, rfl, hxy, hadj⟩
      · exact absurd (of_decide_eq_true hp) (hnok v h2 x hno)
      · subst hvu
        have hvx : c v ≠ x := of_decide_eq_false hp
        apply decide_eq_true
        by_contra hvy
        exact hnok v h2 (c v) (hz (c v) hvx hvy) rfl
      · have hvx : c v = x := of_decide_eq_true hp
        apply decide_eq_false
        intro huy
        exact hc v u h2 h4 hadj (hvx.trans (hxy.trans huy.symm))
    have hpresT : ∀ p q : (ℕ × Fin 3) × Bool, Relation.TransGen (step k n m c) p q →
        decide (c p.1.1 = p.1.2) = p.2 → decide (c q.1.1 = q.1.2) = q.2 := by
      intro p q h
      induction h with
      | single h => exact hpres _ _ h
      | tail _ hcd ih => exact fun hp => hpres _ _ hcd (ih hp)
    by_cases hcv : c v = x
    · have := hpresT _ _ h1 (decide_eq_true hcv)
      exact absurd hcv (of_decide_eq_false this)
    · have := hpresT _ _ h2 (decide_eq_false hcv)
      exact hcv (of_decide_eq_true this)
  · rintro ⟨g, hg, hno⟩
    obtain ⟨S, hcons, hclosed, htot⟩ := twosat (step k n m g) (step_contra k n m g)
      (fun a h => hno ⟨a.1, a.2, h⟩) (Finset.range n ×ˢ (Finset.univ : Finset (Fin 3)))
    have hex : ∀ v : ℕ, k ≤ v ∧ v < n → ∃ x : Fin 3, S ((v, x), true) := by
      rintro v ⟨hkv, hvn⟩
      obtain ⟨t, ht, hadj⟩ := hdom v hkv hvn
      obtain ⟨x, y, hxy, hxz, hyz, hw⟩ := others3 (g t)
      have hnz : ¬ ok k m g v (g t) := fun h => h t ht hadj rfl
      rcases htot (v, x) (Finset.mem_product.2 ⟨Finset.mem_range.2 hvn, Finset.mem_univ _⟩) with h | h
      · exact ⟨x, h⟩
      · refine ⟨y, hclosed _ _ h ⟨hkv, hvn, hkv, hvn, Or.inr (Or.inl ⟨rfl, rfl, rfl, hxy, ?_⟩)⟩⟩
        intro z hz1 hz2
        rw [hw z hz1 hz2]
        exact hnz
    have hch : ∀ v : ℕ, ∃ x : Fin 3, (k ≤ v ∧ v < n → S ((v, x), true)) ∧ (v < k → x = g v) := by
      intro v
      by_cases hv : k ≤ v ∧ v < n
      · obtain ⟨x, hx⟩ := hex v hv
        exact ⟨x, fun _ => hx, fun h => absurd h (not_lt.2 hv.1)⟩
      · exact ⟨g v, fun h => absurd h hv, fun _ => rfl⟩
    choose col hcol using hch
    have hcolS : ∀ v : ℕ, k ≤ v ∧ v < n → S ((v, col v), true) := fun v => (hcol v).1
    have hcolg : ∀ v : ℕ, v < k → col v = g v := fun v => (hcol v).2
    have mixed : ∀ t v : ℕ, t < k → k ≤ v → v < n → PEqualNP.UniformTemplate.adj m v t = true → col v ≠ g t := by
      intro t v ht hkv hvn hadj heq
      have h1 := hcolS v ⟨hkv, hvn⟩
      have hnok : ¬ ok k m g v (col v) := fun h => h t ht hadj heq.symm
      exact hcons (v, col v) ⟨h1, hclosed _ _ h1 ⟨hkv, hvn, hkv, hvn, Or.inl ⟨rfl, rfl, rfl, hnok⟩⟩⟩
    refine ⟨col, ?_⟩
    intro u v hu hv hadj
    by_cases hu' : u < k
    · by_cases hv' : v < k
      · rw [hcolg u hu', hcolg v hv']
        exact hg u v hu' hv' hadj
      · rw [hcolg u hu']
        rw [adj_symm] at hadj
        exact Ne.symm (mixed u v hu' (not_lt.1 hv') hv hadj)
    · by_cases hv' : v < k
      · rw [hcolg v hv']
        exact mixed v u hv' (not_lt.1 hu') hu hadj
      · intro heq
        have h1 := hcolS u ⟨not_lt.1 hu', hu⟩
        have h2 := hcolS v ⟨not_lt.1 hv', hv⟩
        have h3 := hclosed _ ((v, col u), false) h1
          ⟨not_lt.1 hu', hu, not_lt.1 hv', hv, Or.inr (Or.inr ⟨rfl, rfl, rfl, hadj⟩)⟩
        rw [heq] at h3
        exact hcons _ ⟨h2, h3⟩

end PEqualNP.Outside.L_lib_25453_aux

theorem PEqualNP.Outside.L_lib_25453 : ∀ (k n m : ℕ), 1 ≤ n → k ≤ n →
  (∀ v : ℕ, k ≤ v → v < n → ∃ t : ℕ, t < k ∧ PEqualNP.UniformTemplate.adj m v t = true) →
  let ok : (ℕ → Fin 3) → ℕ → Fin 3 → Prop := fun g v x =>
    ∀ t : ℕ, t < k → PEqualNP.UniformTemplate.adj m v t = true → g t ≠ x
  let step : (ℕ → Fin 3) → (ℕ × Fin 3) × Bool → (ℕ × Fin 3) × Bool → Prop := fun g p q =>
    k ≤ p.1.1 ∧ p.1.1 < n ∧ k ≤ q.1.1 ∧ q.1.1 < n ∧
    ((p.2 = true ∧ q.2 = false ∧ p.1 = q.1 ∧ ¬ ok g p.1.1 p.1.2) ∨
     (p.2 = false ∧ q.2 = true ∧ p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2 ∧
       ∀ z : Fin 3, z ≠ p.1.2 → z ≠ q.1.2 → ¬ ok g p.1.1 z) ∨
     (p.2 = true ∧ q.2 = false ∧ p.1.2 = q.1.2 ∧
       PEqualNP.UniformTemplate.adj m p.1.1 q.1.1 = true))
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ∃ g : ℕ → Fin 3,
      (∀ s t : ℕ, s < k → t < k → PEqualNP.UniformTemplate.adj m s t = true → g s ≠ g t) ∧
      ¬ ∃ (v : ℕ) (x : Fin 3),
          Relation.TransGen (step g) ((v, x), true) ((v, x), false) ∧
          Relation.TransGen (step g) ((v, x), false) ((v, x), true)) := by
  intro k n m _ hk hdom ok step
  exact PEqualNP.Outside.L_lib_25453_aux.final k n m hk hdom
