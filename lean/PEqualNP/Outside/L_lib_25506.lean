import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25506_aux

/- The statement is one of the eleven we proposed in Discussion 214682 (jascal, 5 December); the row records it with the clauses
   of the test in another order. The proof is our own file of that proposal plus the two bridge lemmas at the end of this section.
   Shapes of the test and of the relation Z follow checked row L-lib-25380 (seat-d4alg-1). -/
/-- the existential r-pebble game on tuple codes: Duplicator keeps a proper colouring of the pebbled entries (the desk row L-lib-25380 shape, one-sided, target three colours) -/
def Pass (r n m : ℕ) : Prop :=
  ∃ W : ℕ → ℕ → Prop,
    (∀ t c : ℕ, W t c → t < n ^ r ∧ c < 3 ^ r) ∧
    (∀ t c : ℕ, W t c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
       (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))) ∧
    (∀ t c : ℕ, W t c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ x : ℕ, x < 3 ∧ W (PEqualNP.UniformTemplate.setDig n t a v) (PEqualNP.UniformTemplate.setDig 3 c a x)) ∧
    (∃ t c : ℕ, W t c)

/-- one step of the consistency closure: keep the pairs (tuple, colours) that colour the entries properly and can answer every move inside W -/
def Phi (r n m : ℕ) (W : ℕ → ℕ → Prop) (t c : ℕ) : Prop :=
  t < n ^ r ∧ c < 3 ^ r ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b →
          PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) = true →
          PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))) ∧
    (∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ x : ℕ, x < 3 ∧
      W (PEqualNP.UniformTemplate.setDig n t a v) (PEqualNP.UniformTemplate.setDig 3 c a x))

theorem phi_mono (r n m : ℕ) (W W' : ℕ → ℕ → Prop) (hsub : ∀ t c : ℕ, W t c → W' t c)
    (t c : ℕ) (h : Phi r n m W t c) : Phi r n m W' t c := by
  obtain ⟨p1, p2, p3, p4⟩ := h
  refine ⟨p1, p2, p3, ?_⟩
  intro a v h1 h2 h3
  obtain ⟨x, hx, hw⟩ := p4 a v h1 h2 h3
  exact ⟨x, hx, hsub _ _ hw⟩

/-- Pass says: some nonempty W lies inside its own image -/
theorem pass_iff (r n m : ℕ) :
    Pass r n m ↔ ∃ W : ℕ → ℕ → Prop, (∀ t c : ℕ, W t c → Phi r n m W t c) ∧ ∃ t c : ℕ, W t c := by
  constructor
  · rintro ⟨W, h1, h2, h3, h4⟩
    exact ⟨W, fun t c hW => ⟨(h1 t c hW).1, (h1 t c hW).2, h2 t c hW, h3 t c hW⟩, h4⟩
  · rintro ⟨W, h, h4⟩
    exact ⟨W, fun t c hW => ⟨(h t c hW).1, (h t c hW).2.1⟩, fun t c hW => (h t c hW).2.2.1,
      fun t c hW => (h t c hW).2.2.2, h4⟩

/-- the largest family inside its own image is a fixed point, and it is nonempty exactly when Pass holds -/
theorem closure (r n m : ℕ) :
    (∀ W W' : ℕ → ℕ → Prop, (∀ t c : ℕ, W t c → W' t c) → ∀ t c : ℕ, Phi r n m W t c → Phi r n m W' t c) ∧
    ∃ G : ℕ → ℕ → Prop, (∀ t c : ℕ, G t c ↔ Phi r n m G t c) ∧
      (∀ W : ℕ → ℕ → Prop, (∀ t c : ℕ, W t c → Phi r n m W t c) → ∀ t c : ℕ, W t c → G t c) ∧
      ((∃ t c : ℕ, G t c) ↔ Pass r n m) := by
  refine ⟨phi_mono r n m, fun t c => ∃ W : ℕ → ℕ → Prop, (∀ t c : ℕ, W t c → Phi r n m W t c) ∧ W t c,
    ?_, ?_, ?_⟩
  · have fwd : ∀ t c : ℕ, (∃ W : ℕ → ℕ → Prop, (∀ t c : ℕ, W t c → Phi r n m W t c) ∧ W t c) →
        Phi r n m (fun t c => ∃ W : ℕ → ℕ → Prop, (∀ t c : ℕ, W t c → Phi r n m W t c) ∧ W t c) t c := by
      rintro t c ⟨W, hW, hw⟩
      exact phi_mono r n m W _ (fun t' c' h' => ⟨W, hW, h'⟩) t c (hW t c hw)
    intro t c
    refine ⟨fwd t c, fun h => ⟨_, ?_, h⟩⟩
    intro t' c' h'
    exact phi_mono r n m _ _ fwd t' c' h'
  · intro W hW t c hw
    exact ⟨W, hW, hw⟩
  · rw [pass_iff]
    constructor
    · rintro ⟨t, c, W, hW, hw⟩
      exact ⟨W, hW, t, c, hw⟩
    · rintro ⟨W, hW, t, c, hw⟩
      exact ⟨t, c, W, hW, hw⟩

/-- stage k of the closure, from everything -/
def stage (r n m : ℕ) (k : ℕ) : ℕ → ℕ → Prop := Nat.iterate (Phi r n m) k (fun _ _ => True)

theorem stage_succ (r n m k : ℕ) : stage r n m (k + 1) = Phi r n m (stage r n m k) :=
  Function.iterate_succ_apply' _ _ _

theorem stage_anti (r n m : ℕ) : ∀ k t c : ℕ, stage r n m (k + 1) t c → stage r n m k t c
  | 0, _, _, _ => trivial
  | k + 1, t, c, h => by
    rw [stage_succ] at h ⊢
    exact phi_mono r n m _ _ (stage_anti r n m k) t c h

/-- once a stage lies inside the next one, so does every later stage -/
theorem stable_up (r n m j : ℕ) (hj : ∀ t c : ℕ, stage r n m j t c → stage r n m (j + 1) t c) :
    ∀ d t c : ℕ, stage r n m (j + d) t c → stage r n m (j + d + 1) t c
  | 0, t, c, h => hj t c h
  | d + 1, t, c, h => by
    have h' : stage r n m (j + d + 1) t c := h
    rw [stage_succ] at h'
    have g : Phi r n m (stage r n m (j + d + 1)) t c :=
      phi_mono r n m _ _ (stable_up r n m j hj d) t c h'
    rw [← stage_succ] at g
    exact g

theorem stable_eq (r n m j : ℕ) (hj : ∀ t c : ℕ, stage r n m j t c → stage r n m (j + 1) t c) :
    ∀ d t c : ℕ, stage r n m (j + d) t c ↔ stage r n m j t c
  | 0, _, _ => Iff.rfl
  | d + 1, t, c => by
    constructor
    · intro h
      exact (stable_eq r n m j hj d t c).mp (stage_anti r n m (j + d) t c h)
    · intro h
      exact stable_up r n m j hj d t c ((stable_eq r n m j hj d t c).mpr h)

open Classical in
/-- the stages stop shrinking after at most n^r * 3^r + 1 steps: each strict step loses a pair of the box -/
theorem stable_at (r n m : ℕ) :
    ∃ j : ℕ, j ≤ n ^ r * 3 ^ r + 1 ∧ ∀ t c : ℕ, stage r n m j t c → stage r n m (j + 1) t c := by
  let box : Finset (ℕ × ℕ) := Finset.range (n ^ r) ×ˢ Finset.range (3 ^ r)
  let S : ℕ → Finset (ℕ × ℕ) := fun k => box.filter (fun p => stage r n m k p.1 p.2)
  have hbox : box.card = n ^ r * 3 ^ r := by simp [box]
  have key : ∀ k : ℕ, (∃ j : ℕ, j ≤ k ∧ ∀ t c : ℕ, stage r n m j t c → stage r n m (j + 1) t c) ∨
      (S (k + 1)).card + k ≤ n ^ r * 3 ^ r := by
    intro k
    induction k with
    | zero =>
      right
      rw [← hbox]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    | succ k ih =>
      rcases ih with ⟨j, hj, hs⟩ | hc
      · exact Or.inl ⟨j, by omega, hs⟩
      · by_cases hst : ∀ t c : ℕ, stage r n m (k + 1) t c → stage r n m (k + 1 + 1) t c
        · exact Or.inl ⟨k + 1, Nat.le_refl _, hst⟩
        · right
          obtain ⟨t, ht⟩ := not_forall.mp hst
          obtain ⟨c, hc⟩ := not_forall.mp ht
          obtain ⟨h1, h2⟩ := not_imp.mp hc
          have hin : (t, c) ∈ S (k + 1) := by
            have h1' := h1
            rw [stage_succ] at h1'
            simp only [S, box, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨h1'.1, h1'.2.1⟩, h1⟩
          have hout : (t, c) ∉ S (k + 1 + 1) := by
            simp only [S, Finset.mem_filter, not_and]
            exact fun _ => h2
          have hsub : S (k + 1 + 1) ⊆ S (k + 1) := by
            intro p hp
            simp only [S, Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, stage_anti r n m (k + 1) p.1 p.2 hp.2⟩
          have hlt : (S (k + 1 + 1)).card < (S (k + 1)).card :=
            Finset.card_lt_card ⟨hsub, fun hrev => hout (hrev hin)⟩
          omega
  rcases key (n ^ r * 3 ^ r + 1) with h | h
  · exact h
  · omega

theorem stages (r n m : ℕ) :
    (∀ k t c : ℕ, stage r n m (k + 1) t c → stage r n m k t c) ∧
    (∀ k t c : ℕ, n ^ r * 3 ^ r + 1 ≤ k → (stage r n m k t c ↔ stage r n m (n ^ r * 3 ^ r + 1) t c)) ∧
    ((∃ t c : ℕ, stage r n m (n ^ r * 3 ^ r + 1) t c) ↔ Pass r n m) := by
  obtain ⟨j, hj, hs⟩ := stable_at r n m
  have hM : ∀ t c : ℕ, stage r n m (n ^ r * 3 ^ r + 1) t c ↔ stage r n m j t c := by
    intro t c
    have := stable_eq r n m j hs (n ^ r * 3 ^ r + 1 - j) t c
    rwa [Nat.add_sub_cancel' hj] at this
  refine ⟨stage_anti r n m, ?_, ?_⟩
  · intro k t c hk
    have := stable_eq r n m j hs (k - j) t c
    rw [Nat.add_sub_cancel' (by omega : j ≤ k)] at this
    rw [this, hM]
  · rw [pass_iff]
    constructor
    · rintro ⟨t, c, h⟩
      refine ⟨stage r n m j, ?_, t, c, (hM t c).mp h⟩
      intro t' c' h'
      have := hs t' c' h'
      rwa [stage_succ] at this
    · rintro ⟨W, hW, t, c, hw⟩
      have all : ∀ k t c : ℕ, W t c → stage r n m k t c := by
        intro k
        induction k with
        | zero => intro _ _ _; trivial
        | succ k ih =>
          intro t c h
          rw [stage_succ]
          exact phi_mono r n m W _ ih t c (hW t c h)
      exact ⟨t, c, all _ t c hw⟩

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

end PEqualNP.Outside.L_lib_25506_aux

theorem PEqualNP.Outside.L_lib_25506 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  let Step : ℕ → ℕ → ℕ → (ℕ → ℕ → Prop) → ℕ → ℕ → Prop := fun r n m W s c =>
    s < n ^ r ∧ c < 3 ^ r ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
    (∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
      ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ),
    let T : ℕ → ℕ → Prop := fun _ _ => True
    (∀ k s c, (Step r n m)^[k + 1] T s c → (Step r n m)^[k] T s c) ∧
    (∀ k, n ^ r * 3 ^ r + 1 ≤ k → ∀ s c, ((Step r n m)^[k] T s c ↔ (Step r n m)^[n ^ r * 3 ^ r + 1] T s c)) ∧
    ((∃ s c, (Step r n m)^[n ^ r * 3 ^ r + 1] T s c) ↔ Passes r n m) := by
  intro Passes Step r n m T
  obtain ⟨h1, h2, h3⟩ := PEqualNP.Outside.L_lib_25506_aux.stages r n m
  exact ⟨h1, fun k hk s c => h2 k s c hk, ⟨fun h => PEqualNP.Outside.L_lib_25506_aux.ofP (h3.mp h), fun h => h3.mpr (PEqualNP.Outside.L_lib_25506_aux.toP h)⟩⟩
