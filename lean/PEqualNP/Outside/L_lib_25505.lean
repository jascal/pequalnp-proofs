import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25505_aux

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

end PEqualNP.Outside.L_lib_25505_aux

theorem PEqualNP.Outside.L_lib_25505 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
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
    (∀ W W' : ℕ → ℕ → Prop, (∀ s c, W s c → W' s c) → ∀ s c, Step r n m W s c → Step r n m W' s c) ∧
    ∃ G : ℕ → ℕ → Prop,
      (∀ s c, G s c → Step r n m G s c) ∧
      (∀ W : ℕ → ℕ → Prop, (∀ s c, W s c → Step r n m W s c) → ∀ s c, W s c → G s c) ∧
      (∀ s c, Step r n m G s c ↔ G s c) ∧
      ((∃ s c, G s c) ↔ Passes r n m) := by
  intro Passes Step r n m
  obtain ⟨hm, G, hG, hmax, hne⟩ := PEqualNP.Outside.L_lib_25505_aux.closure r n m
  refine ⟨hm, G, fun s c h => (hG s c).mp h, hmax, fun s c => (hG s c).symm, ?_⟩
  exact ⟨fun h => PEqualNP.Outside.L_lib_25505_aux.ofP (hne.mp h), fun h => hne.mpr (PEqualNP.Outside.L_lib_25505_aux.toP h)⟩
