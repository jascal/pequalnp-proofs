import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25410 : ∀ L : Language Bool, L ∈ PEqualNP.CircuitLowerBounds.PPoly ↔
  ∃ p : Polynomial ℕ, ∀ n : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ p.eval n ∧ C.Decides L n := by
  intro L
  exact Iff.rfl
