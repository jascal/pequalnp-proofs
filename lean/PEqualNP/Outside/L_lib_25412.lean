import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25412 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length = PEqualNP.NotBracket.notCount C := by
  intro C hF
  unfold PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g hg
  rw [decide_eq_decide]
  obtain ⟨op, inputs⟩ := g
  rcases (hF _ hg).1 with h | h | h
  · have e : op = PEqualNP.CircuitLowerBounds.GateOp.and := h
    subst e
    simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
  · have e : op = PEqualNP.CircuitLowerBounds.GateOp.or := h
    subst e
    simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
  · have e : op = PEqualNP.CircuitLowerBounds.GateOp.not := h
    subst e
    simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
