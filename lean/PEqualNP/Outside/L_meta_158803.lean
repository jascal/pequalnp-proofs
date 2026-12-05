import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158803

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 2]⟩], 10⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_158803

theorem PEqualNP.Outside.L_meta_158803 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1175527807545004112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_158803.C_, PEqualNP.Outside.L_meta_158803.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
