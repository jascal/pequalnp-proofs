import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144054

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.and, [4, 8]⟩], 9⟩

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

end PEqualNP.Outside.L_meta_144054

theorem PEqualNP.Outside.L_meta_144054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082425536512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144054.C_, PEqualNP.Outside.L_meta_144054.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
