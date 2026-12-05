import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157622

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.not, [12]⟩], 13⟩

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

end PEqualNP.Outside.L_meta_157622

theorem PEqualNP.Outside.L_meta_157622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152868728048713727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_157622.C_, PEqualNP.Outside.L_meta_157622.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
