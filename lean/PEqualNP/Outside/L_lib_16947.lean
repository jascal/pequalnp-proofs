import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16947

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_lib_16947

theorem PEqualNP.Outside.L_lib_16947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655733439758713032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16947.C_, PEqualNP.Outside.L_lib_16947.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
