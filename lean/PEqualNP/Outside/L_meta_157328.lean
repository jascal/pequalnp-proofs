import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157328

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_157328

theorem PEqualNP.Outside.L_meta_157328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343644009090842709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_157328.C_, PEqualNP.Outside.L_meta_157328.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
