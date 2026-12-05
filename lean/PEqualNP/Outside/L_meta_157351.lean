import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157351

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [6, 11]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_157351

theorem PEqualNP.Outside.L_meta_157351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446705577917668604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_157351.C_, PEqualNP.Outside.L_meta_157351.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
