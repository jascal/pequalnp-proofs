import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167615

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [10, 11]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_167615

theorem PEqualNP.Outside.L_meta_167615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420472347164322304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167615.C_, PEqualNP.Outside.L_meta_167615.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
