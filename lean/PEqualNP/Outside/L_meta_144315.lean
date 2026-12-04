import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144315

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.not, [8]⟩], 9⟩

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

end PEqualNP.Outside.L_meta_144315

theorem PEqualNP.Outside.L_meta_144315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214378477055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_144315.C_, PEqualNP.Outside.L_meta_144315.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
