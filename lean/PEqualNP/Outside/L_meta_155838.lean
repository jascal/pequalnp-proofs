import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155838

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.not, [11]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_155838

theorem PEqualNP.Outside.L_meta_155838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3435973853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155838.C_, PEqualNP.Outside.L_meta_155838.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
