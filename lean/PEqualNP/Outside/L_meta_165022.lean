import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165022

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [10, 11]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_165022

theorem PEqualNP.Outside.L_meta_165022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961131655725056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165022.C_, PEqualNP.Outside.L_meta_165022.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
