import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159431

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [10, 9]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_159431

theorem PEqualNP.Outside.L_meta_159431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727309593198784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_159431.C_, PEqualNP.Outside.L_meta_159431.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
