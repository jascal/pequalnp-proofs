import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152536

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [9, 11]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_152536

theorem PEqualNP.Outside.L_meta_152536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281473533913600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152536.C_, PEqualNP.Outside.L_meta_152536.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
