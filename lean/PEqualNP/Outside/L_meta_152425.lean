import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152425

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.and, [12, 4]⟩], 13⟩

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

end PEqualNP.Outside.L_meta_152425

theorem PEqualNP.Outside.L_meta_152425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688448095624888320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_152425.C_, PEqualNP.Outside.L_meta_152425.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
