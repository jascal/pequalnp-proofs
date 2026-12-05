import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153969

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [10, 8]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_153969

theorem PEqualNP.Outside.L_meta_153969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738217429981768362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153969.C_, PEqualNP.Outside.L_meta_153969.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
