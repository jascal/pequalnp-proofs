import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154480

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [9, 8]⟩], 10⟩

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

end PEqualNP.Outside.L_meta_154480

theorem PEqualNP.Outside.L_meta_154480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443648218332201045 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_154480.C_, PEqualNP.Outside.L_meta_154480.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
