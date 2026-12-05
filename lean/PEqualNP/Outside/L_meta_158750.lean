import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158750

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [9, 10]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_158750

theorem PEqualNP.Outside.L_meta_158750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637307040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_158750.C_, PEqualNP.Outside.L_meta_158750.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
