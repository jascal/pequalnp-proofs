import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156080

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.and, [10, 9]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_156080

theorem PEqualNP.Outside.L_meta_156080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450014272953000448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_156080.C_, PEqualNP.Outside.L_meta_156080.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
