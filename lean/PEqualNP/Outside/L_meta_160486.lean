import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160486

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [10, 9]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_160486

theorem PEqualNP.Outside.L_meta_160486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229669696035933184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_160486.C_, PEqualNP.Outside.L_meta_160486.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
