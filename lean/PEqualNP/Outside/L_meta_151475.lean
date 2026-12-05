import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151475

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.not, [9]⟩], 10⟩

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

end PEqualNP.Outside.L_meta_151475

theorem PEqualNP.Outside.L_meta_151475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691270727519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151475.C_, PEqualNP.Outside.L_meta_151475.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
