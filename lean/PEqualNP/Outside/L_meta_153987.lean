import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153987

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [2, 0]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [11, 2]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_153987

theorem PEqualNP.Outside.L_meta_153987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787390436096081920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153987.C_, PEqualNP.Outside.L_meta_153987.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
