import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166349

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [8, 10]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_166349

theorem PEqualNP.Outside.L_meta_166349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084478052036771839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166349.C_, PEqualNP.Outside.L_meta_166349.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
