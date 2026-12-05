import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156146

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [10, 6]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_156146

theorem PEqualNP.Outside.L_meta_156146 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57702365943365631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_156146.C_, PEqualNP.Outside.L_meta_156146.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
