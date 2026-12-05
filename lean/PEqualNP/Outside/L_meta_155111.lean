import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155111

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.and, [9, 9]⟩, ⟨GateOp.or, [7, 10]⟩], 11⟩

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

end PEqualNP.Outside.L_meta_155111

theorem PEqualNP.Outside.L_meta_155111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316376667610965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_155111.C_, PEqualNP.Outside.L_meta_155111.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
