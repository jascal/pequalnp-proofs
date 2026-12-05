import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25411 : ∀ (L : Language Bool) (n : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x : Fin n → Bool, f x = true ↔ List.ofFn x ∈ L) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    ((∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) ↔ C.Decides L n) := by
  intro L n f hf C
  constructor
  · intro h x hx
    subst hx
    have := h (fun i => x.get i)
    rw [List.ofFn_get] at this
    rw [this, hf, List.ofFn_get]
  · intro h x
    have h1 := h (List.ofFn x) (by simp)
    have h2 := hf x
    cases hc : C.eval (List.ofFn x) <;> cases hfx : f x <;> simp_all
