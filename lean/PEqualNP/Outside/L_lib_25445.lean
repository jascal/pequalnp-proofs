import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25445 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool)
  (a : Fin n → MvPolynomial (Fin n) (ZMod 2))
  (b : Fin n → Fin n → MvPolynomial (Fin n) (ZMod 2)),
  let X (v : Fin n) : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X v
  ((Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
      a v * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2)))) +
    (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        if u.val < v.val ∧ adj u v = true then
          b u v * (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
        else (0 : MvPolynomial (Fin n) (ZMod 2))))
    = (1 : MvPolynomial (Fin n) (ZMod 2))) →
  ¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n, adj u v = true → c u ≠ c v := by
  intro n adj a b X hid hex
  obtain ⟨c, hc⟩ := hex
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).degree ≠ 0 := by
    have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).degree = 2 := by
      compute_degree!
    rw [this]
    decide
  have : Nontrivial (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))) :=
    AdjoinRoot.nontrivial _ hdeg
  have h : (AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))) ^ 2 +
      AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + 1 = 0 := by
    have := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
    simpa using this
  generalize AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) = ω at h
  have h2 : (2 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))) = 0 := by
    have e : (2 : ZMod 2) = 0 := by decide
    have e2 : algebraMap (ZMod 2) (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))) 2 = 0 := by
      rw [e, map_zero]
    rwa [map_ofNat] at e2
  have cube : ∀ t : Fin 3, (if t = 0 then (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
      else if t = 1 then ω else ω + 1) ^ 3 + 1 = 0 := by
    intro t
    fin_cases t
    · simp only [Fin.zero_eta, ite_true]
      linear_combination h2
    · simp
      linear_combination (ω - 1) * h + h2
    · simp
      linear_combination (ω + 2) * h
  have pair : ∀ s t : Fin 3, s ≠ t →
      (if s = 0 then (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
        else if s = 1 then ω else ω + 1) ^ 2 +
      (if s = 0 then (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
        else if s = 1 then ω else ω + 1) *
      (if t = 0 then (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
        else if t = 1 then ω else ω + 1) +
      (if t = 0 then (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
        else if t = 1 then ω else ω + 1) ^ 2 = 0 := by
    intro s t hst
    fin_cases s <;> fin_cases t <;> simp at hst ⊢
    · linear_combination h
    · linear_combination h + (ω + 1) * h2
    · linear_combination h
    · linear_combination 3 * h - h2
    · linear_combination h + (ω + 1) * h2
    · linear_combination 3 * h - h2
  have key := congrArg (MvPolynomial.aeval (fun v : Fin n =>
      (if c v = 0 then (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
        else if c v = 1 then ω else ω + 1))) hid
  simp only [map_add, map_sum, map_mul, map_pow, map_one, X, MvPolynomial.aeval_X, cube, mul_zero,
    Finset.sum_const_zero, zero_add] at key
  rw [Finset.sum_eq_zero] at key
  · exact zero_ne_one key
  · intro u _
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with huv
    · simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, pair _ _ (hc u v huv.2), mul_zero]
    · simp
