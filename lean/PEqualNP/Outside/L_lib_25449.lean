import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25449_aux

/-- the three cube roots of one in a ring with a root w of t^2 + t + 1 -/
def col {K : Type} [CommRing K] (w : K) (t : Fin 3) : K := if t = 0 then 1 else if t = 1 then w else w + 1

/-- the indicator of the root al among the three cube roots -/
def Lg {K : Type} [CommRing K] (al x : K) : K := al * x ^ 2 + al ^ 2 * x + 1

theorem col_cube {K : Type} [CommRing K] (w : K) (hw : w ^ 2 + w + 1 = 0) (h2 : (2 : K) = 0) (t : Fin 3) :
    col w t ^ 3 = 1 := by
  fin_cases t
  · simp [col]
  · simp only [col, Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, ite_true]
    linear_combination (w - 1) * hw
  · simp [col]
    linear_combination w * hw + (w ^ 2 + w) * h2

theorem Lg_sum {K : Type} [CommRing K] (w : K) (h2 : (2 : K) = 0) (x : K) :
    (Finset.univ : Finset (Fin 3)).sum (fun t => Lg (col w t) x) = 1 := by
  rw [Fin.sum_univ_three]
  simp [col, Lg]
  linear_combination ((1 + w) * x ^ 2 + (1 + w + w ^ 2) * x + 1) * h2

theorem ident {K : Type} [CommRing K] (α x y : K) (hα : α ^ 3 = 1) (h2 : (2 : K) = 0) :
    Lg α x * Lg α y = (α * Lg α x * Lg α y) * (x ^ 2 + x * y + y ^ 2) +
      (α ^ 2 * Lg α y * (x + y + α)) * (x ^ 3 + 1) + (α ^ 2 * Lg α x * y) * (y ^ 3 + 1) := by
  unfold Lg
  linear_combination (-2*x^4*y^2 - 2*x^4*y*α - 2*x^3*y^3 - 4*x^3*y^2*α - 2*x^3*y*α^2 - 2*x^3 - 2*x^2*y^4 - 2*x^2*y^3*α - x^2*y^2*α^2 - 2*x^2*y - 2*x*y^4*α - x*y^3*α^2 - 2*x*y^2 - x*y*α - 2*y^3 - 2*y^2*α - y*α^2 - 1) * hα +
    (-x^4*y^2 - x^4*y*α - x^4*α^2 - x^3*y^3 - 2*x^3*y^2*α - 2*x^3*y*α^2 - x^3 - x^2*y^4 - x^2*y^3*α - x^2*y^2*α^2 - x^2*y - x*y^4*α - x*y^3*α^2 - x*y^2 - x*y*α - y^4*α^2 - y^3 - y^2*α - y*α^2) * h2

/-- the elements of an algebra S reachable as a certificate with coefficients in S -/
def Cert (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Type) [CommRing S] [Algebra (MvPolynomial (Fin n) (ZMod 2)) S]
    (p : S) : Prop :=
  ∃ (a : Fin n → S) (b : Fin n → Fin n → S),
    (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        (MvPolynomial.X v ^ (3 : ℕ) + 1 : MvPolynomial (Fin n) (ZMod 2)) • a v) +
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ (2 : ℕ) :
              MvPolynomial (Fin n) (ZMod 2)) • b u v
          else (0 : S)))
      = p

section
variable {n : ℕ} {adj : Fin n → Fin n → Bool} {S : Type} [CommRing S] [Algebra (MvPolynomial (Fin n) (ZMod 2)) S]

theorem cert_zero : Cert n adj S 0 := by
  refine ⟨fun _ => 0, fun _ _ => 0, ?_⟩
  simp

theorem cert_add {p p' : S} (h : Cert n adj S p) (h' : Cert n adj S p') : Cert n adj S (p + p') := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', h'⟩ := h'
  refine ⟨fun v => a v + a' v, fun u v => b u v + b' u v, ?_⟩
  rw [← h, ← h']
  have e : ∀ u v : Fin n,
      (if u.val < v.val ∧ adj u v = true then
            (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ (2 : ℕ) :
              MvPolynomial (Fin n) (ZMod 2)) • (b u v + b' u v)
          else (0 : S)) =
      (if u.val < v.val ∧ adj u v = true then
            (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ (2 : ℕ) :
              MvPolynomial (Fin n) (ZMod 2)) • b u v
          else (0 : S)) +
      (if u.val < v.val ∧ adj u v = true then
            (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ (2 : ℕ) :
              MvPolynomial (Fin n) (ZMod 2)) • b' u v
          else (0 : S)) := by
    intro u v
    split_ifs
    · rw [smul_add]
    · simp
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => e u v))]
  simp only [Finset.sum_add_distrib, smul_add]
  exact add_add_add_comm _ _ _ _

theorem cert_mul {p : S} (z : S) (h : Cert n adj S p) : Cert n adj S (z * p) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨fun v => z * a v, fun u v => z * b u v, ?_⟩
  rw [← h, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [mul_smul_comm]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs
    · rw [mul_smul_comm]
    · rw [mul_zero]

theorem cert_vertex (v : Fin n) :
    Cert n adj S (algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) ^ 3 + 1) := by
  refine ⟨fun x => if x = v then 1 else 0, fun _ _ => 0, ?_⟩
  simp only [smul_zero, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single v]
  · simp [Algebra.smul_def]
  · intro b _ hb
    simp [hb]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

theorem cert_lt (u v : Fin n) (huv : u.val < v.val) (ha : adj u v = true) :
    Cert n adj S (algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) ^ 2 +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) *
        algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) ^ 2) := by
  refine ⟨fun _ => 0, fun x y => if x = u ∧ y = v then 1 else 0, ?_⟩
  simp only [smul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · have hc : (u.val < v.val ∧ adj u v = true) := ⟨huv, ha⟩
      simp [hc, Algebra.smul_def]
    · intro b _ hb
      simp [hb]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · intro a _ ha'
    simp [ha']
  · intro hu
    exact absurd (Finset.mem_univ u) hu

theorem cert_edge (hloop : ∀ u : Fin n, adj u u = false) (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (u v : Fin n) (ha : adj u v = true) :
    Cert n adj S (algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) ^ 2 +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) *
        algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) ^ 2) := by
  rcases lt_trichotomy u.val v.val with h | h | h
  · exact cert_lt u v h ha
  · have : u = v := Fin.ext h
    rw [this, hloop] at ha
    exact absurd ha (by simp)
  · have e : algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) ^ 2 +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) *
        algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) ^ 2 =
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) ^ 2 +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v) *
        algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) +
      algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X u) ^ 2 := by ring
    rw [e]
    exact cert_lt v u h (by rw [hsym]; exact ha)

/-- with a root w of t^2 + t + 1 in a ring of characteristic two: no proper colouring gives a certificate of one -/
theorem cert_one (hloop : ∀ u : Fin n, adj u u = false) (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (hno : ¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n, adj u v = true → c u ≠ c v)
    (w : S) (hw : w ^ 2 + w + 1 = 0) (h2 : (2 : S) = 0) : Cert n adj S 1 := by
  have h1 : (1 : S) = (Finset.univ : Finset (Fin n → Fin 3)).sum (fun c =>
      (Finset.univ : Finset (Fin n)).prod (fun v =>
        Lg (col w (c v)) (algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v)))) := by
    have := Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset (Fin 3)))
      (f := fun (v : Fin n) (t : Fin 3) =>
        Lg (col w t) (algebraMap (MvPolynomial (Fin n) (ZMod 2)) S (MvPolynomial.X v)))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp only [Lg_sum w h2, Finset.prod_const_one]
  rw [h1]
  refine Finset.sum_induction _ (Cert n adj S) (fun _ _ => cert_add) cert_zero ?_
  intro c _
  have hex : ∃ u v : Fin n, adj u v = true ∧ c u = c v := by
    by_contra hcon
    apply hno
    refine ⟨c, fun u v huv hc => hcon ⟨u, v, huv, hc⟩⟩
  obtain ⟨u, v, huv, hc⟩ := hex
  have hvu : v ≠ u := by
    intro e
    rw [e, hloop] at huv
    exact absurd huv (by simp)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.2 ⟨hvu, Finset.mem_univ v⟩)]
  rw [← hc, ← mul_assoc, mul_comm]
  apply cert_mul
  rw [ident _ _ _ (col_cube w hw h2 (c u)) h2]
  exact cert_add (cert_add (cert_mul _ (cert_edge hloop hsym u v huv)) (cert_mul _ (cert_vertex u)))
    (cert_mul _ (cert_vertex v))

end

theorem fmonic (n : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2))).Monic := by
  monicity!

theorem fdeg (n : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2))).natDegree = 2 := by
  compute_degree!

theorem exPhi (n : ℕ) :
    ∃ Φ : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2)))
      →ₗ[MvPolynomial (Fin n) (ZMod 2)] MvPolynomial (Fin n) (ZMod 2), Φ 1 = 1 := by
  have h0 : 0 < (AdjoinRoot.powerBasis' (fmonic n)).dim := by
    rw [AdjoinRoot.powerBasis'_dim, fdeg]
    omega
  refine ⟨(AdjoinRoot.powerBasis' (fmonic n)).basis.coord ⟨0, h0⟩, ?_⟩
  have e : (1 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2)))) =
      (AdjoinRoot.powerBasis' (fmonic n)).basis ⟨0, h0⟩ := by
    rw [PowerBasis.coe_basis]
    simp
  refine (congrArg _ e).trans ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem final (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u : Fin n, adj u u = false) (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (hno : ¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n, adj u v = true → c u ≠ c v) :
    ∃ (a : Fin n → MvPolynomial (Fin n) (ZMod 2)) (b : Fin n → Fin n → MvPolynomial (Fin n) (ZMod 2)),
    (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        a v * (MvPolynomial.X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2)))) +
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            b u v * (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2))))
      = (1 : MvPolynomial (Fin n) (ZMod 2)) := by
  have hw : (AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2)))) ^ 2 +
      AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2))) + 1 = 0 := by
    have := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2)))
    simpa using this
  have h2 : (2 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2)))) = 0 := by
    have e : (2 : ZMod 2) = 0 := by decide
    have e1 : (MvPolynomial.C (2 : ZMod 2) : MvPolynomial (Fin n) (ZMod 2)) = 0 := by rw [e, map_zero]
    rw [map_ofNat] at e1
    have e2 := congrArg (algebraMap (MvPolynomial (Fin n) (ZMod 2))
      (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (MvPolynomial (Fin n) (ZMod 2))))) e1
    rwa [map_ofNat, map_zero] at e2
  obtain ⟨a, b, hab⟩ := cert_one (S := AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 :
    Polynomial (MvPolynomial (Fin n) (ZMod 2)))) hloop hsym hno _ hw h2
  obtain ⟨Φ, hΦ⟩ := exPhi n
  refine ⟨fun v => Φ (a v), fun u v => Φ (b u v), ?_⟩
  have key := congrArg Φ hab
  rw [hΦ, map_add, map_sum, map_sum] at key
  refine Eq.trans ?_ key
  congr 1
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs
    · rw [map_smul, smul_eq_mul, mul_comm]
    · rw [map_zero]

end PEqualNP.Outside.L_lib_25449_aux

theorem PEqualNP.Outside.L_lib_25449 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n, adj u v = true → c u ≠ c v) →
  let X (v : Fin n) : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X v
  ∃ (a : Fin n → MvPolynomial (Fin n) (ZMod 2)) (b : Fin n → Fin n → MvPolynomial (Fin n) (ZMod 2)),
    (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        a v * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2)))) +
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            b u v * (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2))))
      = (1 : MvPolynomial (Fin n) (ZMod 2)) := by
  intro n adj hloop hsym hno X
  exact PEqualNP.Outside.L_lib_25449_aux.final n adj hloop hsym hno
