import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25448_aux

open MvPolynomial

/-- The set of polynomials reachable by a degree-one certificate. -/
def Cert (n : ℕ) (adj : Fin n → Fin n → Bool) (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  ∃ (d : Fin n → Fin n → Fin n → ZMod 2) (q : Fin n → ZMod 2),
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            ((Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2)))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2))))
      = p

theorem cert_zero (n : ℕ) (adj : Fin n → Fin n → Bool) : Cert n adj 0 := by
  refine ⟨fun _ _ _ => 0, fun _ => 0, ?_⟩
  simp

theorem cert_add {n : ℕ} {adj : Fin n → Fin n → Bool} {p p' : MvPolynomial (Fin n) (ZMod 2)}
    (h : Cert n adj p) (h' : Cert n adj p') : Cert n adj (p + p') := by
  obtain ⟨d, q, h⟩ := h
  obtain ⟨d', q', h'⟩ := h'
  refine ⟨fun u v w => d u v w + d' u v w, fun v => q v + q' v, ?_⟩
  rw [← h, ← h']
  have e : ∀ u v : Fin n,
      (if u.val < v.val ∧ adj u v = true then
            ((Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w + d' u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2))) =
      (if u.val < v.val ∧ adj u v = true then
            ((Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2))) +
      (if u.val < v.val ∧ adj u v = true then
            ((Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d' u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2))) := by
    intro u v
    split_ifs
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
    · simp
  have e2 : (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v + q' v) * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2)))) =
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2)))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q' v) * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [map_add, add_mul]
  rw [e2, Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => e u v))]
  simp only [Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem cert_vertex {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n) :
    Cert n adj (X v ^ (3 : ℕ) + 1) := by
  refine ⟨fun _ _ _ => 0, fun x => if x = v then 1 else 0, ?_⟩
  simp only [map_zero, zero_mul, Finset.sum_const_zero, ite_self, zero_add]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

theorem cert_lt {n : ℕ} (adj : Fin n → Fin n → Bool) (u v w : Fin n) (huv : u.val < v.val)
    (ha : adj u v = true) :
    Cert n adj (X w * (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))) := by
  refine ⟨fun a b c => if a = u ∧ b = v ∧ c = w then 1 else 0, fun _ => 0, ?_⟩
  simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · have hc : (u.val < v.val ∧ adj u v = true) := ⟨huv, ha⟩
      simp only [hc]
      rw [Finset.sum_eq_single w]
      · simp
      · intro c _ hc
        simp [hc]
      · intro hw
        exact absurd (Finset.mem_univ w) hw
    · intro b _ hb
      simp [hb]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · intro a _ ha'
    simp [ha']
  · intro hu
    exact absurd (Finset.mem_univ u) hu

theorem cert_edge {n : ℕ} (adj : Fin n → Fin n → Bool) (hloop : ∀ u : Fin n, adj u u = false)
    (hsym : ∀ u v : Fin n, adj u v = adj v u) (u v w : Fin n) (ha : adj u v = true) :
    Cert n adj (X w * (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))) := by
  rcases lt_trichotomy u.val v.val with h | h | h
  · exact cert_lt adj u v w h ha
  · have : u = v := Fin.ext h
    rw [this, hloop] at ha
    exact absurd ha (by simp)
  · have e : (X w * (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ)) : MvPolynomial (Fin n) (ZMod 2)) =
        X w * (X v ^ (2 : ℕ) + X v * X u + X u ^ (2 : ℕ)) := by ring
    rw [e]
    exact cert_lt adj v u w h (by rw [hsym]; exact ha)

theorem cert_sum {n : ℕ} (adj : Fin n → Fin n → Bool) (f : ℕ → MvPolynomial (Fin n) (ZMod 2)) :
    ∀ N : ℕ, (∀ i : ℕ, i < N → Cert n adj (f i)) → Cert n adj ((Finset.range N).sum f) := by
  intro N
  induction N with
  | zero => intro _; simpa using cert_zero n adj
  | succ N ih =>
    intro h
    rw [Finset.sum_range_succ]
    exact cert_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h N (Nat.lt_succ_self N))

theorem two_zero (n : ℕ) : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
  have e : (2 : ZMod 2) = 0 := by decide
  have e2 : (C (2 : ZMod 2) : MvPolynomial (Fin n) (ZMod 2)) = 0 := by rw [e, map_zero]
  rwa [map_ofNat] at e2

theorem tele {n : ℕ} (g : ℕ → MvPolynomial (Fin n) (ZMod 2)) :
    ∀ N : ℕ, (Finset.range N).sum (fun i => g i + g (i + 1)) = g 0 + g N := by
  intro N
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; linear_combination (-(g 0)) * two_zero n
  | succ N ih => rw [Finset.sum_range_succ, ih]; linear_combination (g N) * two_zero n

end PEqualNP.Outside.L_lib_25448_aux

theorem PEqualNP.Outside.L_lib_25448 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (h : Fin n) (j : ℕ) (r : ℕ → Fin n),
    (∀ i : ℕ, i < 2 * j + 1 → adj h (r i) = true ∧ adj (r i) (r (i + 1)) = true) →
    r (2 * j + 1) = r 0 →
    let X (v : Fin n) : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X v
    let C (a : ZMod 2) : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.C a
    ∃ (d : Fin n → Fin n → Fin n → ZMod 2) (q : Fin n → ZMod 2),
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            ((Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) (ZMod 2)))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) + (1 : MvPolynomial (Fin n) (ZMod 2))))
      = (1 : MvPolynomial (Fin n) (ZMod 2)) := by
  intro n adj hloop hsym h j r hr hclose X C
  have key : PEqualNP.Outside.L_lib_25448_aux.Cert n adj 1 := by
    have hs := PEqualNP.Outside.L_lib_25448_aux.cert_sum adj
      (fun i => (MvPolynomial.X (r i) + MvPolynomial.X (r (i + 1))) *
          (MvPolynomial.X h ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r i) + MvPolynomial.X (r i) ^ (2 : ℕ)) +
        (MvPolynomial.X (r i) + MvPolynomial.X (r (i + 1))) *
          (MvPolynomial.X h ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) +
        MvPolynomial.X (r (i + 1)) *
          (MvPolynomial.X (r i) ^ (2 : ℕ) + MvPolynomial.X (r i) * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) +
        (MvPolynomial.X (r i) ^ (3 : ℕ) + 1)) (2 * j + 1) (by
      intro i hi
      have h1 := (hr i hi).1
      have h2 := (hr i hi).2
      have h3 : adj h (r (i + 1)) = true := by
        by_cases hi' : i + 1 < 2 * j + 1
        · exact (hr (i + 1) hi').1
        · have : i + 1 = 2 * j + 1 := by omega
          rw [this, hclose]
          exact (hr 0 (by omega)).1
      refine PEqualNP.Outside.L_lib_25448_aux.cert_add (PEqualNP.Outside.L_lib_25448_aux.cert_add
        (PEqualNP.Outside.L_lib_25448_aux.cert_add ?_ ?_) ?_) ?_
      · rw [add_mul]
        exact PEqualNP.Outside.L_lib_25448_aux.cert_add
          (PEqualNP.Outside.L_lib_25448_aux.cert_edge adj hloop hsym _ _ _ h1)
          (PEqualNP.Outside.L_lib_25448_aux.cert_edge adj hloop hsym _ _ _ h1)
      · rw [add_mul]
        exact PEqualNP.Outside.L_lib_25448_aux.cert_add
          (PEqualNP.Outside.L_lib_25448_aux.cert_edge adj hloop hsym _ _ _ h3)
          (PEqualNP.Outside.L_lib_25448_aux.cert_edge adj hloop hsym _ _ _ h3)
      · exact PEqualNP.Outside.L_lib_25448_aux.cert_edge adj hloop hsym _ _ _ h2
      · exact PEqualNP.Outside.L_lib_25448_aux.cert_vertex adj _)
    have e : (Finset.range (2 * j + 1)).sum (fun i =>
        (MvPolynomial.X (r i) + MvPolynomial.X (r (i + 1))) *
          (MvPolynomial.X h ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r i) + MvPolynomial.X (r i) ^ (2 : ℕ)) +
        (MvPolynomial.X (r i) + MvPolynomial.X (r (i + 1))) *
          (MvPolynomial.X h ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) +
        MvPolynomial.X (r (i + 1)) *
          (MvPolynomial.X (r i) ^ (2 : ℕ) + MvPolynomial.X (r i) * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) +
        (MvPolynomial.X (r i) ^ (3 : ℕ) + 1)) = (1 : MvPolynomial (Fin n) (ZMod 2)) := by
      have t2 := PEqualNP.Outside.L_lib_25448_aux.two_zero n
      have step : ∀ i : ℕ,
          (MvPolynomial.X (r i) + MvPolynomial.X (r (i + 1))) *
            (MvPolynomial.X h ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r i) + MvPolynomial.X (r i) ^ (2 : ℕ)) +
          (MvPolynomial.X (r i) + MvPolynomial.X (r (i + 1))) *
            (MvPolynomial.X h ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) +
          MvPolynomial.X (r (i + 1)) *
            (MvPolynomial.X (r i) ^ (2 : ℕ) + MvPolynomial.X (r i) * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) +
          (MvPolynomial.X (r i) ^ (3 : ℕ) + 1) =
          ((MvPolynomial.X h * MvPolynomial.X (r i) ^ (2 : ℕ) + MvPolynomial.X h * MvPolynomial.X (r (i + 1)) ^ (2 : ℕ)) + 1 :
            MvPolynomial (Fin n) (ZMod 2)) := by
        intro i
        linear_combination (MvPolynomial.X h ^ 2 * MvPolynomial.X (r i) + MvPolynomial.X h ^ 2 * MvPolynomial.X (r (i + 1))
          + MvPolynomial.X h * MvPolynomial.X (r i) * MvPolynomial.X (r (i + 1))
          + MvPolynomial.X (r i) ^ 2 * MvPolynomial.X (r (i + 1)) + MvPolynomial.X (r i) * MvPolynomial.X (r (i + 1)) ^ 2
          + MvPolynomial.X (r i) ^ 3 + MvPolynomial.X (r (i + 1)) ^ 3) * t2
      simp only [step]
      rw [Finset.sum_add_distrib, PEqualNP.Outside.L_lib_25448_aux.tele (fun i => MvPolynomial.X h * MvPolynomial.X (r i) ^ (2 : ℕ)) (2 * j + 1)]
      simp only [hclose, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      linear_combination (MvPolynomial.X h * MvPolynomial.X (r 0) ^ 2 + (j : MvPolynomial (Fin n) (ZMod 2))) * t2
    rw [e] at hs
    exact hs
  exact key
