import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25450_aux

/-- built by joins from graphs holding k + 1 pairwise adjacent vertices (the closure, stated over every closed class) -/
def D (k n : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
    ∀ C : (s : ℕ) → (Fin s → Fin s → Bool) → Prop,
      (∀ (s : ℕ) (g : Fin s → Fin s → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
          (∃ f : Fin (k + 1) → Fin s, ∀ i j, i ≠ j → g (f i) (f j) = true) → C s g) →
      (∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
          (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
          (x1 y1 : Fin n1) (x2 y2 : Fin n2),
          C n1 adj1 → C n2 adj2 →
          (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
          adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
          (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
          (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
          adjH (f1 y1) (f2 y2) = true →
          C m adjH) →
      C n adj

/-- non-adjacency transitive: a colouring with values below k on A, or k + 1 pairwise adjacent vertices in A -/
theorem multi (n : ℕ) (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u)
    (htr : ∀ a b c, adj a b = false → adj b c = false → adj a c = false) :
    ∀ (k : ℕ) (A : Finset (Fin n)),
      (∃ c : Fin n → ℕ, (∀ v ∈ A, c v < k) ∧ ∀ u ∈ A, ∀ v ∈ A, adj u v = true → c u ≠ c v) ∨
      (∃ f : Fin (k + 1) → Fin n, (∀ i, f i ∈ A) ∧ ∀ i j, i ≠ j → adj (f i) (f j) = true) := by
  intro k
  induction k with
  | zero =>
    intro A
    rcases Finset.eq_empty_or_nonempty A with he | ⟨a, ha⟩
    · left
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro v hv
        rw [he] at hv
        exact absurd hv (Finset.notMem_empty _)
      · intro u hu
        rw [he] at hu
        exact absurd hu (Finset.notMem_empty _)
    · right
      refine ⟨fun _ => a, fun _ => ha, ?_⟩
      intro i j hij
      exact absurd (Fin.ext (by omega)) hij
  | succ k ih =>
    intro A
    rcases Finset.eq_empty_or_nonempty A with he | ⟨a, ha⟩
    · left
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro v hv
        rw [he] at hv
        exact absurd hv (Finset.notMem_empty _)
      · intro u hu
        rw [he] at hu
        exact absurd hu (Finset.notMem_empty _)
    · rcases ih (A.filter fun v => adj a v = true) with ⟨c, hc1, hc2⟩ | ⟨f, hf1, hf2⟩
      · left
        refine ⟨fun v => if adj a v = true then c v else k, ?_, ?_⟩
        · intro v hv
          by_cases h : adj a v = true
          · simp only [h, ite_true]
            exact Nat.lt_succ_of_lt (hc1 v (Finset.mem_filter.2 ⟨hv, h⟩))
          · simp only [h]
            exact Nat.lt_succ_self k
        · intro u hu v hv huv
          by_cases h1 : adj a u = true
          · by_cases h2 : adj a v = true
            · simp only [h1, h2, ite_true]
              exact hc2 u (Finset.mem_filter.2 ⟨hu, h1⟩) v (Finset.mem_filter.2 ⟨hv, h2⟩) huv
            · simp only [h1, h2, ite_true]
              exact Nat.ne_of_lt (hc1 u (Finset.mem_filter.2 ⟨hu, h1⟩))
          · by_cases h2 : adj a v = true
            · simp only [h1, h2, ite_true]
              exact Ne.symm (Nat.ne_of_lt (hc1 v (Finset.mem_filter.2 ⟨hv, h2⟩)))
            · exfalso
              have e1 : adj u a = false := by
                rw [hs]
                simpa using h1
              have e2 : adj a v = false := by simpa using h2
              rw [htr u a v e1 e2] at huv
              exact absurd huv (by simp)
      · right
        refine ⟨Fin.cons a f, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using ha
          · simpa using (Finset.mem_filter.1 (hf1 i)).1
        · intro i j
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · intro h
            exact absurd rfl h
          · intro _
            simpa using (Finset.mem_filter.1 (hf1 j)).2
          · intro _
            rw [hs]
            simpa using (Finset.mem_filter.1 (hf1 i)).2
          · intro h
            simpa using hf2 i j (fun e => h (congrArg Fin.succ e))

theorem stepcase (k n : ℕ) (adj : Fin n → Fin n → Bool)
    (hs : ∀ u v, adj u v = adj v u) (hl : ∀ u, adj u u = false)
    (hno : ¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v)
    (ih : ∀ adj' : Fin n → Fin n → Bool, (∀ u v, adj' u v = adj' v u) → (∀ u, adj' u u = false) →
      (Finset.univ.filter fun p : Fin n × Fin n => adj' p.1 p.2 = false).card <
        (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = false).card →
      (¬ ∃ c : Fin n → Fin k, ∀ u v, adj' u v = true → c u ≠ c v) → D k n adj') :
    D k n adj := by
  by_cases htr : ∀ a b c, adj a b = false → adj b c = false → adj a c = false
  · rcases multi n adj hs htr k Finset.univ with ⟨c, hc1, hc2⟩ | ⟨f, _, hf2⟩
    · exfalso
      apply hno
      exact ⟨fun v => ⟨c v, hc1 v (Finset.mem_univ v)⟩,
        fun u v huv e => hc2 u (Finset.mem_univ u) v (Finset.mem_univ v) huv (congrArg Fin.val e)⟩
    · intro C hb _
      exact hb n adj hs hl ⟨f, hf2⟩
  · push Not at htr
    obtain ⟨a, b, c, hab, hbc, hac⟩ := htr
    have hac' : adj a c = true := by simpa using hac
    have hne1 : a ≠ b := by
      intro e
      rw [e, hbc] at hac'
      exact absurd hac' (by simp)
    have hne2 : b ≠ c := by
      intro e
      rw [← e, hab] at hac'
      exact absurd hac' (by simp)
    have hba : adj b a = false := by rw [hs]; exact hab
    have aux : ∀ y : Fin n, y ≠ b → adj b y = false →
        D k n (fun u v => adj u v || decide (u = b ∧ v = y) || decide (u = y ∧ v = b)) := by
      intro y hyb hby
      apply ih
      · intro u v
        rw [hs u v]
        by_cases e1 : u = b <;> by_cases e2 : v = y <;> by_cases e3 : u = y <;> by_cases e4 : v = b <;>
          simp [e1, e2, e3, e4]
      · intro u
        simp only [hl, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hyb (h.2.symm.trans h.1), fun h => hyb (h.1.symm.trans h.2)⟩
      · apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(b, y), ?_, ?_⟩
          · simpa using hby
          · simp
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_false_iff] at hp ⊢
          exact hp.1.1
      · rintro ⟨col, hcol⟩
        apply hno
        refine ⟨col, fun u v huv => hcol u v ?_⟩
        simp [huv]
    have d1 := aux a hne1 hba
    have d2 := aux c (Ne.symm hne2) hbc
    intro C hb hj
    refine hj n n n _ _ adj id id b a b c (d1 C hb hj) (d2 C hb hj) hs hl ?_ ?_ rfl ?_ ?_ hac'
    · simp
    · simp
    · intro u v huv h1 h2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at huv
      rcases huv with (h | h) | h
      · exact h
      · exact absurd h h1
      · exact absurd h h2
    · intro u v huv h1 h2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at huv
      rcases huv with (h | h) | h
      · exact h
      · exact absurd h h1
      · exact absurd h h2

theorem compl (k n : ℕ) : ∀ (N : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = false).card < N →
    (¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) → D k n adj := by
  intro N
  induction N with
  | zero =>
    intro adj _ _ h _
    exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro adj hs hl hN hno
    exact stepcase k n adj hs hl hno (fun adj' hs' hl' hlt hno' => ih adj' hs' hl' (by omega) hno')

theorem sound (k n : ℕ) (adj : Fin n → Fin n → Bool) (h : D k n adj) :
    ¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v := by
  refine h (fun s g => ¬ ∃ c : Fin s → Fin k, ∀ u v, g u v = true → c u ≠ c v) ?_ ?_
  · rintro s g _ _ ⟨f, hf⟩ ⟨c, hc⟩
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (f i)) (by simp)
    exact hc _ _ (hf i j hij) e
  · rintro n1 n2 m adj1 adj2 adjH f1 f2 x1 y1 x2 y2 hC1 hC2 _ _ _ _ hf h1 h2 hy ⟨c, hc⟩
    have e1 : c (f1 x1) = c (f1 y1) := by
      by_contra hne
      apply hC1
      refine ⟨fun v => c (f1 v), ?_⟩
      intro u v huv
      by_cases a1 : u = x1 ∧ v = y1
      · rw [a1.1, a1.2]
        exact hne
      · by_cases a2 : u = y1 ∧ v = x1
        · rw [a2.1, a2.2]
          exact Ne.symm hne
        · exact hc _ _ (h1 u v huv a1 a2)
    have e2 : c (f2 x2) = c (f2 y2) := by
      by_contra hne
      apply hC2
      refine ⟨fun v => c (f2 v), ?_⟩
      intro u v huv
      by_cases a1 : u = x2 ∧ v = y2
      · rw [a1.1, a1.2]
        exact hne
      · by_cases a2 : u = y2 ∧ v = x2
        · rw [a2.1, a2.2]
          exact Ne.symm hne
        · exact hc _ _ (h2 u v huv a1 a2)
    refine hc _ _ hy ?_
    rw [← e1, hf, e2]

end PEqualNP.Outside.L_lib_25450_aux

theorem PEqualNP.Outside.L_lib_25450 : ∀ (k n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  ((¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
    ∀ C : (s : ℕ) → (Fin s → Fin s → Bool) → Prop,
      (∀ (s : ℕ) (g : Fin s → Fin s → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
          (∃ f : Fin (k + 1) → Fin s, ∀ i j, i ≠ j → g (f i) (f j) = true) → C s g) →
      (∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
          (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
          (x1 y1 : Fin n1) (x2 y2 : Fin n2),
          C n1 adj1 → C n2 adj2 →
          (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
          adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
          (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
          (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
          adjH (f1 y1) (f2 y2) = true →
          C m adjH) →
      C n adj) := by
  intro k n adj hs hl
  constructor
  · intro hno
    exact PEqualNP.Outside.L_lib_25450_aux.compl k n _ adj hs hl (Nat.lt_succ_self _) hno
  · intro h
    exact PEqualNP.Outside.L_lib_25450_aux.sound k n adj h
