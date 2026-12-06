import PEqualNP.Defs

/-! L_clb_891 (new statement, no desk row): ONE integer-weight threshold gate on the n*n bits of a graph
(edge uv, u < v, at position un+v, the encoding of L-clb-730 and L-clb-731) decides k-clique exactly when k <= 2 or n <= k.
It is the one-gate case of the threshold-of-thresholds row L-clb-730, and the weighted form of the checked one-MAJ-gate row
L-clb-731 (there the answer is k <= 1 or n <= k: a weighted gate also computes the OR of the edges, k = 2).

Proof. For 3 <= k < n two k-cliques K1, K2 on k+1 vertices and two graphs Y1, Y2 with no k-clique have the same multiset of
edges, so the weighted sums satisfy W(K1) + W(K2) = W(Y1) + W(Y2), against t <= W(K1), t <= W(K2), W(Y1) < t, W(Y2) < t.
The four graphs K1, K2, Y1, Y2, the lemmas pt, clique_of, toNatSet, noY1, noY2 are taken from the public file of checked row
L-clb-731 by synergy321 (PEqualNP.Outside.L_clb_731); the weighted sum, the cases k = 2 and k = n and the assembly are new. -/

namespace PEqualNP.Outside.L_clb_891

theorem idx_lt (n : ℕ) (u v : Fin n) : u.val * n + v.val < n * n := by
  have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
  have hv := v.isLt
  nlinarith

def idx (n : ℕ) (u v : Fin n) : Fin (n * n) := ⟨u.val * n + v.val, idx_lt n u v⟩

theorem idx_div (n : ℕ) (u v : Fin n) : (idx n u v).val / n = u.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact u.elim0)
  show (u.val * n + v.val) / n = u.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.isLt, Nat.zero_add]

theorem idx_mod (n : ℕ) (u v : Fin n) : (idx n u v).val % n = v.val := by
  show (u.val * n + v.val) % n = v.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]

theorem edge_ofFn (n : ℕ) (x : Fin (n * n) → Bool) (u v : Fin n) :
    (List.ofFn x).getD (u.val * n + v.val) false = x (idx n u v) := by
  have h := idx_lt n u v
  simp [List.getD_eq_getElem?_getD, h, idx]

def xOf (n : ℕ) (adj : ℕ → ℕ → Bool) : Fin (n * n) → Bool := fun i => adj (i.val / n) (i.val % n)

def W (n : ℕ) (w : Fin (n * n) → ℤ) (adj : ℕ → ℕ → Bool) : ℤ :=
  ∑ i : Fin (n * n), w i * (if xOf n adj i = true then 1 else 0)

theorem key (n k : ℕ) (w : Fin (n * n) → ℤ) (t : ℤ)
    (h : ∀ x : Fin (n * n) → Bool, ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      t ≤ ∑ i : Fin (n * n), w i * (if x i = true then 1 else 0)))
    (adj : ℕ → ℕ → Bool) :
    t ≤ W n w adj ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true := by
  have h1 := h (xOf n adj)
  rw [show (∑ i : Fin (n * n), w i * (if xOf n adj i = true then 1 else 0)) = W n w adj from rfl] at h1
  rw [← h1]
  constructor
  · rintro ⟨S, hc, hS⟩
    refine ⟨S, hc, fun u hu v hv huv => ?_⟩
    have := hS u hu v hv huv
    rw [edge_ofFn] at this
    simpa [xOf, idx_div, idx_mod] using this
  · rintro ⟨S, hc, hS⟩
    refine ⟨S, hc, fun u hu v hv huv => ?_⟩
    rw [edge_ofFn]
    simpa [xOf, idx_div, idx_mod] using hS u hu v hv huv

theorem tn (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

def K1 (k p q : ℕ) : Bool := decide (p < q ∧ q < k)
def K2 (k p q : ℕ) : Bool := decide (p < q ∧ (q < k - 1 ∨ (q = k ∧ p < k - 1)))
def Y1 (k p q : ℕ) : Bool :=
  decide (p < q ∧ (q < k - 1 ∨ (q = k - 1 ∧ p ≠ 0) ∨ (q = k ∧ p = 0)))
def Y2 (k p q : ℕ) : Bool :=
  decide (p < q ∧ (q < k - 1 ∨ (q = k - 1 ∧ p = 0) ∨ (q = k ∧ p ≠ 0 ∧ p < k - 1)))

theorem pt (k : ℕ) (hk : 3 ≤ k) (p q : ℕ) :
    (K1 k p q).toNat + (K2 k p q).toNat = (Y1 k p q).toNat + (Y2 k p q).toNat := by
  simp only [K1, K2, Y1, Y2, tn]
  split_ifs <;> omega

theorem four (a : ℤ) (b1 b2 b3 b4 : Bool) (h : b1.toNat + b2.toNat = b3.toNat + b4.toNat) :
    (a * (if b1 = true then 1 else 0) + a * (if b2 = true then 1 else 0) : ℤ) =
      a * (if b3 = true then 1 else 0) + a * (if b4 = true then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at h ⊢

theorem W_eq (n k : ℕ) (w : Fin (n * n) → ℤ) (hk : 3 ≤ k) :
    W n w (K1 k) + W n w (K2 k) = W n w (Y1 k) + W n w (Y2 k) := by
  unfold W
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact four (w i) _ _ _ _ (pt k hk (i.val / n) (i.val % n))

theorem clique_of (n k : ℕ) (adj : ℕ → ℕ → Bool) (g : ℕ → ℕ)
    (hlt : ∀ i, i < k → g i < n)
    (hinj : ∀ i, i < k → ∀ j, j < k → g i = g j → i = j)
    (hadj : ∀ i, i < k → ∀ j, j < k → g i < g j → adj (g i) (g j) = true) :
    ∃ S : Finset (Fin n), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true := by
  refine ⟨Finset.univ.image (fun i : Fin k => (⟨g i.val, hlt i.val i.isLt⟩ : Fin n)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Fin.ext (hinj _ i.isLt _ j.isLt (Fin.mk.inj hij))
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact hadj _ i.isLt _ j.isLt huv

theorem toNatSet (n k : ℕ) (adj : ℕ → ℕ → Bool)
    (h : ∃ S : Finset (Fin n), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true) :
    ∃ T : Finset ℕ, T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, a < b → adj a b = true := by
  obtain ⟨S, hc, hS⟩ := h
  refine ⟨S.image Fin.val, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.val_injective, hc]
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hS u hu v hv hab

theorem noY1 (k : ℕ) (hk : 3 ≤ k) (T : Finset ℕ) (hc : T.card = k)
    (h : ∀ a ∈ T, ∀ b ∈ T, a < b → Y1 k a b = true) : False := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hm := T.max'_mem hne
  have hmax : ∀ a ∈ T, a ≤ T.max' hne := fun a ha => T.le_max' a ha
  generalize T.max' hne = m at hm hmax
  have hkey : ∀ a ∈ T, a = m ∨
      (a < m ∧ (m < k - 1 ∨ (m = k - 1 ∧ a ≠ 0) ∨ (m = k ∧ a = 0))) := by
    intro a ha
    by_cases e : a = m
    · exact Or.inl e
    · have hlt : a < m := lt_of_le_of_ne (hmax a ha) e
      have := h a ha m hm hlt
      simp only [Y1, decide_eq_true_eq] at this
      exact Or.inr ⟨hlt, this.2⟩
  by_cases h1 : m < k - 1
  · have hsub : T ⊆ Finset.range (k - 1) := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  by_cases h2 : m = k - 1
  · have hsub : T ⊆ Finset.Ico 1 k := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_Ico]
      omega
    have := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at this
    omega
  by_cases h3 : m = k
  · have hsub : T ⊆ {0, k} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · have hsub : T ⊆ {m} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega

theorem noY2 (k : ℕ) (hk : 3 ≤ k) (T : Finset ℕ) (hc : T.card = k)
    (h : ∀ a ∈ T, ∀ b ∈ T, a < b → Y2 k a b = true) : False := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hm := T.max'_mem hne
  have hmax : ∀ a ∈ T, a ≤ T.max' hne := fun a ha => T.le_max' a ha
  generalize T.max' hne = m at hm hmax
  have hkey : ∀ a ∈ T, a = m ∨
      (a < m ∧ (m < k - 1 ∨ (m = k - 1 ∧ a = 0) ∨ (m = k ∧ a ≠ 0 ∧ a < k - 1))) := by
    intro a ha
    by_cases e : a = m
    · exact Or.inl e
    · have hlt : a < m := lt_of_le_of_ne (hmax a ha) e
      have := h a ha m hm hlt
      simp only [Y2, decide_eq_true_eq] at this
      exact Or.inr ⟨hlt, this.2⟩
  by_cases h1 : m < k - 1
  · have hsub : T ⊆ Finset.range (k - 1) := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  by_cases h2 : m = k - 1
  · have hsub : T ⊆ {0, k - 1} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  by_cases h3 : m = k
  · have hsub : T ⊆ insert k (Finset.Ico 1 (k - 1)) := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp only [Nat.card_Ico] at this
    omega
  · have hsub : T ⊆ {m} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega

theorem forward (n k : ℕ) (w : Fin (n * n) → ℤ) (t : ℤ)
    (h : ∀ x : Fin (n * n) → Bool, ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      t ≤ ∑ i : Fin (n * n), w i * (if x i = true then 1 else 0))) :
    k ≤ 2 ∨ n ≤ k := by
  by_contra hc
  have h3 : 3 ≤ k := by omega
  have hn : k < n := by omega
  have hkey := key n k w t h
  have a1 : t ≤ W n w (K1 k) := by
    rw [hkey]
    apply clique_of n k (K1 k) (fun i => i)
    · intro i hi; omega
    · intro i _ j _ hij; exact hij
    · intro i hi j hj hij
      simp only [K1, decide_eq_true_eq]
      omega
  have a2 : t ≤ W n w (K2 k) := by
    rw [hkey]
    apply clique_of n k (K2 k) (fun i => if i < k - 1 then i else k)
    · intro i hi
      show (if i < k - 1 then i else k) < n
      split_ifs <;> omega
    · intro i hi j hj hij
      have hij' : (if i < k - 1 then i else k) = (if j < k - 1 then j else k) := hij
      split_ifs at hij' <;> omega
    · intro i hi j hj hij
      simp only [K2, decide_eq_true_eq] at hij ⊢
      split_ifs at hij ⊢ <;> omega
  have b1 : ¬ t ≤ W n w (Y1 k) := by
    rw [hkey]
    intro hS
    obtain ⟨T, hc, hT⟩ := toNatSet n k (Y1 k) hS
    exact noY1 k h3 T hc hT
  have b2 : ¬ t ≤ W n w (Y2 k) := by
    rw [hkey]
    intro hS
    obtain ⟨T, hc, hT⟩ := toNatSet n k (Y2 k) hS
    exact noY2 k h3 T hc hT
  have := W_eq n k w h3
  omega

/-- the weight that reads exactly the positions un+v with u < v -/
def wE (n : ℕ) : Fin (n * n) → ℤ := fun i => if i.val / n < i.val % n then 1 else 0

theorem wE_idx (n : ℕ) (u v : Fin n) (huv : u < v) : wE n (idx n u v) = 1 := by
  have : (idx n u v).val / n < (idx n u v).val % n := by
    rw [idx_div, idx_mod]; exact huv
  simp [wE, this]

theorem term_nonneg (n : ℕ) (x : Fin (n * n) → Bool) (i : Fin (n * n)) :
    0 ≤ wE n i * (if x i = true then 1 else 0) := by
  unfold wE
  split_ifs <;> simp

theorem term_le (n : ℕ) (x : Fin (n * n) → Bool) (i : Fin (n * n)) :
    wE n i * (if x i = true then 1 else 0) ≤ wE n i := by
  unfold wE
  split_ifs <;> simp

/-- an index read by wE is the position of a pair u < v -/
theorem of_wE (n : ℕ) (i : Fin (n * n)) (hi : i.val / n < i.val % n) :
    ∃ u v : Fin n, u < v ∧ idx n u v = i := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd i.isLt (by simp)
    · exact h
  have hu : i.val / n < n := Nat.div_lt_of_lt_mul i.isLt
  have hv : i.val % n < n := Nat.mod_lt _ hn
  refine ⟨⟨i.val / n, hu⟩, ⟨i.val % n, hv⟩, hi, ?_⟩
  apply Fin.ext
  show i.val / n * n + i.val % n = i.val
  exact Nat.div_add_mod' i.val n

theorem backward (n k : ℕ) (h : k ≤ 2 ∨ n ≤ k) :
    ∃ (w : Fin (n * n) → ℤ) (t : ℤ), ∀ x : Fin (n * n) → Bool,
      ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      t ≤ ∑ i : Fin (n * n), w i * (if x i = true then 1 else 0)) := by
  by_cases hnk : n < k
  · refine ⟨fun _ => 0, 1, fun x => ?_⟩
    constructor
    · rintro ⟨S, hc, -⟩
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
    · intro hh
      simp at hh
  by_cases hk1 : k ≤ 1
  · refine ⟨fun _ => 0, 0, fun x => ?_⟩
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
      refine ⟨S, hS, ?_⟩
      intro u hu v hv huv
      have := Finset.card_le_one.mp (by omega : S.card ≤ 1) u hu v hv
      exact absurd this (ne_of_lt huv)
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨wE n, 1, fun x => ?_⟩
    constructor
    · rintro ⟨S, hc, hS⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have main : ∀ u ∈ S, ∀ v ∈ S, u < v →
          1 ≤ ∑ i : Fin (n * n), wE n i * (if x i = true then 1 else 0) := by
        intro u hu v hv huv
        have e := hS u hu v hv huv
        rw [edge_ofFn] at e
        have h1 : wE n (idx n u v) * (if x (idx n u v) = true then 1 else 0) = 1 := by
          rw [wE_idx n u v huv, e]; simp
        have h2 := Finset.single_le_sum (f := fun i => wE n i * (if x i = true then 1 else 0))
          (fun i _ => term_nonneg n x i) (Finset.mem_univ (idx n u v))
        simp only [h1] at h2
        exact h2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact main a ha b hb hlt
      · exact main b hb a ha hlt
    · intro hsum
      have hex : ∃ i : Fin (n * n), 0 < wE n i * (if x i = true then 1 else 0) := by
        by_contra hno
        have hle : ∑ i : Fin (n * n), wE n i * (if x i = true then 1 else 0) ≤ 0 :=
          Finset.sum_nonpos (fun i _ => not_lt.mp (fun hp => hno ⟨i, hp⟩))
        omega
      obtain ⟨i, hi⟩ := hex
      have hw : i.val / n < i.val % n := by
        by_contra hc
        simp [wE, hc] at hi
      have hx : x i = true := by
        by_contra hc
        simp [hc] at hi
      obtain ⟨u, v, huv, rfl⟩ := of_wE n i hw
      refine ⟨{u, v}, Finset.card_pair (ne_of_lt huv), ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hau : a = u := by
        rcases ha with rfl | rfl
        · rfl
        · rcases hb with rfl | rfl
          · exact absurd (lt_trans hab huv) (lt_irrefl _)
          · exact absurd hab (lt_irrefl _)
      have hbv : b = v := by
        rcases hb with rfl | rfl
        · rw [hau] at hab; exact absurd hab (lt_irrefl _)
        · rfl
      rw [hau, hbv, edge_ofFn]
      exact hx
  · have hnk' : n = k := by omega
    subst hnk'
    refine ⟨wE n, ∑ i : Fin (n * n), wE n i, fun x => ?_⟩
    constructor
    · rintro ⟨S, hc, hS⟩
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc)
      apply Finset.sum_le_sum
      intro i _
      by_cases hw : i.val / n < i.val % n
      · obtain ⟨u, v, huv, rfl⟩ := of_wE n i hw
        have e := hS u (by rw [hSu]; exact Finset.mem_univ _) v (by rw [hSu]; exact Finset.mem_univ _) huv
        rw [edge_ofFn] at e
        rw [e]; simp
      · simp [wE, hw]
    · intro hsum
      refine ⟨Finset.univ, by simp, fun u _ v _ huv => ?_⟩
      rw [edge_ofFn]
      by_contra hc
      have hlt : ∑ i : Fin (n * n), wE n i * (if x i = true then 1 else 0) < ∑ i : Fin (n * n), wE n i := by
        apply Finset.sum_lt_sum (fun i _ => term_le n x i)
        refine ⟨idx n u v, Finset.mem_univ _, ?_⟩
        rw [wE_idx n u v huv]
        simp [hc]
      omega

end PEqualNP.Outside.L_clb_891

theorem PEqualNP.Outside.L_clb_891 : ∀ n k : ℕ, (∃ (w : Fin (n * n) → ℤ) (t : ℤ), ∀ x : Fin (n * n) → Bool, ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → (List.ofFn x).getD (u.val * n + v.val) false = true) ↔ t ≤ ∑ i : Fin (n * n), w i * (if x i = true then 1 else 0))) ↔ (k ≤ 2 ∨ n ≤ k) := by
  intro n k
  constructor
  · rintro ⟨w, t, h⟩
    exact PEqualNP.Outside.L_clb_891.forward n k w t h
  · intro h
    exact PEqualNP.Outside.L_clb_891.backward n k h
