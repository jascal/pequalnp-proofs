import PEqualNP.Defs

/-! L_clb_890 (new statement, no desk row): an OR of s integer-weight threshold gates on the n*n bits of a graph
(edge uv, u < v, at position un+v, the encoding of L-clb-730, 731, 733) that decides k-clique, k >= 3, has s >= C(n,k).
One threshold gate per k-set (an AND of its C(k,2) edges) reaches C(n,k), so the count is exact: threshold gates feeding an OR
do no better than AND gates feeding an OR (compare the depth-two row L-clb-758 and the MOD-2-of-ANDs row L-clb-733).

Proof. Each k-set S gives the graph K_S (the clique on S and nothing else); it is accepted, so some gate l(S) accepts it.
If S1 != S2 had the same gate, take a pair e inside S1 and not inside S2 and a pair e' inside S2 and not inside S1, and move
them: Y1 = K_S1 - e + e', Y2 = K_S2 - e' + e. The four graphs have the same multiset of edges, so W(K_S1) + W(K_S2) =
W(Y1) + W(Y2) for every weight vector, and the gate accepts Y1 or Y2. But neither has a k-clique for k >= 3 (a k-set other
than S1 has a vertex outside S1, and only the pair e' reaches outside S1). So l is one-to-one.
The lemma toNatSet and the shape of the weighted-sum argument follow the public file of checked row L-clb-731 by synergy321. -/

namespace PEqualNP.Outside.L_clb_890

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

theorem tn (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem four (a : ℤ) (b1 b2 b3 b4 : Bool) (h : b1.toNat + b2.toNat = b3.toNat + b4.toNat) :
    (a * (if b1 = true then 1 else 0) + a * (if b2 = true then 1 else 0) : ℤ) =
      a * (if b3 = true then 1 else 0) + a * (if b4 = true then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at h ⊢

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


theorem keyOr (n k s : ℕ) (w : Fin s → Fin (n * n) → ℤ) (t : Fin s → ℤ)
    (h : ∀ x : Fin (n * n) → Bool, ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      ∃ l : Fin s, t l ≤ ∑ i : Fin (n * n), w l i * (if x i = true then 1 else 0)))
    (adj : ℕ → ℕ → Bool) :
    (∃ l : Fin s, t l ≤ W n (w l) adj) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true := by
  have h1 := h (xOf n adj)
  have h2 : (∃ l : Fin s, t l ≤ W n (w l) adj) ↔
      ∃ l : Fin s, t l ≤ ∑ i : Fin (n * n), w l i * (if xOf n adj i = true then 1 else 0) := Iff.rfl
  rw [h2, ← h1]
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

/-- the clique on T and nothing else -/
def KT (T : Finset ℕ) (p q : ℕ) : Bool := decide (p < q ∧ p ∈ T ∧ q ∈ T)

/-- the clique on T with the pair (a, b) taken out and the pair (a', b') put in -/
def Y (T : Finset ℕ) (a b a' b' p q : ℕ) : Bool :=
  decide ((p < q ∧ p ∈ T ∧ q ∈ T ∧ ¬ (p = a ∧ q = b)) ∨ (p = a' ∧ q = b'))

theorem pt2 (T1 T2 : Finset ℕ) (a b a' b' : ℕ) (hab : a < b) (ha : a ∈ T1) (hb : b ∈ T1)
    (hn2 : ¬ (a ∈ T2 ∧ b ∈ T2)) (hab' : a' < b') (ha' : a' ∈ T2) (hb' : b' ∈ T2)
    (hn1 : ¬ (a' ∈ T1 ∧ b' ∈ T1)) (p q : ℕ) :
    (KT T1 p q).toNat + (KT T2 p q).toNat =
      (Y T1 a b a' b' p q).toNat + (Y T2 a' b' a b p q).toNat := by
  simp only [KT, Y, tn]
  by_cases h1 : p = a ∧ q = b
  · obtain ⟨rfl, rfl⟩ := h1
    have e1 : ¬ (p = a' ∧ q = b') := fun hh => hn1 ⟨hh.1 ▸ ha, hh.2 ▸ hb⟩
    have k2 : ¬ (p < q ∧ p ∈ T2 ∧ q ∈ T2) := fun hh => hn2 hh.2
    simp [hab, ha, hb, e1]
    tauto
  · by_cases h2 : p = a' ∧ q = b'
    · obtain ⟨rfl, rfl⟩ := h2
      have k1 : ¬ (p < q ∧ p ∈ T1 ∧ q ∈ T1) := fun hh => hn1 hh.2
      simp [hab', ha', hb', h1]
      tauto
    · by_cases c1 : (p < q ∧ p ∈ T1 ∧ q ∈ T1) <;> by_cases c2 : (p < q ∧ p ∈ T2 ∧ q ∈ T2) <;>
        simp [h1, h2, c1, c2]

theorem W_eq2 (n : ℕ) (w : Fin (n * n) → ℤ) (T1 T2 : Finset ℕ) (a b a' b' : ℕ) (hab : a < b)
    (ha : a ∈ T1) (hb : b ∈ T1) (hn2 : ¬ (a ∈ T2 ∧ b ∈ T2)) (hab' : a' < b') (ha' : a' ∈ T2)
    (hb' : b' ∈ T2) (hn1 : ¬ (a' ∈ T1 ∧ b' ∈ T1)) :
    W n w (KT T1) + W n w (KT T2) = W n w (Y T1 a b a' b') + W n w (Y T2 a' b' a b) := by
  unfold W
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact four (w i) _ _ _ _ (pt2 T1 T2 a b a' b' hab ha hb hn2 hab' ha' hb' hn1 (i.val / n) (i.val % n))

/-- K_T with one pair moved out and one pair that is not inside T moved in has no k-clique, k >= 3 -/
theorem noY (k : ℕ) (hk : 3 ≤ k) (T : Finset ℕ) (hT : T.card = k) (a b a' b' : ℕ) (hab : a < b)
    (ha : a ∈ T) (hb : b ∈ T) (hn1 : ¬ (a' ∈ T ∧ b' ∈ T)) (U : Finset ℕ) (hU : U.card = k)
    (h : ∀ p ∈ U, ∀ q ∈ U, p < q → Y T a b a' b' p q = true) : False := by
  by_cases hUT : U ⊆ T
  · have hEq : U = T := Finset.eq_of_subset_of_card_le hUT (by omega)
    have := h a (hEq ▸ ha) b (hEq ▸ hb) hab
    simp only [Y, decide_eq_true_eq] at this
    rcases this with hh | hh
    · exact absurd hh.2.2.2 (by simp)
    · exact hn1 ⟨hh.1 ▸ ha, hh.2 ▸ hb⟩
  · obtain ⟨x, hxU, hxT⟩ := Finset.not_subset.mp hUT
    have pairx : ∀ y ∈ U, y ≠ x → (x = a' ∨ x = b') ∧ (y = a' ∨ y = b') := by
      intro y hy hyx
      rcases Nat.lt_or_gt_of_ne hyx with hlt | hlt
      · have := h y hy x hxU hlt
        simp only [Y, decide_eq_true_eq] at this
        rcases this with hh | hh
        · exact absurd hh.2.2.1 hxT
        · exact ⟨Or.inr hh.2, Or.inl hh.1⟩
      · have := h x hxU y hy hlt
        simp only [Y, decide_eq_true_eq] at this
        rcases this with hh | hh
        · exact absurd hh.2.1 hxT
        · exact ⟨Or.inl hh.1, Or.inr hh.2⟩
    obtain ⟨y0, hy0, hy0x⟩ : ∃ y ∈ U, y ≠ x := by
      by_contra hno
      have hsub : U ⊆ {x} := by
        intro y hy
        by_contra hne
        exact hno ⟨y, hy, by simpa using hne⟩
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    have hsub : U ⊆ {a', b'} := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hyx : y = x
      · rw [hyx]; exact (pairx y0 hy0 hy0x).1
      · exact (pairx y hy hyx).2
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

/-- two different k-sets, k >= 2: a pair inside the first and not inside the second -/
theorem pair_out (k : ℕ) (hk : 2 ≤ k) (T1 T2 : Finset ℕ) (h1 : T1.card = k) (h2 : T2.card = k)
    (hne : T1 ≠ T2) : ∃ a b : ℕ, a < b ∧ a ∈ T1 ∧ b ∈ T1 ∧ ¬ (a ∈ T2 ∧ b ∈ T2) := by
  have hns : ¬ T1 ⊆ T2 := fun hs => hne (Finset.eq_of_subset_of_card_le hs (by omega))
  obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp hns
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ T1, y ≠ x := by
    by_contra hno
    have hsub : T1 ⊆ {x} := by
      intro y hy
      by_contra hne'
      exact hno ⟨y, hy, by simpa using hne'⟩
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  rcases Nat.lt_or_gt_of_ne hyx with hlt | hlt
  · exact ⟨y, x, hlt, hy, hx1, fun hh => hx2 hh.2⟩
  · exact ⟨x, y, hlt, hx1, hy, fun hh => hx2 hh.1⟩

theorem clique_KT (n k : ℕ) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ S' : Finset (Fin n), S'.card = k ∧
      ∀ u ∈ S', ∀ v ∈ S', u < v → KT (S.image Fin.val) u.val v.val = true := by
  refine ⟨S, hS, fun u hu v hv huv => ?_⟩
  simp only [KT, decide_eq_true_eq]
  exact ⟨huv, Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv⟩

theorem main (n k s : ℕ) (w : Fin s → Fin (n * n) → ℤ) (t : Fin s → ℤ) (hk : 3 ≤ k)
    (h : ∀ x : Fin (n * n) → Bool, ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      ∃ l : Fin s, t l ≤ ∑ i : Fin (n * n), w l i * (if x i = true then 1 else 0))) :
    n.choose k ≤ s := by
  have hkey := keyOr n k s w t h
  have acc : ∀ S : {S : Finset (Fin n) // S.card = k},
      ∃ l : Fin s, t l ≤ W n (w l) (KT (S.val.image Fin.val)) := fun S =>
    (hkey _).mpr (clique_KT n k S.val S.property)
  let j : {S : Finset (Fin n) // S.card = k} → Fin s := fun S => Classical.choose (acc S)
  have hj : ∀ S, t (j S) ≤ W n (w (j S)) (KT (S.val.image Fin.val)) := fun S =>
    Classical.choose_spec (acc S)
  have inj : Function.Injective j := by
    intro S1 S2 heq
    by_contra hne
    have hneT : S1.val.image Fin.val ≠ S2.val.image Fin.val := by
      intro hh
      exact hne (Subtype.ext (Finset.image_injective Fin.val_injective hh))
    have c1 : (S1.val.image Fin.val).card = k := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, S1.property]
    have c2 : (S2.val.image Fin.val).card = k := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, S2.property]
    obtain ⟨a, b, hab, ha, hb, hn2⟩ := pair_out k (by omega) _ _ c1 c2 hneT
    obtain ⟨a', b', hab', ha', hb', hn1⟩ := pair_out k (by omega) _ _ c2 c1 (Ne.symm hneT)
    have e := W_eq2 n (w (j S1)) _ _ a b a' b' hab ha hb hn2 hab' ha' hb' hn1
    have g1 := hj S1
    have g2 := hj S2
    rw [← heq] at g2
    have hor : t (j S1) ≤ W n (w (j S1)) (Y (S1.val.image Fin.val) a b a' b') ∨
        t (j S1) ≤ W n (w (j S1)) (Y (S2.val.image Fin.val) a' b' a b) := by
      by_contra hno
      rw [not_or] at hno
      omega
    rcases hor with hh | hh
    · obtain ⟨U, hUc, hU⟩ := toNatSet n k _ ((hkey _).mp ⟨j S1, hh⟩)
      exact noY k hk _ c1 a b a' b' hab ha hb hn1 U hUc hU
    · obtain ⟨U, hUc, hU⟩ := toNatSet n k _ ((hkey _).mp ⟨j S1, hh⟩)
      exact noY k hk _ c2 a' b' a b hab' ha' hb' hn2 U hUc hU
  have hcard := Fintype.card_le_of_injective j inj
  have hsub : Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsub, Fintype.card_fin] at hcard
  exact hcard

end PEqualNP.Outside.L_clb_890

theorem PEqualNP.Outside.L_clb_890 : ∀ (n k s : ℕ) (w : Fin s → Fin (n * n) → ℤ) (t : Fin s → ℤ), 3 ≤ k → (∀ x : Fin (n * n) → Bool, ((∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → (List.ofFn x).getD (u.val * n + v.val) false = true) ↔ ∃ l : Fin s, t l ≤ ∑ i : Fin (n * n), w l i * (if x i = true then 1 else 0))) → n.choose k ≤ s := by
  intro n k s w t hk h
  exact PEqualNP.Outside.L_clb_890.main n k s w t hk h
