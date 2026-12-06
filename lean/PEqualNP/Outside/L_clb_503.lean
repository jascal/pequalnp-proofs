import Mathlib
import PEqualNP.Defs

/-
L-clb-499. Idea: call X accepted when it has 2 to l vertices and g is true on its complete graph. A map chi that g rejects
leaves no accepted X rainbow (else the complete graph on X lies below top(chi) and g is monotone). Take accepted sets
X_1, X_2, ... greedily, each sharing at most one vertex with the union of the earlier ones. For s such sets the maps that
leave none of them rainbow number at most c^q (C(l,2)/c)^s: a monochromatic pair of X_i has a vertex outside the earlier
sets, recolouring that vertex keeps the earlier conditions, and exactly one of its c colours matches the other vertex;
there are at most C(l,2) pairs. By the hypothesis on the number of rejected maps the greedy list stops with at most r
sets, and then their union T (at most r l <= (r l)^2 vertices) meets every accepted set in two vertices.
The hypothesis l(l-1) < 2c is not needed.
-/

namespace PEqualNP.Outside.L_clb_503_aux

variable {q c : ℕ}

/-- `X` is not rainbow under `χ`. -/
def NR (χ : Fin q → Fin c) (X : Finset (Fin q)) : Prop :=
  ∃ u ∈ X, ∃ u' ∈ X, u ≠ u' ∧ χ u = χ u'

def U (Xs : List (Finset (Fin q))) : Finset (Fin q) := Xs.foldr (fun X T => X ∪ T) ∅

theorem U_cons (X : Finset (Fin q)) (Xs : List (Finset (Fin q))) : U (X :: Xs) = X ∪ U Xs := rfl

theorem sub_U (Xs : List (Finset (Fin q))) : ∀ X ∈ Xs, X ⊆ U Xs := by
  induction Xs with
  | nil => intro X hX; simp at hX
  | cons Y Ys ih =>
    intro X hX
    rw [U_cons]
    rcases List.mem_cons.mp hX with rfl | h
    · exact Finset.subset_union_left
    · exact (ih X h).trans Finset.subset_union_right

theorem U_card (l : ℕ) (Xs : List (Finset (Fin q))) (h : ∀ X ∈ Xs, X.card ≤ l) :
    (U Xs).card ≤ Xs.length * l := by
  induction Xs with
  | nil => simp [U]
  | cons Y Ys ih =>
    rw [U_cons, List.length_cons]
    have h1 := Finset.card_union_le Y (U Ys)
    have h2 := h Y List.mem_cons_self
    have h3 := ih (fun X hX => h X (List.mem_cons_of_mem _ hX))
    have : (Ys.length + 1) * l = Ys.length * l + l := by ring
    omega

open Classical in
/-- the maps that leave no set of the list rainbow. -/
noncomputable def B (Xs : List (Finset (Fin q))) : Finset (Fin q → Fin c) :=
  Finset.univ.filter (fun χ => ∀ X ∈ Xs, NR χ X)

open Classical in
theorem pair_step (Xs : List (Finset (Fin q))) (a b : Fin q) (hab : a ≠ b) (hb : b ∉ U Xs) :
    ((B Xs : Finset (Fin q → Fin c)).filter (fun χ => χ a = χ b)).card * c ≤ (B Xs : Finset (Fin q → Fin c)).card := by
  have e : ((B Xs : Finset (Fin q → Fin c)).filter (fun χ => χ a = χ b)).card * c =
      (((B Xs : Finset (Fin q → Fin c)).filter (fun χ => χ a = χ b)) ×ˢ (Finset.univ : Finset (Fin c))).card := by
    rw [Finset.card_product]; simp
  rw [e]
  apply Finset.card_le_card_of_injOn (fun p => Function.update p.1 b p.2)
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp
    have hB := hp.1
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro X hX
    obtain ⟨u, hu, u', hu', hne, heq⟩ := hB X hX
    have hub : u ≠ b := fun e => hb (e ▸ sub_U Xs X hX hu)
    have hub' : u' ≠ b := fun e => hb (e ▸ sub_U Xs X hX hu')
    refine ⟨u, hu, u', hu', hne, ?_⟩
    rw [Function.update_of_ne hub, Function.update_of_ne hub']
    exact heq
  · intro p1 h1 p2 h2 h12
    simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at h1 h2
    have e2 : p1.2 = p2.2 := by
      have := congrFun h12 b
      simpa using this
    have e1 : p1.1 = p2.1 := by
      funext i
      by_cases hi : i = b
      · subst hi
        have := congrFun h12 a
        simp only [Function.update_of_ne hab] at this
        rw [← h1.2, ← h2.2, this]
      · have := congrFun h12 i
        simp only [Function.update_of_ne hi] at this
        exact this
    exact Prod.ext e1 e2

open Classical in
theorem set_step (l : ℕ) (X : Finset (Fin q)) (Xs : List (Finset (Fin q))) (hX : X.card ≤ l)
    (hXU : (X ∩ U Xs).card ≤ 1) :
    (B (X :: Xs) : Finset (Fin q → Fin c)).card * c ≤ (l * (l - 1) / 2) * (B Xs : Finset (Fin q → Fin c)).card := by
  have hsub : (B (X :: Xs) : Finset (Fin q → Fin c)) ⊆ (X.powersetCard 2).biUnion
      (fun p => (B Xs : Finset (Fin q → Fin c)).filter (fun χ => ∃ u ∈ p, ∃ u' ∈ p, u ≠ u' ∧ χ u = χ u')) := by
    intro χ hχ
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, forall_eq_or_imp] at hχ
    obtain ⟨⟨u, hu, u', hu', hne, heq⟩, hrest⟩ := hχ
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, B, Finset.mem_univ, true_and]
    refine ⟨{u, u'}, ⟨?_, Finset.card_pair hne⟩, hrest, u, by simp, u', by simp, hne, heq⟩
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hu'
  have hp : ∀ p ∈ X.powersetCard 2,
      ((B Xs : Finset (Fin q → Fin c)).filter (fun χ => ∃ u ∈ p, ∃ u' ∈ p, u ≠ u' ∧ χ u = χ u')).card * c
        ≤ (B Xs : Finset (Fin q → Fin c)).card := by
    intro p hp
    rw [Finset.mem_powersetCard] at hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp.2
    have haX : a ∈ X := hp.1 (by simp)
    have hbX : b ∈ X := hp.1 (by simp)
    have hout : a ∉ U Xs ∨ b ∉ U Xs := by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      have : ({a, b} : Finset (Fin q)) ⊆ X ∩ U Xs := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨haX, hcon.1⟩
        · exact Finset.mem_inter.mpr ⟨hbX, hcon.2⟩
      have := Finset.card_le_card this
      rw [Finset.card_pair hab] at this
      omega
    have hfil : ((B Xs : Finset (Fin q → Fin c)).filter (fun χ => ∃ u ∈ ({a, b} : Finset (Fin q)), ∃ u' ∈ ({a, b} : Finset (Fin q)), u ≠ u' ∧ χ u = χ u'))
        = (B Xs : Finset (Fin q → Fin c)).filter (fun χ => χ a = χ b) := by
      apply Finset.filter_congr
      intro χ _
      constructor
      · rintro ⟨u, hu, u', hu', hne, heq⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
        rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
        · exact absurd rfl hne
        · exact heq
        · exact heq.symm
        · exact absurd rfl hne
      · intro h
        exact ⟨a, by simp, b, by simp, hab, h⟩
    rw [hfil]
    rcases hout with h | h
    · have e : (B Xs : Finset (Fin q → Fin c)).filter (fun χ => χ a = χ b)
          = (B Xs : Finset (Fin q → Fin c)).filter (fun χ => χ b = χ a) := by
        apply Finset.filter_congr
        intro χ _
        exact eq_comm
      rw [e]
      exact pair_step Xs b a hab.symm h
    · exact pair_step Xs a b hab h
  have hch : (X.powersetCard 2).card ≤ l * (l - 1) / 2 := by
    rw [Finset.card_powersetCard, ← Nat.choose_two_right]
    exact Nat.choose_le_choose 2 hX
  calc (B (X :: Xs) : Finset (Fin q → Fin c)).card * c
      ≤ ((X.powersetCard 2).biUnion
          (fun p => (B Xs : Finset (Fin q → Fin c)).filter (fun χ => ∃ u ∈ p, ∃ u' ∈ p, u ≠ u' ∧ χ u = χ u'))).card * c :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ p ∈ X.powersetCard 2,
          ((B Xs : Finset (Fin q → Fin c)).filter (fun χ => ∃ u ∈ p, ∃ u' ∈ p, u ≠ u' ∧ χ u = χ u')).card) * c :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ X.powersetCard 2,
          ((B Xs : Finset (Fin q → Fin c)).filter (fun χ => ∃ u ∈ p, ∃ u' ∈ p, u ≠ u' ∧ χ u = χ u')).card * c :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ X.powersetCard 2, (B Xs : Finset (Fin q → Fin c)).card := Finset.sum_le_sum hp
    _ = (X.powersetCard 2).card * (B Xs : Finset (Fin q → Fin c)).card := by simp
    _ ≤ (l * (l - 1) / 2) * (B Xs : Finset (Fin q → Fin c)).card := Nat.mul_le_mul_right _ hch

/-- each set shares at most one vertex with the union of the later ones in the list, and has at most `l` vertices. -/
def Chain (l : ℕ) : List (Finset (Fin q)) → Prop
  | [] => True
  | X :: Xs => X.card ≤ l ∧ (X ∩ U Xs).card ≤ 1 ∧ Chain l Xs

open Classical in
theorem count (l : ℕ) : ∀ Xs : List (Finset (Fin q)), Chain l Xs →
    (B Xs : Finset (Fin q → Fin c)).card * c ^ Xs.length ≤ (l * (l - 1) / 2) ^ Xs.length * c ^ q := by
  intro Xs
  induction Xs with
  | nil => intro _; simp [B]
  | cons X Xs ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    have s := set_step (c := c) l X Xs h1 h2
    have i := ih h3
    rw [List.length_cons, pow_succ, pow_succ]
    calc (B (X :: Xs) : Finset (Fin q → Fin c)).card * (c ^ Xs.length * c)
        = ((B (X :: Xs) : Finset (Fin q → Fin c)).card * c) * c ^ Xs.length := by ring
      _ ≤ ((l * (l - 1) / 2) * (B Xs : Finset (Fin q → Fin c)).card) * c ^ Xs.length := Nat.mul_le_mul_right _ s
      _ = (l * (l - 1) / 2) * ((B Xs : Finset (Fin q → Fin c)).card * c ^ Xs.length) := by ring
      _ ≤ (l * (l - 1) / 2) * ((l * (l - 1) / 2) ^ Xs.length * c ^ q) := Nat.mul_le_mul_left _ i
      _ = (l * (l - 1) / 2) ^ Xs.length * (l * (l - 1) / 2) * c ^ q := by ring

theorem main : ∀ (q c l r : ℕ) (g : (Fin q → Fin q → Bool) → Bool),
  (∀ G H : Fin q → Fin q → Bool, (∀ i j : Fin q, G i j ≤ H i j) → g G ≤ g H) →
  l * (l - 1) < 2 * c →
  (l * (l - 1) / 2) ^ (r + 1) * c ^ q <
    (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)).card *
      c ^ (r + 1) →
  ∃ T : Finset (Fin q), T.card ≤ (r * l) ^ 2 ∧
    ∀ X : Finset (Fin q), 2 ≤ X.card → X.card ≤ l →
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true → 2 ≤ (X ∩ T).card := by
  classical
  intro q c l r g hmono _ hrej
  let Acc : Finset (Fin q) → Prop := fun X =>
    2 ≤ X.card ∧ X.card ≤ l ∧ g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true
  have rej_nr : ∀ χ : Fin q → Fin c, g (fun i j => decide (χ i ≠ χ j)) = false → ∀ X, Acc X → NR χ X := by
    intro χ hχ X hX
    by_contra hnr
    have hle : ∀ i j : Fin q, (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) i j ≤ (fun i j => decide (χ i ≠ χ j)) i j := by
      intro i j
      by_cases hij : i ∈ X ∧ j ∈ X ∧ i ≠ j
      · have : χ i ≠ χ j := fun e => hnr ⟨i, hij.1, j, hij.2.1, hij.2.2, e⟩
        simp [hij, this]
      · simp [hij]
    have := hmono _ _ hle
    rw [hX.2.2, hχ] at this
    exact absurd this (by decide)
  have key : ∀ n : ℕ, ∀ Xs : List (Finset (Fin q)), Xs.length + n = r + 1 → Chain l Xs → (∀ X ∈ Xs, Acc X) →
      ∃ T : Finset (Fin q), T.card ≤ (r * l) ^ 2 ∧
        ∀ X : Finset (Fin q), 2 ≤ X.card → X.card ≤ l →
          g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true → 2 ≤ (X ∩ T).card := by
    intro n
    induction n with
    | zero =>
      intro Xs hlen hch hacc
      exfalso
      have hc := count (c := c) l Xs hch
      have hsub : (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)).card
          ≤ (B Xs : Finset (Fin q → Fin c)).card := by
        apply Finset.card_le_card
        intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun X hX => rej_nr χ hχ X (hacc X hX)
      have hl : Xs.length = r + 1 := by omega
      rw [hl] at hc
      have := Nat.mul_le_mul_right (c ^ (r + 1)) hsub
      omega
    | succ n ih =>
      intro Xs hlen hch hacc
      by_cases hex : ∃ X, Acc X ∧ (X ∩ U Xs).card ≤ 1
      · obtain ⟨X, hX, hXU⟩ := hex
        apply ih (X :: Xs) (by rw [List.length_cons]; omega) ⟨hX.2.1, hXU, hch⟩
        intro Y hY
        rcases List.mem_cons.mp hY with rfl | h
        · exact hX
        · exact hacc Y h
      · refine ⟨U Xs, ?_, ?_⟩
        · have h1 := U_card l Xs (fun X hX => (hacc X hX).2.1)
          have h2 : Xs.length * l ≤ r * l := Nat.mul_le_mul_right _ (by omega)
          have h3 : r * l ≤ (r * l) ^ 2 := by
            rw [sq]; exact Nat.le_mul_self _
          omega
        · intro X h2 hl hg
          by_contra hlt
          exact hex ⟨X, ⟨h2, hl, hg⟩, by omega⟩
  exact key (r + 1) [] (by simp) trivial (by simp)

end PEqualNP.Outside.L_clb_503_aux

theorem PEqualNP.Outside.L_clb_503 : ∀ (q c l r : ℕ) (g : (Fin q → Fin q → Bool) → Bool),
  (∀ G H : Fin q → Fin q → Bool, (∀ i j : Fin q, G i j ≤ H i j) → g G ≤ g H) →
  l * (l - 1) < 2 * c →
  (l * (l - 1) / 2) ^ (r + 1) * c ^ q <
    (Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)).card *
      c ^ (r + 1) →
  ∃ T : Finset (Fin q), T.card ≤ (r * l) ^ 2 ∧
    ∀ X : Finset (Fin q), 2 ≤ X.card → X.card ≤ l →
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true → 2 ≤ (X ∩ T).card := PEqualNP.Outside.L_clb_503_aux.main
