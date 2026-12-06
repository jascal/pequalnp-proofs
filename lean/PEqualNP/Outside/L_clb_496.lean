import Mathlib
import PEqualNP.Defs

/-
L-clb-496. Idea: order the q'^2 lines and add them one at a time, line t with its own colouring of the q columns into c colours
(two points of a line are joined when their columns get different colours). The total rank of the spans of the true rows of the
g gates never falls along this path and is at most R with 4R <= q'^2, so it rises in at most a quarter of the steps on average;
the full graph has a k-clique for fewer than an eighth of the colourings (product count and clique-share arithmetic). Path
averaging gives a step m and colourings of the other lines such that at most 3/8 of the colourings chi of line m make the rank
rise or leave a k-clique. For the other (good) chi the span of every gate is the same before and after line m is added.
Since c >= 2, every pair of columns is separated by some good chi, so the row of every edge of line m already lies in the
span before the step: the gate values are the same constants for EVERY graph on the points of line m added to the earlier lines.
Fixing those constants and the earlier lines turns M into an AND/OR circuit D on the q(q-1)/2 pairs of line m with one more
gate (a constant true; a missing wire reads false). D accepts every graph with k pairwise joined points and rejects the
complete multipartite graph of every good chi, so the tolerant floor gives the bound for size(D) <= size(M) + 1.

Sources and credit:
* The two namespaces K473 and K476 below (with K473_final, K476_final) are the merged files `L_clb_473.lean` (product count) and `L_clb_476.lean`
  (tolerant monotone floor) of this repository, by koolkao, copied whole with only the namespace renamed (Apache-2.0),
  because a file here may use only the Mathlib and PEqualNP.Defs modules.
* The statements of the rows L-clb-474 (clique share) and L-clb-475 (path averaging) are used through the private lemmas
  `share` and `averaging` below, proved here from scratch; those two rows are conjecture rows that other contributors have
  asked for, and this file makes no claim on them.
* The wire-list model W follows the pattern of koolkao's merged L-meta-427 / L-meta-425 files.
-/

namespace PEqualNP.Outside.L_clb_496_aux

namespace K473

private theorem castMod {a b n : ℕ} (h : a % n = b % n) :
    (a : ZMod n) = (b : ZMod n) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  exact h

private theorem finCastInj {n : ℕ} {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  change a.val % n = b.val % n at hm
  apply Fin.ext
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm

private theorem smallCoprime {d n : ℕ} (hd : 0 < d)
    (hlt : d < n.minFac) : Nat.Coprime d n := by
  change d.gcd n = 1
  have hpos : 0 < d.gcd n := by
    first
    | exact Nat.gcd_pos_of_pos_left n hd
    | exact?
  have hle : d.gcd n ≤ d :=
    Nat.le_of_dvd hd (Nat.gcd_dvd_left d n)
  by_contra h
  have htwo : 2 ≤ d.gcd n := by omega
  have hmin : n.minFac ≤ d.gcd n :=
    Nat.minFac_le_of_dvd htwo (Nat.gcd_dvd_right d n)
  omega

private abbrev value {n : ℕ} (l : Fin n × Fin n) (x : ℕ) : ℕ :=
  (l.1.val + l.2.val * x) % n

private theorem orderedLines {n x y : ℕ} (hn : 2 ≤ n)
    (hxy : x < y) (hy : y < n.minFac)
    {a b : Fin n × Fin n}
    (hxv : value a x = value b x) (hyv : value a y = value b y) :
    a = b := by
  letI : NeZero n := ⟨by omega⟩
  have hd : 0 < y - x := by omega
  have hlt : y - x < n.minFac := by omega
  have hcop := smallCoprime hd hlt
  have hunit : IsUnit ((y - x : ℕ) : ZMod n) := by
    first
    | exact ⟨ZMod.unitOfCoprime (y - x) hcop, by simp⟩
    | exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  obtain ⟨u, hu⟩ := hunit
  have h₁ := castMod (n := n) (a := a.1.val + a.2.val * x)
    (b := b.1.val + b.2.val * x) hxv
  have h₂ := castMod (n := n) (a := a.1.val + a.2.val * y)
    (b := b.1.val + b.2.val * y) hyv
  push_cast at h₁ h₂
  have hsum : x + (y - x) = y := by omega
  have hz := congrArg (fun t : ℕ => (t : ZMod n)) hsum
  change ((x + (y - x) : ℕ) : ZMod n) = (y : ZMod n) at hz
  rw [Nat.cast_add] at hz
  rw [← hz] at h₂
  have hmul : (a.2.val : ZMod n) * (u : ZMod n) =
      (b.2.val : ZMod n) * (u : ZMod n) := by
    rw [hu]
    linear_combination h₂ - h₁
  have hs : (a.2.val : ZMod n) = (b.2.val : ZMod n) := by
    have he := congrArg (fun z : ZMod n => z * (↑u⁻¹ : ZMod n)) hmul
    simpa [mul_assoc] using he
  have hi : (a.1.val : ZMod n) = (b.1.val : ZMod n) := by
    rw [hs] at h₁
    exact add_right_cancel h₁
  exact Prod.ext (finCastInj hi) (finCastInj hs)

private theorem linesEq {q n : ℕ} (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    {x y : Fin q} (hne : x ≠ y) {a b : Fin n × Fin n}
    (hx : value a x.val = value b x.val)
    (hy : value a y.val = value b y.val) : a = b := by
  have hv : x.val ≠ y.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact orderedLines hn hlt (lt_of_lt_of_le y.isLt hq) hx hy
  · exact orderedLines hn hgt (lt_of_lt_of_le x.isLt hq) hy hx

private theorem chooseStep (t : ℕ) :
    (t + 1).choose 2 = t.choose 2 + t := by
  simpa [Nat.add_comm] using (Nat.choose_succ_succ t 1)

private theorem oneFactor (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    (c - t) * c ^ t ≤ c * (c - 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t + 1 ≤ c
    · have hd : c - (t + 1) + 1 = c - t := by omega
      have he : c - 1 + 1 = c := by omega
      have hle : c - (t + 1) ≤ c - 1 := by omega
      have hm : (c - (t + 1)) * c ≤ (c - t) * (c - 1) := by
        have h₁ := congrArg (fun z : ℕ => (c - (t + 1)) * z) he
        have h₂ := congrArg (fun z : ℕ => z * (c - 1)) hd
        nlinarith only [h₁, h₂, hle]
      calc
        (c - (t + 1)) * c ^ (t + 1) =
            ((c - (t + 1)) * c) * c ^ t := by rw [pow_succ]; ring
        _ ≤ ((c - t) * (c - 1)) * c ^ t := Nat.mul_le_mul_right _ hm
        _ = ((c - t) * c ^ t) * (c - 1) := by ring
        _ ≤ c * (c - 1) ^ (t + 1) := by
          simpa only [pow_succ, Nat.mul_assoc] using
            (Nat.mul_le_mul_right (c - 1) ih)
    · have hz : c - (t + 1) = 0 := by omega
      simp only [Nat.succ_eq_add_one, hz, zero_mul, Nat.zero_le]

private theorem distinctBound (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    c.descFactorial t * c ^ (t.choose 2) ≤
      (c - 1) ^ (t.choose 2) * c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      c.descFactorial (t + 1) * c ^ ((t + 1).choose 2) =
          (c.descFactorial t * c ^ (t.choose 2)) * ((c - t) * c ^ t) := by
            rw [Nat.descFactorial_succ, chooseStep, pow_add]
            ring
      _ ≤ ((c - 1) ^ (t.choose 2) * c ^ t) * (c * (c - 1) ^ t) :=
        Nat.mul_le_mul ih (oneFactor c hc t)
      _ = (c - 1) ^ ((t + 1).choose 2) * c ^ (t + 1) := by
        rw [chooseStep, pow_add, pow_succ]
        ring

private theorem lineBound (c m s : ℕ) (hc : 1 ≤ c) (hs : s ≤ m) :
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) ≤
      (c - 1) ^ (s.choose 2) * c ^ m := by
  have he : s + (m - s) = m := by omega
  calc
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) =
        (c.descFactorial s * c ^ (s.choose 2)) * c ^ (m - s) := by ring
    _ ≤ ((c - 1) ^ (s.choose 2) * c ^ s) * c ^ (m - s) :=
      Nat.mul_le_mul_right _ (distinctBound c hc s)
    _ = (c - 1) ^ (s.choose 2) * c ^ m := by
      rw [Nat.mul_assoc, ← pow_add, he]

private theorem powerProduct {I : Type*} (T : Finset I) (a : ℕ)
    (e : I → ℕ) : (∏ i ∈ T, a ^ e i) = a ^ (∑ i ∈ T, e i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => simp [hi, ih, pow_add]

-- Inserting x adds one pair for every old vertex on a line through x.
private theorem pairMass {L X : Type*} [Fintype L] [DecidableEq X]
    (A : L → Finset X) (S : Finset X)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃! l : L, x ∈ A l ∧ y ∈ A l) :
    (∑ l : L, ((S.filter (fun x => x ∈ A l)).card).choose 2) =
      S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hold := ih (fun y hy z hz hne =>
      hp y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hne)
    have hone (y : X) (hy : y ∈ S) :
        (∑ l : L, if x ∈ A l ∧ y ∈ A l then 1 else 0) = (1 : ℕ) := by
      have hne : x ≠ y := by
        intro he
        exact hx (he.symm ▸ hy)
      obtain ⟨l, hl, hu⟩ := hp x (Finset.mem_insert_self x S)
        y (Finset.mem_insert_of_mem hy) hne
      rw [Finset.sum_eq_single l]
      · simp [hl]
      · intro j hj hjl
        exact if_neg (fun h => hjl (hu j h))
      · intro hl'
        exact (hl' (Finset.mem_univ l)).elim
    have hcross :
        (∑ l : L, ∑ y ∈ S, if x ∈ A l ∧ y ∈ A l then 1 else 0) =
          S.card := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _y ∈ S, (1 : ℕ) := Finset.sum_congr rfl hone
        _ = S.card := by simp
    have hstep (l : L) :
        (((insert x S).filter (fun y => y ∈ A l)).card).choose 2 =
          ((S.filter (fun y => y ∈ A l)).card).choose 2 +
          ∑ y ∈ S, (if x ∈ A l ∧ y ∈ A l then 1 else 0 : ℕ) := by
      by_cases hl : x ∈ A l
      · have hnot : x ∉ S.filter (fun y => y ∈ A l) := by simp [hx]
        have hcard : (S.filter (fun y => y ∈ A l)).card =
            ∑ y ∈ S, (if y ∈ A l then 1 else 0 : ℕ) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simp [Finset.filter_insert, hl, hnot, chooseStep, ← hcard]
      · simp [Finset.filter_insert, hl]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, hold, hcross]
    simp [hx, chooseStep]

-- For each line, record an embedding on its selected columns and an
-- unrestricted function on the remaining columns.
set_option maxHeartbeats 1600000 in
private theorem fixedCount {L X : Type*} [Fintype L] [Fintype X]
    [DecidableEq X] (c : ℕ) (hc : 1 ≤ c)
    (S : Finset X) (A : L → Finset X)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : L,
      x ∈ A a → y ∈ A a → x ∈ A b → y ∈ A b → a = b)
    (G : Finset (L → X → Fin c))
    (hg : ∀ g ∈ G, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ l : L, x ∈ A l ∧ y ∈ A l ∧ g l x ≠ g l y) :
    G.card * c ^ (S.card.choose 2) ≤
      (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    let B (l : L) := S.filter (fun x => x ∈ A l)
    let C (l : L) := (Finset.univ : Finset X) \ B l
    let e (l : L) := (B l).card.choose 2
    let m (l : L) := c.descFactorial (B l).card * c ^ (Fintype.card X - (B l).card)
    have he : (∑ l : L, e l) = S.card.choose 2 := by
      apply pairMass A S
      intro x hx y hy hne
      obtain ⟨l, hlx, hly, hcol⟩ := hg g₀ hg₀ x hx y hy hne
      exact ⟨l, ⟨hlx, hly⟩, fun j hj =>
        hu x hx y hy hne j l hj.1 hj.2 hlx hly⟩
    have hinj {g : L → X → Fin c} (hmem : g ∈ G) (l : L) :
        Set.InjOn (g l) (↑(B l) : Set X) := by
      intro x hx y hy hsame
      obtain ⟨hxs, hxa⟩ := Finset.mem_filter.mp (show x ∈ B l from hx)
      obtain ⟨hys, hya⟩ := Finset.mem_filter.mp (show y ∈ B l from hy)
      by_contra hne
      obtain ⟨j, hjx, hjy, hjc⟩ := hg g hmem x hxs y hys hne
      have hj : j = l := hu x hxs y hys hne j l hjx hjy hxa hya
      subst j
      exact hjc hsame
    let Code := (l : L) → ((↥(B l) ↪ Fin c) × (↥(C l) → Fin c))
    let pack : ↥G → Code := fun g l =>
      (⟨fun x => g.val l x.val, fun x y h =>
        Subtype.ext (hinj g.property l x.property y.property h)⟩,
       fun x => g.val l x.val)
    have hpack : Function.Injective pack := by
      intro g f h
      apply Subtype.ext
      funext l x
      by_cases hx : x ∈ B l
      · exact congrArg (fun z : Code => (z l).1 ⟨x, hx⟩) h
      · have hc' : x ∈ C l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        exact congrArg (fun z : Code => (z l).2 ⟨x, hc'⟩) h
    have hcount : G.card ≤ ∏ l : L, m l := by
      calc
        G.card = Fintype.card ↥G := (Fintype.card_coe G).symm
        _ ≤ Fintype.card Code := Fintype.card_le_of_injective pack hpack
        _ = ∏ l : L, m l := by
          dsimp only [Code]
          rw [Fintype.card_pi]
          apply Finset.prod_congr rfl
          intro l hl
          have hc' : (C l).card = Fintype.card X - (B l).card := by
            dsimp only [C]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have hem : Fintype.card (↥(B l) ↪ Fin c) =
              (Fintype.card (Fin c)).descFactorial (Fintype.card ↥(B l)) := by
            first
            | apply Fintype.card_embedding_eq
            | exact?
          simp only [Fintype.card_prod, hem, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hc', m]
    calc
      G.card * c ^ (S.card.choose 2) ≤ (∏ l : L, m l) * c ^ (S.card.choose 2) :=
        Nat.mul_le_mul_right _ hcount
      _ = ∏ l : L, (m l * c ^ e l) := by
        conv_rhs => rw [Finset.prod_mul_distrib]
        rw [powerProduct Finset.univ c e, he]
      _ ≤ ∏ l : L, ((c - 1) ^ e l * c ^ Fintype.card X) := by
        apply Finset.prod_le_prod'
        intro l hl
        exact lineBound c (Fintype.card X) (B l).card hc (Finset.card_le_univ _)
      _ = (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
        rw [Finset.prod_mul_distrib, powerProduct Finset.univ (c - 1) e, he]
        simp
  · have hz : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hz]

set_option maxHeartbeats 2400000 in
theorem countAll (q n k c : ℕ) (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    (hc : 1 ≤ c) (bad : Finset (Fin n × Fin n → Fin q → Fin c))
    (hb : ∀ g ∈ bad, ∃ K : Finset (Fin q × Fin n), K.card = k ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ l : Fin n × Fin n,
        u.2.val = value l u.1.val ∧ v.2.val = value l v.1.val ∧
        g l u.1 ≠ g l v.1) :
    bad.card * c ^ (k.choose 2) ≤
      q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
  classical
  let D := (Finset.univ : Finset (Fin q)).powersetCard k
  let W := Σ s : ↥D, (↥s.val → Fin n)
  let row (w : W) (x : Fin q) : Fin n :=
    if hx : x ∈ w.1.val then w.2 ⟨x, hx⟩ else ⟨0, by omega⟩
  let A (w : W) (l : Fin n × Fin n) : Finset (Fin q) :=
    Finset.univ.filter (fun x => (row w x).val = value l x.val)
  let G (w : W) : Finset (Fin n × Fin n → Fin q → Fin c) :=
    Finset.univ.filter (fun g => ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y →
      ∃ l : Fin n × Fin n, x ∈ A w l ∧ y ∈ A w l ∧ g l x ≠ g l y)
  have hsize (s : ↥D) : s.val.card = k :=
    (Finset.mem_powersetCard.mp s.property).2
  have hwcard : Fintype.card W = q.choose k * n ^ k := by
    dsimp only [W]
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _s : ↥D, n ^ k := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hsize]
      _ = q.choose k * n ^ k := by simp [D, Finset.card_powersetCard]
  have hfixed (w : W) :
      (G w).card * c ^ (k.choose 2) ≤
        (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
    have hu : ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y → ∀ a b : Fin n × Fin n,
        x ∈ A w a → y ∈ A w a → x ∈ A w b → y ∈ A w b → a = b := by
      intro x hx y hy hne a b hxa hya hxb hyb
      have ha₁ := (Finset.mem_filter.mp hxa).2
      have ha₂ := (Finset.mem_filter.mp hya).2
      have hb₁ := (Finset.mem_filter.mp hxb).2
      have hb₂ := (Finset.mem_filter.mp hyb).2
      exact linesEq hn hq hne (ha₁.symm.trans hb₁) (ha₂.symm.trans hb₂)
    have hh := fixedCount c hc w.1.val (A w) hu (G w)
      (fun g hg => (Finset.mem_filter.mp hg).2)
    simpa only [hsize, Fintype.card_prod, Fintype.card_fin] using hh
  have hcover : bad ⊆ Finset.univ.biUnion G := by
    intro g hgb
    obtain ⟨K, hk, hK⟩ := hb g hgb
    let S : Finset (Fin q) := K.image Prod.fst
    have hi : Set.InjOn Prod.fst (↑K : Set (Fin q × Fin n)) := by
      intro u hu v hv he
      by_contra hne
      obtain ⟨l, hlu, hlv, hcol⟩ := hK u hu v hv hne
      exact hcol (congrArg (g l) he)
    have hsc : S.card = k := (Finset.card_image_of_injOn hi).trans hk
    have hs : S ∈ D := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hsc⟩
    have hrow (i : ↥S) : ∃ v : Fin n, (i.val, v) ∈ K := by
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp i.property
      obtain ⟨x, v⟩ := p
      change x = i.val at he
      exact ⟨v, he ▸ hp⟩
    let r (i : ↥S) := Classical.choose (hrow i)
    have hr (i : ↥S) : (i.val, r i) ∈ K := Classical.choose_spec (hrow i)
    let w : W := ⟨⟨S, hs⟩, r⟩
    have hval (x : Fin q) (hx : x ∈ S) : row w x = r ⟨x, hx⟩ := by
      simp [row, w, hx]
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_univ w, Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩⟩
    intro x hx y hy hne
    have hpne : (x, r ⟨x, hx⟩) ≠ (y, r ⟨y, hy⟩) :=
      fun he => hne (congrArg Prod.fst he)
    obtain ⟨l, hlx, hly, hlc⟩ := hK _ (hr ⟨x, hx⟩) _ (hr ⟨y, hy⟩) hpne
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, hlc⟩
    · change (row w x).val = value l x.val
      rw [hval x hx]
      exact hlx
    · change (row w y).val = value l y.val
      rw [hval y hy]
      exact hly
  have htotal : bad.card ≤ ∑ w : W, (G w).card := by
    apply (Finset.card_le_card hcover).trans
    apply Finset.card_biUnion_le
  calc
    bad.card * c ^ (k.choose 2) ≤ (∑ w : W, (G w).card) * c ^ (k.choose 2) :=
      Nat.mul_le_mul_right _ htotal
    _ = ∑ w : W, (G w).card * c ^ (k.choose 2) := by rw [Finset.sum_mul]
    _ ≤ ∑ _w : W, ((c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n)) :=
      Finset.sum_le_sum (fun w hw => hfixed w)
    _ = q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
      simp [hwcard, Nat.mul_assoc]

end K473

theorem K473_final :
∀ q q' k c : ℕ, 2 ≤ q' → q ≤ Nat.minFac q' → 1 ≤ c →
  (Finset.univ.filter (fun ω : Fin q' × Fin q' → Fin q → Fin c =>
    ∃ K : Finset (Fin q × Fin q'), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      ∃ ab : Fin q' × Fin q',
        (u.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (u.1 : ℕ)) % q' ∧
        (v.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (v.1 : ℕ)) % q' ∧
        ω ab u.1 ≠ ω ab v.1)).card * c ^ (k * (k - 1) / 2) ≤
    q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2) * (c ^ q) ^ (q' * q') := by
  classical
  intro q q' k c hn hq hc
  rw [← Nat.choose_two_right]
  apply K473.countAll q q' k c hn hq hc
  intro g hg
  exact (Finset.mem_filter.mp hg).2

namespace K476

open PEqualNP.CircuitLowerBounds
open Finset
open scoped BigOperators

abbrev Term (q : ℕ) := Finset (Fin q)
abbrev Family (q : ℕ) := Finset (Term q)
abbrev Colour (q c : ℕ) := Fin q → Fin c

def Narrow {q : ℕ} (F : Family q) (l : ℕ) : Prop :=
  ∀ X ∈ F, X.card ≤ l

def Clean {q c : ℕ} (χ : Colour q c) (X : Term q) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, χ i = χ j → i = j

def Plus {q : ℕ} (F : Family q) (K : Term q) : Prop :=
  ∃ X ∈ F, X ⊆ K

def Minus {q c : ℕ} (F : Family q) (χ : Colour q c) : Prop :=
  ∃ X ∈ F, Clean χ X

def extensions {q : ℕ} (F : Family q) (A : Term q) : Family q :=
  F.filter fun X => A ⊆ X

theorem mem_exts {q : ℕ} {F : Family q} {A X : Term q} :
    X ∈ extensions F A ↔ X ∈ F ∧ A ⊆ X := by
  simp only [extensions, Finset.mem_filter]

def pool (q k : ℕ) : Family q :=
  (Finset.univ : Term q).powersetCard k

theorem mem_pool {q k : ℕ} {K : Term q} :
    K ∈ pool q k ↔ K.card = k := by
  simp [pool, Finset.mem_powersetCard]

theorem clean_sub {q c : ℕ} {χ : Colour q c} {A B : Term q}
    (hAB : A ⊆ B) (hB : Clean χ B) : Clean χ A := by
  intro i hi j hj he
  exact hB i (hAB hi) j (hAB hj) he

theorem clean_pair {q c : ℕ} (χ : Colour q c) {a b : Fin q}
    (hab : a ≠ b) : Clean χ {a,b} ↔ χ a ≠ χ b := by
  classical
  simp only [Clean, Finset.mem_insert, Finset.mem_singleton]
  grind

private theorem pair_subset {q : ℕ} {i j : Fin q} {X : Term q}
    (hi : i ∈ X) (hj : j ∈ X) : ({i,j} : Term q) ⊆ X := by
  intro z hz
  rcases Finset.mem_insert.mp hz with he | hs
  · exact he ▸ hi
  · exact (Finset.mem_singleton.mp hs) ▸ hj

private theorem countCover {α β : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset β) (f : β → Finset α) (w u : ℕ)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ f i)
    (hb : ∀ i ∈ I, w * (f i).card ≤ u) :
    w * A.card ≤ I.card * u := by
  classical
  have hs : A ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hc x hx)
  have hu : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := by
    first | exact Finset.card_biUnion_le | exact?
  calc
    w * A.card ≤ w * (I.biUnion f).card :=
      Nat.mul_le_mul_left w (Finset.card_le_card hs)
    _ ≤ w * ∑ i ∈ I, (f i).card := Nat.mul_le_mul_left w hu
    _ = ∑ i ∈ I, w * (f i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, u := Finset.sum_le_sum hb
    _ = _ := by simp

private theorem unionBound {α : Type*} [DecidableEq α]
    (a : ℕ) (X Y : Finset α) :
    a * (X ∪ Y).card ≤ a * X.card + a * Y.card := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left a (Finset.card_union_le X Y)

private theorem injCount {α β : Type*}
    (A : Finset α) (B : Finset β) (f : α → β)
    (hm : ∀ x ∈ A, f x ∈ B)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.card ≤ B.card := by
  classical
  let g : ↥A → ↥B := fun x => ⟨f x.val, hm x.val x.property⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact hi x.val x.property y.val y.property (congrArg Subtype.val hxy)
  simpa using Fintype.card_le_of_injective g hg

private theorem freshSwapCount {q k : ℕ} (A : Term q) (u : Fin q)
    (huA : u ∉ A) :
    q * (extensions (pool q k) (insert u A)).card ≤
      k * (extensions (pool q k) A).card := by
  classical
  let E := extensions (pool q k) (insert u A)
  let H := extensions (pool q k) A
  let sw (v : Fin q) (K : Term q) := K.map (Equiv.swap u v).toEmbedding
  have smem (v z : Fin q) (K : Term q) :
      z ∈ sw v K ↔ Equiv.swap u v z ∈ K := by
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hz
      change Equiv.swap u v y = z at he
      subst z
      simpa using hy
    · intro hz
      exact Finset.mem_map.mpr ⟨Equiv.swap u v z, hz, by simp⟩
  let f : Term q × Fin q → Sigma (fun _ : Term q => Fin q) :=
    fun x => ⟨sw x.2 x.1, x.2⟩
  have h := injCount (E ×ˢ (Finset.univ : Term q))
      (H.sigma fun K => K) f (by
        rintro ⟨K,v⟩ hx
        have hK := mem_exts.mp (Finset.mem_product.mp hx).1
        have hu : u ∈ K := hK.2 (Finset.mem_insert_self u A)
        have hs : A ⊆ sw v K := by
          intro z hz
          apply (smem v z K).mpr
          have hzu : z ≠ u := by
            intro he
            exact huA (he ▸ hz)
          by_cases hzv : z = v
          · subst z
            simpa using hu
          · simpa [Equiv.swap_apply_def, hzu, hzv] using
              hK.2 (Finset.mem_insert_of_mem hz)
        apply Finset.mem_sigma.mpr
        refine ⟨mem_exts.mpr ⟨mem_pool.mpr ?_, hs⟩, (smem v v K).mpr ?_⟩
        · change (sw v K).card = k
          simpa [sw] using mem_pool.mp hK.1
        · simpa using hu) (by
        rintro ⟨K,v⟩ hx ⟨J,w⟩ hy he
        have hv : v = w := congrArg
          (fun s : Sigma (fun _ : Term q => Fin q) => s.2) he
        subst w
        have hK : sw v K = sw v J := congrArg Sigma.fst he
        have hKJ : K = J := by
          ext z
          have hh := Iff.of_eq (congrArg (fun T => Equiv.swap u v z ∈ T) hK)
          simpa [smem] using hh
        subst J
        rfl)
  have hSigma : (H.sigma fun K => K).card = H.card * k := by
    rw [Finset.card_sigma]
    calc
      ∑ K ∈ H, K.card = ∑ _K ∈ H, k := by
        apply Finset.sum_congr rfl
        intro K hK
        exact mem_pool.mp (mem_exts.mp hK).1
      _ = _ := by simp
  rw [hSigma] at h
  simpa [E, H, Nat.mul_comm] using h

private theorem plusCount {q k : ℕ} (hk : 0 < k) (U : Term q) :
    (q / k) ^ U.card * (extensions (pool q k) U).card ≤ (pool q k).card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [extensions]
  | @insert u U hu ih =>
    let z := (extensions (pool q k) (insert u U)).card
    let y := (extensions (pool q k) U).card
    have hs : q * z ≤ k * y := freshSwapCount U u hu
    have hd : (q / k) * k ≤ q := Nat.div_mul_le_self q k
    have hmul : k * ((q / k) * z) ≤ k * y := by
      calc
        k * ((q / k) * z) = ((q / k) * k) * z := by ring
        _ ≤ q * z := Nat.mul_le_mul_right z hd
        _ ≤ k * y := hs
    have hone : (q / k) * z ≤ y := by
      by_contra! hgt
      exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hk)
    rw [Finset.card_insert_of_notMem hu, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hone).trans ih

private def put {q c : ℕ} (χ : Colour q c) (i : Fin q) (v : Fin c) :
    Colour q c := fun j => if j = i then v else χ j

private theorem collisionCount {q c : ℕ} (B : Finset (Colour q c))
    (i j : Fin q) (hij : i ≠ j)
    (hs : ∀ χ ∈ B, ∀ v, put χ i v ∈ B) :
    c * (B.filter fun χ => χ i = χ j).card ≤ B.card := by
  classical
  let A := B.filter fun χ => χ i = χ j
  have hh := injCount (A ×ˢ (Finset.univ : Finset (Fin c))) B
    (fun x => put x.1 i x.2) (by
      rintro ⟨χ,v⟩ hx
      exact hs χ (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1 v) (by
      rintro ⟨χ,v⟩ hx ⟨ψ,w⟩ hy he
      have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      have hoff (z : Fin q) (hz : z ≠ i) : χ z = ψ z := by
        simpa [put, hz] using congrFun he z
      have hχ : χ = ψ := by
        funext z
        by_cases hz : z = i
        · subst z
          exact hx'.trans ((hoff j hij.symm).trans hy'.symm)
        · exact hoff z hz
      have hv : v = w := by simpa [put] using congrFun he i
      exact Prod.ext hχ hv)
  simpa [A, Nat.mul_comm] using hh

section

open scoped Classical

private theorem halve {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (B : Finset (Colour q c)) (A X : Term q) (hx : X.card ≤ l)
    (ha : ∀ χ ∈ B, Clean χ A)
    (hs : ∀ χ ∈ B, ∀ i ∈ X, i ∉ A → ∀ v, put χ i v ∈ B) :
    2 * (B.filter fun χ => ¬ Clean χ X).card ≤ B.card := by
  classical
  let I := X.powersetCard 2
  let bad (R : Term q) := B.filter fun χ => ¬ Clean χ R
  have hcover : ∀ χ ∈ bad X, ∃ R ∈ I, χ ∈ bad R := by
    intro χ hχ
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hχ
    by_contra hnone
    apply hn
    intro i hi j hj he
    by_contra hne
    apply hnone
    refine ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨pair_subset hi hj, by simp [hne]⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, fun hh => (clean_pair χ hne).mp hh he⟩
  have hpair : ∀ R ∈ I, c * (bad R).card ≤ B.card := by
    intro R hR
    obtain ⟨hr, hn⟩ := Finset.mem_powersetCard.mp hR
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hn
    subst R
    have hi : i ∈ X := hr (by simp)
    have hj : j ∈ X := hr (by simp)
    by_cases hia : i ∈ A
    · by_cases hja : j ∈ A
      · have hempty : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          obtain ⟨hb,hh⟩ := Finset.mem_filter.mp hχ
          apply hh
          exact clean_sub (pair_subset hia hja) (ha χ hb)
        simp [hempty]
      · have hh := collisionCount B j i hij.symm
            (fun χ hχ v => hs χ hχ j hj hja v)
        simpa [bad, clean_pair _ hij, eq_comm] using hh
    · have hh := collisionCount B i j hij
          (fun χ hχ v => hs χ hχ i hi hia v)
      simpa [bad, clean_pair _ hij] using hh
  have hcount := countCover (bad X) I bad c B.card hcover hpair
  have hI : 2 * I.card ≤ c := by
    have h1 := Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    have h2 : I.card = X.card * (X.card - 1) / 2 := by
      simp [I, Nat.choose_two_right]
    omega
  have hmul : c * (2 * (bad X).card) ≤ c * B.card := by
    calc
      c * (2 * (bad X).card) = 2 * (c * (bad X).card) := by ring
      _ ≤ 2 * (I.card * B.card) := Nat.mul_le_mul_left 2 hcount
      _ = (2 * I.card) * B.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  by_contra! hgt
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hc)

end

def Separated {q : ℕ} (A : Term q) (B : Family q) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ i ∈ X, i ∈ Y → i ∈ A

private noncomputable def stain {q : ℕ} (c : ℕ) (A : Term q) (B : Family q) :
    Finset (Colour q c) := by
  classical
  exact Finset.univ.filter fun χ => Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X

private theorem mem_stain {q c : ℕ} {A : Term q} {B : Family q}
    {χ : Colour q c} :
    χ ∈ stain c A B ↔ Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X := by
  classical
  simp [stain]

private theorem stainCount {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (A : Term q) (B : Family q) (hw : Narrow B l) (hs : Separated A B) :
    2 ^ B.card * (stain c A B).card ≤ c ^ q := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have hh := Finset.card_le_univ (stain c A (∅ : Family q))
    simpa using hh
  | @insert X B hx ih =>
    have hsub : B ⊆ insert X B := Finset.subset_insert X B
    have hb := ih (fun Y hy => hw Y (hsub hy))
        (fun Y hy Z hz => hs Y (hsub hy) Z (hsub hz))
    let E := stain c A B
    have he : 2 * (E.filter fun χ => ¬ Clean χ X).card ≤ E.card := by
      apply halve hc hcl E A X (hw X (by simp))
      · intro χ hχ
        exact (mem_stain.mp hχ).1
      · intro χ hχ i hi hia v
        obtain ⟨ha,hf⟩ := mem_stain.mp hχ
        have same (Y : Term q) (hiy : i ∉ Y) (Z : Clean (put χ i v) Y) :
            Clean χ Y := by
          intro a hya b hyb hab
          have hai : a ≠ i := fun h => hiy (h ▸ hya)
          have hbi : b ≠ i := fun h => hiy (h ▸ hyb)
          exact Z a hya b hyb (by simpa [put, hai, hbi] using hab)
        apply mem_stain.mpr
        constructor
        · intro a hya b hyb hab
          have hai : a ≠ i := fun h => hia (h ▸ hya)
          have hbi : b ≠ i := fun h => hia (h ▸ hyb)
          exact ha a hya b hyb (by simpa [put, hai, hbi] using hab)
        · intro Y hY hclean
          have hxy : X ≠ Y := fun h => hx (h.symm ▸ hY)
          have hiy : i ∉ Y := fun h =>
            hia (hs X (by simp) Y (hsub hY) hxy i hi h)
          exact hf Y hY (same Y hiy hclean)
    have hE : stain c A (insert X B) = E.filter fun χ => ¬ Clean χ X := by
      ext χ
      simp only [E, Finset.mem_filter, mem_stain, Finset.forall_mem_insert]
      tauto
    rw [Finset.card_insert_of_notMem hx, pow_succ, Nat.mul_assoc, hE]
    exact (Nat.mul_le_mul_left _ he).trans hb

private theorem packCore {q l p r : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (A : Term q) (hw : Narrow F l)
    (hd : (l*p)^(r+1) < (extensions F A).card)
    (hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r) :
    ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  suffices go : ∀ n ≤ p, ∃ B ⊆ extensions F A, B.card = n ∧ Separated A B by
    exact go p le_rfl
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨∅, Finset.empty_subset _, rfl, by simp [Separated]⟩
  | succ n ih =>
    intro hn
    obtain ⟨B,hB,hcard,hsep⟩ := ih (by omega)
    let H := B.biUnion fun X => X \ A
    have hH : H.card ≤ n*l := by
      have hh := countCover H B (fun X => X \ A) 1 l
        (fun i hi => Finset.mem_biUnion.mp hi) (by
          intro X hX
          simpa using (Finset.card_le_card (Finset.sdiff_subset :
            X \ A ⊆ X)).trans (hw X (mem_exts.mp (hB hX)).1))
      simpa [hcard] using hh
    let G := H.biUnion fun i => extensions F (insert i A)
    have hG : G.card ≤ H.card * (l*p)^r := by
      have hh := countCover G H (fun i => extensions F (insert i A)) 1
        ((l*p)^r) (fun X hX => Finset.mem_biUnion.mp hX) (by
          intro i hi
          obtain ⟨Y,hY,hiY⟩ := Finset.mem_biUnion.mp hi
          simpa using hs i (Finset.mem_sdiff.mp hiY).2)
      simpa using hh
    have hn' : n*l+1 ≤ l*p := by
      have hh := Nat.mul_le_mul_right l hn
      rw [Nat.succ_mul, Nat.mul_comm p l] at hh
      omega
    have hmpos : 0 < (l*p)^r := pow_pos (Nat.mul_pos hl hp) r
    have hsmall : (insert A G).card ≤ (l*p)^(r+1) := by
      calc
        (insert A G).card ≤ G.card+1 := Finset.card_insert_le _ _
        _ ≤ (n*l)*(l*p)^r+1 := by
          have hh := Nat.mul_le_mul_right ((l*p)^r) hH
          omega
        _ ≤ (n*l+1)*(l*p)^r := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (l*p)*(l*p)^r := Nat.mul_le_mul_right _ hn'
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    have hnew : ∃ X ∈ extensions F A, X ∉ insert A G := by
      by_contra! hnone
      have hh := Finset.card_le_card (show extensions F A ⊆ insert A G from hnone)
      omega
    obtain ⟨X,hX,hfresh⟩ := hnew
    have hxa : X ≠ A := fun he => hfresh (he ▸ Finset.mem_insert_self A G)
    have hnotG : X ∉ G := fun h => hfresh (Finset.mem_insert_of_mem h)
    have havoid {i : Fin q} (hi : i ∈ X) (hH' : i ∈ H) : False := by
      apply hnotG
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hH',mem_exts.mpr ⟨(mem_exts.mp hX).1, ?_⟩⟩
      exact Finset.insert_subset hi (mem_exts.mp hX).2
    have hxb : X ∉ B := by
      intro hmem
      apply hxa
      apply Finset.Subset.antisymm _ (mem_exts.mp hX).2
      intro i hi
      by_contra hia
      exact havoid hi (Finset.mem_biUnion.mpr ⟨X,hmem,Finset.mem_sdiff.mpr ⟨hi,hia⟩⟩)
    refine ⟨insert X B, Finset.insert_subset hX hB, by simp [hxb,hcard], ?_⟩
    intro Y hY Z hZ hyz i hiY hiZ
    rcases Finset.mem_insert.mp hY with heY | hy
    · subst Y
      rcases Finset.mem_insert.mp hZ with heZ | hz
      · exact False.elim (hyz heZ.symm)
      · by_contra hia
        exact havoid hiY (Finset.mem_biUnion.mpr ⟨Z,hz,Finset.mem_sdiff.mpr ⟨hiZ,hia⟩⟩)
    · rcases Finset.mem_insert.mp hZ with heZ | hz
      · subst Z
        by_contra hia
        exact havoid hiZ (Finset.mem_biUnion.mpr ⟨Y,hy,Finset.mem_sdiff.mpr ⟨hiY,hia⟩⟩)
      · exact hsep Y hy Z hz hyz i hiY hiZ

private theorem findFlower {q l p : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (hw : Narrow F l) (hd : (l*p)^l < F.card) :
    ∃ A : Term q, ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  have go : ∀ r (A : Term q), A.card+r = l →
      (l*p)^r < (extensions F A).card →
      ∃ C : Term q, ∃ B ⊆ extensions F C, B.card = p ∧ Separated C B := by
    intro r
    induction r with
    | zero =>
      intro A ha he
      have hsub : extensions F A ⊆ {A} := by
        intro X hX
        obtain ⟨hx,hax⟩ := mem_exts.mp hX
        have hle : X.card ≤ A.card := by simpa using (hw X hx).trans (by omega : l ≤ A.card)
        have heq : A = X := Finset.eq_of_subset_of_card_le hax hle
        simp [heq]
      have hh := Finset.card_le_card hsub
      simp at he hh
      omega
    | succ r ih =>
      intro A ha he
      by_cases hex : ∃ i ∉ A, (l*p)^r < (extensions F (insert i A)).card
      · obtain ⟨i,hi,hlarge⟩ := hex
        apply ih (insert i A) _ hlarge
        rw [Finset.card_insert_of_notMem hi]
        omega
      · have hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r := by
          intro i hi
          exact le_of_not_gt (fun hh => hex ⟨i,hi,hh⟩)
        exact ⟨A, packCore hl hp F A hw he hs⟩
  apply go l ∅ (by simp)
  simpa [extensions] using hd

private def Reduced {q c : ℕ} (F G : Family q) (N : Finset (Colour q c))
    (l p : ℕ) : Prop :=
  Narrow G l ∧ G.card ≤ (l*p)^l ∧
  2^p * N.card ≤ F.card * c^q ∧
  (∀ K, Plus F K → Plus G K) ∧
  (∀ χ, χ ∉ N → Minus G χ → Minus F χ)

private theorem compress {q c l p : ℕ} (hl : 0 < l) (hp : 2 ≤ p)
    (hc : 0 < c) (hcl : l*(l-1) ≤ c) (F : Family q) (hw : Narrow F l) :
    ∃ G N, Reduced F G (N : Finset (Colour q c)) l p := by
  classical
  suffices go : ∀ n (H : Family q), H.card = n → Narrow H l →
      ∃ G N, Reduced H G (N : Finset (Colour q c)) l p by
    exact go F.card F rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn hwidth
    by_cases hcard : H.card ≤ (l*p)^l
    · exact ⟨H,∅,hwidth,hcard,by simp,fun _ h => h,fun _ _ h => h⟩
    · obtain ⟨A,B,hB,hpB,hsep⟩ :=
        findFlower hl (by omega : 0 < p) H hwidth (lt_of_not_ge hcard)
      have hsub : B ⊆ H := by
        intro X hx
        exact (mem_exts.mp (hB hx)).1
      have hA (X) (hx : X ∈ B) : A ⊆ X := (mem_exts.mp (hB hx)).2
      have hbpos : 0 < B.card := by omega
      obtain ⟨X,hX⟩ := Finset.card_pos.mp hbpos
      let J := insert A (H \ B)
      have hjw : Narrow J l := by
        intro Y hy
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          exact (Finset.card_le_card (hA X hX)).trans (hwidth X (hsub hX))
        · exact hwidth Y (Finset.mem_sdiff.mp hrest).1
      have hjlt : J.card < n := by
        have h1 := Finset.card_insert_le A (H \ B)
        have h2 := Finset.card_sdiff_of_subset hsub
        have h3 := Finset.card_le_card hsub
        change (insert A (H \ B)).card < n
        omega
      obtain ⟨G,N,hgw,hgm,hcost,hplus,hminus⟩ := ih J.card hjlt J rfl hjw
      let E := stain c A B
      have hE : 2^p * E.card ≤ c^q := by
        simpa only [hpB] using
          stainCount hc hcl A B (fun Y hy => hwidth Y (hsub hy)) hsep
      refine ⟨G,N ∪ E,hgw,hgm,?_,?_,?_⟩
      · calc
          2^p * (N ∪ E).card ≤ 2^p*N.card + 2^p*E.card := unionBound _ _ _
          _ ≤ J.card*c^q + c^q := Nat.add_le_add hcost hE
          _ = (J.card+1)*c^q := by ring
          _ ≤ H.card*c^q := Nat.mul_le_mul_right _ (by omega)
      · intro K hk
        obtain ⟨Y,hy,hyK⟩ := hk
        apply hplus
        by_cases hYB : Y ∈ B
        · exact ⟨A,Finset.mem_insert_self _ _,(hA Y hYB).trans hyK⟩
        · exact ⟨Y,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy,hYB⟩),hyK⟩
      · intro χ hχ hg
        have hnχ : χ ∉ N := fun h => hχ (Finset.mem_union_left _ h)
        obtain ⟨Y,hy,hclean⟩ := hminus χ hnχ hg
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          by_contra hfail
          apply hχ
          apply Finset.mem_union_right
          apply mem_stain.mpr
          exact ⟨hclean, fun Z hz hf => hfail ⟨Z,hsub hz,hf⟩⟩
        · exact ⟨Y,(Finset.mem_sdiff.mp hrest).1,hclean⟩

structure Params where
  q : ℕ
  k : ℕ
  l : ℕ
  c : ℕ
  p : ℕ

namespace Params

def M (d : Params) := (d.l*d.p)^d.l
def W (d : Params) := (d.q/d.k)^d.l

structure Regular (d : Params) : Prop where
  hk : 0 < d.k
  hkq : d.k ≤ d.q
  hl : 2 ≤ d.l
  hp : 2 ≤ d.p
  hc : 0 < d.c
  hcl : d.l*(d.l-1) ≤ d.c

private theorem Mtwo (d : Params) (h : Regular d) : 2 ≤ d.M := by
  have hl := h.hl
  have hp := h.hp
  have hb : 2 ≤ d.l*d.p := by nlinarith
  have hh : (d.l*d.p)^1 ≤ (d.l*d.p)^d.l :=
    Nat.pow_le_pow_right (by omega) (by omega)
  change 2 ≤ (d.l*d.p)^d.l
  exact hb.trans (by simpa only [pow_one] using hh)

structure Loss (d : Params) where
  pos : Family d.q
  neg : Finset (Colour d.q d.c)

def zeroLoss (d : Params) : Loss d := ⟨∅,∅⟩

noncomputable def merge {d : Params} (e u : Loss d) : Loss d := by
  classical
  exact ⟨e.pos ∪ u.pos, e.neg ∪ u.neg⟩

def Cost {d : Params} (e : Loss d) (t : ℕ) : Prop :=
  d.W*e.pos.card ≤ t*(pool d.q d.k).card ∧ 2^d.p*e.neg.card ≤ t*d.c^d.q

private theorem addCost {d : Params} {e u : Loss d} {s t : ℕ}
    (he : Cost e s) (hu : Cost u t) : Cost (merge e u) (s+t) := by
  classical
  constructor
  · exact (unionBound d.W e.pos u.pos).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.1 hu.1)
  · exact (unionBound (2^d.p) e.neg u.neg).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.2 hu.2)

structure Signal (d : Params) where
  fam : Family d.q
  pos : Term d.q → Bool
  neg : Colour d.q d.c → Bool

def Good {d : Params} (e : Loss d) (a : Signal d) : Prop :=
  Narrow a.fam d.l ∧ a.fam.card ≤ d.M ∧
  (∀ K ∈ pool d.q d.k, K ∉ e.pos → a.pos K = true → Plus a.fam K) ∧
  (∀ χ, χ ∉ e.neg → Minus a.fam χ → a.neg χ = true)

private theorem weaken {d : Params} {e : Loss d} (u : Loss d)
    {a : Signal d} (h : Good e a) : Good (merge e u) a := by
  classical
  exact ⟨h.1,h.2.1,
    fun K hK hn => h.2.2.1 K hK (fun he => hn (Finset.mem_union_left _ he)),
    fun χ hn => h.2.2.2 χ (fun he => hn (Finset.mem_union_left _ he))⟩

private def bop (a x y : Bool) : Bool :=
  if a then x && y else x || y

private def joinP (a : Bool) (P Q : Prop) : Prop :=
  if a then P ∧ Q else P ∨ Q

private theorem bop_true (a x y : Bool) :
    bop a x y = true ↔ joinP a (x = true) (y = true) := by
  cases a <;> cases x <;> cases y <;> simp [bop, joinP]

private theorem join_mono (a : Bool) {P Q R S : Prop}
    (hp : P → R) (hq : Q → S) : joinP a P Q → joinP a R S := by
  cases a <;> simp only [joinP, Bool.false_eq_true, if_false, if_true]
  · exact Or.imp hp hq
  · exact And.imp hp hq

private theorem rawGate (d : Params) (h : Regular d) (a : Bool)
    (F G : Family d.q) (hf : Narrow F d.l) (hg : Narrow G d.l)
    (hfM : F.card ≤ d.M) (hgM : G.card ≤ d.M) :
    ∃ R : Family d.q, ∃ E : Family d.q,
      Narrow R d.l ∧ R.card ≤ d.M^2 ∧
      d.W*E.card ≤ d.M^2*(pool d.q d.k).card ∧
      (∀ K ∈ pool d.q d.k, K ∉ E →
        joinP a (Plus F K) (Plus G K) → Plus R K) ∧
      (∀ χ : Colour d.q d.c, Minus R χ →
        joinP a (Minus F χ) (Minus G χ)) := by
  classical
  cases a with
  | false =>
    refine ⟨F ∪ G,∅,?_,?_,by simp,?_,?_⟩
    · intro X hX
      exact (Finset.mem_union.mp hX).elim (hf X) (hg X)
    · have htwo := Mtwo d h
      have hsum := Finset.card_union_le F G
      have hh := Nat.mul_le_mul_right d.M htwo
      nlinarith
    · intro K hK hE hpass
      rcases (show Plus F K ∨ Plus G K from hpass) with ⟨X,hX,hs⟩ | ⟨X,hX,hs⟩
      · exact ⟨X,Finset.mem_union_left _ hX,hs⟩
      · exact ⟨X,Finset.mem_union_right _ hX,hs⟩
    · intro χ hpass
      obtain ⟨X,hX,hc⟩ := hpass
      rcases Finset.mem_union.mp hX with hF | hG
      · exact Or.inl ⟨X,hF,hc⟩
      · exact Or.inr ⟨X,hG,hc⟩
  | true =>
    let T := (F ×ˢ G).image fun z => z.1 ∪ z.2
    let R := T.filter fun X => X.card ≤ d.l
    let H := T.filter fun X => d.l < X.card
    let E := H.biUnion fun X => extensions (pool d.q d.k) X
    have hT : T.card ≤ d.M^2 := by
      calc
        T.card ≤ (F ×ˢ G).card := Finset.card_image_le
        _ ≤ d.M^2 := by
          rw [Finset.card_product, pow_two]
          exact Nat.mul_le_mul hfM hgM
    have hH : H.card ≤ d.M^2 := (Finset.card_filter_le _ _).trans hT
    have hb : 0 < d.q / d.k := Nat.div_pos h.hkq h.hk
    refine ⟨R,E,(fun X hX => (Finset.mem_filter.mp hX).2),
      (Finset.card_filter_le _ _).trans hT,?_,?_,?_⟩
    · have hh := countCover E H (fun X => extensions (pool d.q d.k) X)
          d.W (pool d.q d.k).card (fun K hK => Finset.mem_biUnion.mp hK) (by
            intro X hX
            have hlarge := (Finset.mem_filter.mp hX).2
            have hpow : d.W ≤ (d.q/d.k)^X.card :=
              Nat.pow_le_pow_right hb (by omega)
            exact (Nat.mul_le_mul_right _ hpow).trans (plusCount h.hk X))
      exact hh.trans (Nat.mul_le_mul_right _ hH)
    · intro K hk hE hpass
      obtain ⟨⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ :=
        (show Plus F K ∧ Plus G K from hpass)
      have ht : X ∪ Y ∈ T := Finset.mem_image.mpr
        ⟨(X,Y),Finset.mem_product.mpr ⟨hX,hY⟩,rfl⟩
      have hs : X ∪ Y ⊆ K := Finset.union_subset hx hy
      have hsize : (X ∪ Y).card ≤ d.l := by
        by_contra! hgt
        exact hE (Finset.mem_biUnion.mpr ⟨X ∪ Y,
          Finset.mem_filter.mpr ⟨ht,hgt⟩, mem_exts.mpr ⟨hk,hs⟩⟩)
      exact ⟨X ∪ Y,Finset.mem_filter.mpr ⟨ht,hsize⟩,hs⟩
    · intro χ hpass
      obtain ⟨U,hU,hc⟩ := hpass
      obtain ⟨⟨X,Y⟩,hxy,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
      change X ∪ Y = U at he
      subst U
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      exact And.intro ⟨X,hx,clean_sub Finset.subset_union_left hc⟩
        ⟨Y,hy,clean_sub Finset.subset_union_right hc⟩

private def combined {d : Params} (a : Bool) (F : Family d.q)
    (x y : Signal d) : Signal d :=
  ⟨F,fun K => bop a (x.pos K) (y.pos K),
     fun χ => bop a (x.neg χ) (y.neg χ)⟩

private theorem combine {d : Params} (h : Regular d) (a : Bool)
    (e : Loss d) (x y : Signal d) (hx : Good e x) (hy : Good e y) :
    ∃ F u, Cost u (d.M^2) ∧ Good (merge e u) (combined a F x y) := by
  classical
  obtain ⟨R,E,hr,hrM,hE,hrp,hrn⟩ :=
    rawGate d h a x.fam y.fam hx.1 hy.1 hx.2.1 hy.2.1
  obtain ⟨F,N,hf,hM,hN,hp,hn⟩ :=
    compress (by have hh := h.hl; omega) h.hp h.hc h.hcl R hr
  let u : Loss d := ⟨E,N⟩
  refine ⟨F,u,⟨hE,hN.trans (Nat.mul_le_mul_right _ hrM)⟩,hf,hM,?_,?_⟩
  · intro K hK hnot hv
    have hne : K ∉ e.pos := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : K ∉ E := fun hh => hnot (Finset.mem_union_right _ hh)
    apply hp
    apply hrp K hK hnu
    exact join_mono a (hx.2.2.1 K hK hne) (hy.2.2.1 K hK hne)
      ((bop_true _ _ _).mp hv)
  · intro χ hnot hpass
    have hne : χ ∉ e.neg := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : χ ∉ N := fun hh => hnot (Finset.mem_union_right _ hh)
    apply (bop_true _ _ _).mpr
    exact join_mono a (hx.2.2.2 χ hne) (hy.2.2.2 χ hne)
      (hrn χ (hn χ hnu hpass))

private def constSig (d : Params) (a : Bool) : Signal d :=
  ⟨if a then {∅} else ∅,fun _ => a,fun _ => a⟩

private theorem constGood {d : Params} (h : Regular d) (e : Loss d) (a : Bool) :
    Good e (constSig d a) := by
  have htwo := Mtwo d h
  cases a <;>
    simp [Good, constSig, Narrow, Plus, Minus, Clean] <;> omega

private theorem readGood {α : Type*} {P : α → Prop} (xs : List α) (z : α)
    (hz : P z) (hx : ∀ x ∈ xs, P x) (i : ℕ) : P (xs.getD i z) := by
  induction xs generalizing i with
  | nil => simpa [List.getD] using hz
  | cons x xs ih =>
    cases i with
    | zero => simpa [List.getD] using hx x (by simp)
    | succ i =>
      simpa [List.getD] using ih (fun y hy => hx y (by simp [hy])) i

private theorem mapRead {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (z : α) :
    f (xs.getD i z) = (xs.map f).getD i (f z) := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def opOf : Bool → GateOp
  | true => GateOp.and
  | false => GateOp.or

private theorem padEval (a : Bool) (xs : List Bool) (hlen : xs.length ≤ 2) :
    bop a (xs.getD 0 a) (xs.getD 1 a) = (opOf a).eval xs := by
  cases xs with
  | nil => cases a <;> rfl
  | cons x xs =>
    cases xs with
    | nil => cases a <;> cases x <;> rfl
    | cons y xs =>
      cases xs with
      | nil => cases a <;> cases x <;> cases y <;> rfl
      | cons z zs => simp at hlen

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem simulation {d : Params} (h : Regular d) (o : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (∃ a, g.op = opOf a) ∧ g.inputs.length ≤ 2)
    (w : List (Signal d)) (e : Loss d) (t : ℕ)
    (hw : ∀ x ∈ w, Good e x) (he : Cost e t) :
    ∃ z : Signal d, ∃ u : Loss d,
      Good u z ∧ Cost u (t + gs.length*d.M^2) ∧
      (∀ K, z.pos K = (gs.foldl step (w.map fun x => x.pos K)).getD o false) ∧
      (∀ χ, z.neg χ = (gs.foldl step (w.map fun x => x.neg χ)).getD o false) := by
  classical
  induction gs generalizing w e t with
  | nil =>
    let z := w.getD o (constSig d false)
    refine ⟨z,e,readGood w _ (constGood h e false) hw o,by simpa using he,?_,?_⟩
    · intro K
      exact mapRead (fun x : Signal d => x.pos K) w o _
    · intro χ
      exact mapRead (fun x : Signal d => x.neg χ) w o _
  | cons g gs ih =>
    obtain ⟨⟨a,ha⟩,hlen⟩ := hgs g (by simp)
    let args := g.inputs.map fun i => w.getD i (constSig d false)
    have hargs : ∀ x ∈ args, Good e x := by
      intro x hx
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp hx
      subst x
      exact readGood w _ (constGood h e false) hw i
    let x := args.getD 0 (constSig d a)
    let y := args.getD 1 (constSig d a)
    obtain ⟨F,u,hu,hz⟩ := combine h a e x y
      (readGood args _ (constGood h e a) hargs 0)
      (readGood args _ (constGood h e a) hargs 1)
    let z := combined a F x y
    have hw' : ∀ s ∈ w ++ [z], Good (merge e u) s := by
      intro s hs
      rcases List.mem_append.mp hs with ho | hn
      · exact weaken u (hw s ho)
      · have hh : s = z := by simpa using hn
        exact hh ▸ hz
    have project (f : Signal d → Bool)
        (hf : ∀ b, f (constSig d b) = b)
        (hzf : f z = bop a (f x) (f y)) :
        (w ++ [z]).map f = step (w.map f) g := by
      have hmap : args.map f = g.inputs.map fun i => (w.map f).getD i false := by
        simp only [args, List.map_map]
        apply congrArg (fun v : ℕ → Bool => g.inputs.map v)
        funext i
        simpa [Function.comp_def, hf] using mapRead f w i (constSig d false)
      have hv : f z = g.op.eval (g.inputs.map fun i => (w.map f).getD i false) := by
        have hlen' : (args.map f).length ≤ 2 := by simpa [args] using hlen
        rw [hzf]
        dsimp only [x,y]
        rw [mapRead f args 0 (constSig d a), mapRead f args 1 (constSig d a),
          hf a, padEval a (args.map f) hlen', ← ha, hmap]
      simp [step,hv]
    obtain ⟨s,v,hs,hcost,hp,hn⟩ := ih
      (fun g' hg' => hgs g' (by simp [hg'])) (w ++ [z]) (merge e u)
      (t+d.M^2) hw' (addCost he hu)
    refine ⟨s,v,hs,?_,?_,?_⟩
    · have hh : t + (g::gs).length*d.M^2 = (t+d.M^2)+gs.length*d.M^2 := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      rwa [hh]
    · intro K
      simpa only [project (fun b => b.pos K) (fun _ => rfl) rfl,
        List.foldl_cons] using hp K
    · intro χ
      simpa only [project (fun b => b.neg χ) (fun _ => rfl) rfl,
        List.foldl_cons] using hn χ

end Params

def tri (n : ℕ) := n*(n-1)/2

private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ n =>
    change ((n+1+1)*(n+1))/2 = ((n+1)*n)/2+(n+1)
    have he : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [he]
    omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem row_lt {i j b : ℕ} (hij : i < j) (hjb : j < b) :
    tri j + i < tri b := by
  have hh := tri_mono (show j+1 ≤ b from hjb)
  rw [tri_succ] at hh
  omega

private def code {q : ℕ} (z : Fin q × Fin q) : ℕ := tri z.2.val + z.1.val

private theorem code_inj {q : ℕ} {z w : Fin q × Fin q}
    (hz : z.1 < z.2) (hw : w.1 < w.2) (he : code z = code w) : z = w := by
  have hz' : z.1.val < z.2.val := hz
  have hw' : w.1.val < w.2.val := hw
  dsimp only [code] at he
  have hj : z.2.val = w.2.val := by
    rcases lt_trichotomy z.2.val w.2.val with hlt | heq | hgt
    · have hh := row_lt hz' hlt
      omega
    · exact heq
    · have hh := row_lt hw' hgt
      omega
  rw [hj] at he
  exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) (Fin.ext hj)

noncomputable def inputFam (q i : ℕ) : Family q := by
  classical
  exact if h : ∃ z : Fin q × Fin q, z.1 < z.2 ∧ code z = i
    then {{h.choose.1,h.choose.2}} else ∅

private theorem pairFam {q : ℕ} (i j : Fin q) (hij : i < j) :
    inputFam q (tri j.val+i.val) = {{i,j}} := by
  classical
  unfold inputFam
  split
  next h =>
    have he : h.choose = (i,j) :=
      code_inj h.choose_spec.1 hij h.choose_spec.2
    rw [he]
  next h => exact False.elim (h ⟨(i,j),hij,rfl⟩)

noncomputable def positiveBits {q : ℕ} (K : Term q) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Plus (inputFam q i.val) K)

noncomputable def negativeBits {q c : ℕ} (χ : Colour q c) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Minus (inputFam q i.val) χ)

private theorem readFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  simp [List.getD, i.isLt]

theorem positiveEdge {q : ℕ} (K : Term q) (i j : Fin q)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i.val < j.val) :
    (List.ofFn (positiveBits K)).getD (tri j.val+i.val) false = true := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  simp [positiveBits,t,pairFam i j hij,Plus,pair_subset hi hj]

theorem negativeEdge {q c : ℕ} (χ : Colour q c) (i j : Fin q)
    (hij : i.val < j.val) :
    (List.ofFn (negativeBits χ)).getD (tri j.val+i.val) false = decide (χ i ≠ χ j) := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  have hne : i ≠ j := ne_of_lt (show i < j from hij)
  simp [negativeBits,t,pairFam i j hij,Minus,clean_pair χ hne]

private noncomputable def leaf (d : Params) (i : Fin (tri d.q)) : Params.Signal d :=
  ⟨inputFam d.q i.val,fun K => positiveBits K i,fun χ => negativeBits χ i⟩

private theorem leafGood (d : Params) (h : Params.Regular d) (i : Fin (tri d.q)) :
    Params.Good (Params.zeroLoss d) (leaf d i) := by
  classical
  have htwo := Params.Mtwo d h
  refine ⟨?_,?_,?_,?_⟩
  · change Narrow (inputFam d.q i.val) d.l
    unfold inputFam
    split
    next he =>
      intro X hX
      have hh := Finset.mem_singleton.mp hX
      subst X
      have hc := Finset.card_insert_le he.choose.1 ({he.choose.2} : Term d.q)
      have hl := h.hl
      simp only [Finset.card_singleton] at hc
      omega
    next he => simp [Narrow]
  · change (inputFam d.q i.val).card ≤ d.M
    unfold inputFam
    split <;> simp <;> omega
  · intro K hK hnot hpass
    simpa [leaf,positiveBits] using hpass
  · intro χ hnot hpass
    simpa [leaf,negativeBits] using hpass

private theorem circuitRep (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) :
    ∃ z : Params.Signal d, ∃ e : Params.Loss d,
      Params.Good e z ∧ Params.Cost e (D.size*d.M^2) ∧
      (∀ K, z.pos K = D.eval (List.ofFn (positiveBits K))) ∧
      (∀ χ, z.neg χ = D.eval (List.ofFn (negativeBits χ))) := by
  classical
  let w := List.ofFn (leaf d)
  have hw : ∀ x ∈ w, Params.Good (Params.zeroLoss d) x := by
    intro x hx
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hx
    subst x
    exact leafGood d h i
  have hgs : ∀ g ∈ D.gates, (∃ a, g.op = Params.opOf a) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop,hlen⟩ := hm g hg
    have hor : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
    exact ⟨hor.elim (fun he => ⟨true,he⟩) (fun he => ⟨false,he⟩),hlen⟩
  obtain ⟨z,e,hz,he,hp,hn⟩ := Params.simulation h D.output D.gates hgs w
    (Params.zeroLoss d) 0 hw (by simp [Params.Cost,Params.zeroLoss])
  have hstep : Params.step = fun (ws : List Bool) (g : Gate) =>
      ws ++ [g.op.eval (g.inputs.map fun i => ws[i]?.getD false)] := by
    funext ws g
    simp [Params.step, List.getD]
  refine ⟨z,e,hz,by simpa [Circuit.size] using he,?_,?_⟩
  · intro K
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hp K
  · intro χ
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hn χ

private theorem incompatible (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) (S : Finset (Colour d.q d.c))
    (hS : 8*S.card ≤ 3*d.c^d.q)
    (hp : ∀ K ∈ pool d.q d.k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false)
    (ht : D.size*d.M^2 < d.W) (ht' : 8*(D.size*d.M^2) < 2^d.p) : False := by
  classical
  obtain ⟨z,e,hz,he,hpos,hneg⟩ := circuitRep d h D hm
  let P := pool d.q d.k
  let T := d.c^d.q
  have hPc : 0 < P.card := by
    simpa [P,pool] using (Nat.choose_pos h.hkq)
  have hTc : 0 < T := pow_pos h.hc _
  have hE : e.pos.card < P.card := by
    by_contra! hbad
    have hh := Nat.mul_le_mul_left d.W hbad
    have hh' := Nat.mul_lt_mul_of_pos_right ht hPc
    have hcost := he.1
    change d.W*e.pos.card ≤ D.size*d.M^2*P.card at hcost
    omega
  have hex : ∃ K ∈ P, K ∉ e.pos := by
    by_contra! hsub
    exact (not_le_of_gt hE) (Finset.card_le_card (show P ⊆ e.pos from hsub))
  obtain ⟨K,hK,hok⟩ := hex
  obtain ⟨X,hX,hXK⟩ := hz.2.2.1 K hK hok ((hpos K).trans (hp K hK))
  let U : Finset (Colour d.q d.c) := Finset.univ
  let B := U.filter fun χ => ¬ Clean χ X
  have hU : U.card = T := by simp [U,T]
  have hB : 2*B.card ≤ T := by
    rw [← hU]
    apply halve h.hc h.hcl U ∅ X (hz.1 X hX)
    · intro χ hχ
      simp [Clean]
    · intro χ hχ i hi hiA v
      exact Finset.mem_univ _
  have hN : 8*e.neg.card < T := by
    have hh := Nat.mul_le_mul_left 8 he.2
    have hh' := Nat.mul_lt_mul_of_pos_right ht' hTc
    have hp2 : 0 < 2^d.p := by positivity
    by_contra! hbad
    have hh'' := Nat.mul_le_mul_left (2^d.p) hbad
    change 8*(2^d.p*e.neg.card) ≤ 8*(D.size*d.M^2*T) at hh
    nlinarith only [hh,hh',hh'']
  have hsub : U ⊆ B ∪ (S ∪ e.neg) := by
    intro χ hχ
    by_cases hclean : Clean χ X
    · by_cases hs : χ ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
      · by_cases hne : χ ∈ e.neg
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hne)
        · have hv := hz.2.2.2 χ hne ⟨X,hX,hclean⟩
          have hf := (hneg χ).trans (hn χ hs)
          rw [hf] at hv
          contradiction
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hχ,hclean⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le B (S ∪ e.neg)
  have h3 := Finset.card_union_le S e.neg
  change 8*S.card ≤ 3*T at hS
  omega

theorem floorBound (q k l c : ℕ) (D : Circuit)
    (hl : 2 ≤ l) (hcl : l*(l-1) ≤ c)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) (S : Finset (Colour q c))
    (hS : 8*S.card ≤ 3*c^q)
    (hp : ∀ K ∈ pool q k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false) :
    (q / (4*k*l^4*(Nat.log 2 q+1)^2))^l ≤ D.size := by
  classical
  have hlpos : 0 < l := by omega
  by_cases hk0 : k = 0
  · subst k
    simp [Nat.zero_pow hlpos]
  have hk : 0 < k := by omega
  let L := Nat.log 2 q+1
  let p := 2*l*L
  let m := l*p
  let a := q/(4*k*l^4*L^2)
  let d : Params := ⟨q,k,l,c,p⟩
  have hL : 0 < L := Nat.succ_pos _
  have hp2 : 2 ≤ p := by
    dsimp [p]
    have hh := Nat.mul_le_mul_left (2*l) (show 1 ≤ L by omega)
    omega
  have hm2 : 2 ≤ m := by dsimp [m]; nlinarith
  have hden : 4*k*l^4*L^2 = k*m^2 := by dsimp [m,p]; ring
  by_contra hfloor
  have hsmall : D.size < a^l := lt_of_not_ge hfloor
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.zero_pow hlpos] at hsmall
    exact (Nat.not_lt_zero _) hsmall
  have hprod : a*(k*m^2) ≤ q := by
    have hh := Nat.div_mul_le_self q (4*k*l^4*L^2)
    change a*(4*k*l^4*L^2) ≤ q at hh
    rwa [hden] at hh
  have hbase : a*m^2 ≤ q/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    calc
      a*m^2*k = a*(k*m^2) := by ring
      _ ≤ q := hprod
  have hmpos : 0 < m^2 := pow_pos (by omega) _
  have hkq : k ≤ q := by
    have h1 := Nat.mul_le_mul_left k (show 1 ≤ m^2 by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    omega
  have hcost : D.size*d.M^2 < d.W := by
    have hM : 0 < d.M^2 := by
      change 0 < (m^l)^2
      positivity
    calc
      D.size*d.M^2 < a^l*d.M^2 := Nat.mul_lt_mul_of_pos_right hsmall hM
      _ = (a*m^2)^l := by
        change a^l*(m^l)^2 = (a*m^2)^l
        rw [mul_pow a (m^2) l, ← pow_mul m l 2, ← pow_mul m 2 l,
          Nat.mul_comm l 2]
      _ ≤ _ := Nat.pow_le_pow_left hbase l
  have hq : q < 2^L := by
    dsimp [L]
    first | exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q | exact?
  have hq2 : 2 ≤ q := by
    have hh := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    have h1 := Nat.mul_le_mul_right (m^2) (show 1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    rw [← pow_two] at hh
    omega
  have hL2 : 2 ≤ L := by
    by_contra! hbad
    have he : L = 1 := by omega
    rw [he,pow_one] at hq
    omega
  have hlL : 3 ≤ L*l := by nlinarith
  have h8 : 8 ≤ 2^(L*l) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hlL
  have hW : d.W ≤ 2^(L*l) := by
    change (q/k)^l ≤ _
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.div_le_self q k).trans hq.le) l
  have hnegcost : 8*(D.size*d.M^2) < 2^p := by
    calc
      8*(D.size*d.M^2) < 8*d.W := Nat.mul_lt_mul_of_pos_left hcost (by decide)
      _ ≤ 2^(L*l)*2^(L*l) := Nat.mul_le_mul h8 hW
      _ = 2^p := by rw [← pow_add]; congr 1 <;> dsimp [p] <;> ring
  have hc : 0 < c := by
    have hh : 0 < l*(l-1) := Nat.mul_pos hlpos (by omega)
    omega
  have hr : Params.Regular d := ⟨hk,hkq,hl,hp2,hc,hcl⟩
  exact incompatible d hr D hm S hS hp hn hcost hnegcost

end K476

theorem K476_final :
∀ (q k l c : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ l → l * (l - 1) ≤ c →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ x : Fin (q * (q - 1) / 2) → Bool,
    (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
    D.eval (List.ofFn x) = true) →
  (∃ S : Finset (Fin q → Fin c), 8 * S.card ≤ 3 * c ^ q ∧
    ∀ χ : Fin q → Fin c, χ ∉ S → ∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
      D.eval (List.ofFn x) = false) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ D.size := by
  intro q k l c D hl hcl hm hp hn
  obtain ⟨S,hS,hr⟩ := hn
  apply K476.floorBound q k l c D hl hcl hm S hS
  · intro K hK
    apply hp
    refine ⟨K,K476.mem_pool.mp hK,?_⟩
    intro i hi j hj hij
    exact K476.positiveEdge K i j hi hj hij
  · intro χ hχ
    apply hr χ hχ
    intro i j hij
    exact K476.negativeEdge χ i j hij

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

/-- wire renaming at stage `j` (after `j` gates of the old circuit). -/
def rho (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) (j i : ℕ) : ℕ :=
  if i < nM then
    (match σ i with
     | some p => p
     | none => if cst i = true then nD else nD + 1 + j)
  else if i < nM + j then nD + 1 + (i - nM) else nD + 1 + j

def tr (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) (gs : List Gate) : List Gate :=
  gs.foldl (fun acc g => acc ++ [⟨g.op, g.inputs.map (rho nM nD σ cst (acc.length - 1))⟩])
    [⟨GateOp.and, []⟩]

theorem tr_concat (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) (gs : List Gate) (g : Gate) :
    tr nM nD σ cst (gs ++ [g]) = tr nM nD σ cst gs ++
      [⟨g.op, g.inputs.map (rho nM nD σ cst ((tr nM nD σ cst gs).length - 1))⟩] := by
  simp [tr, List.foldl_append]

theorem tr_length (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) (gs : List Gate) :
    (tr nM nD σ cst gs).length = gs.length + 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp [tr]
  | append_singleton gs g ih => rw [tr_concat]; simp [ih]

theorem tr_mono (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ tr nM nD σ cst gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro g hg
    simp only [tr, List.foldl_nil, List.mem_singleton] at hg
    subst hg
    exact ⟨Set.mem_insert _ _, by simp⟩
  | append_singleton gs g0 ih =>
    intro g hg
    rw [tr_concat] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ih (fun g' hg' => h g' (List.mem_append_left _ hg')) g hg
    · rw [List.mem_singleton] at hg; subst hg
      have := h g0 (List.mem_append_right _ (List.mem_singleton_self _))
      exact ⟨this.1, by simpa using this.2⟩

theorem tr_inv (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) (x y : List Bool)
    (hy : y.length = nD) (hx : x.length = nM)
    (hσ : ∀ i p, i < nM → σ i = some p → p < nD ∧ x.getD i false = y.getD p false)
    (hc : ∀ i, i < nM → σ i = none → x.getD i false = cst i) (gs : List Gate) :
    ∀ i, (W (tr nM nD σ cst gs) y).getD (rho nM nD σ cst gs.length i) false = (W gs x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    have hW : W (tr nM nD σ cst []) y = y ++ [true] := by simp [tr, W, GateOp.eval]
    rw [hW]
    simp only [rho, W, List.foldl_nil, List.length_nil, Nat.add_zero]
    by_cases hi : i < nM
    · rw [if_pos hi]
      cases hs : σ i with
      | some p =>
        obtain ⟨hp, he⟩ := hσ i p hi hs
        simp only
        rw [he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      | none =>
        simp only
        rw [hc i hi hs]
        by_cases hci : cst i = true
        · rw [if_pos hci, hci, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          simp [hy]
        · rw [if_neg hci]
          have : cst i = false := by simpa using hci
          rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          rfl
    · rw [if_neg hi, if_neg hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  | append_singleton gs g ih =>
    intro i
    have hl := tr_length nM nD σ cst gs
    have hWl := W_length (tr nM nD σ cst gs) y
    have hWx := W_length gs x
    rw [tr_concat, W_concat, W_concat, hl]
    simp only [Nat.add_sub_cancel, List.map_map, List.length_append, List.length_singleton]
    have hv : (g.inputs.map ((fun i => (W (tr nM nD σ cst gs) y).getD i false) ∘ rho nM nD σ cst gs.length))
        = g.inputs.map (fun i => (W gs x).getD i false) := by
      apply List.map_congr_left
      intro a _
      exact ih a
    rw [hv]
    set v := g.op.eval (g.inputs.map fun i => (W gs x).getD i false) with hvdef
    by_cases hi : i < nM
    · have key : rho nM nD σ cst (gs.length + 1) i = rho nM nD σ cst gs.length i ∨
          (rho nM nD σ cst (gs.length + 1) i = nD + 1 + (gs.length + 1) ∧
           rho nM nD σ cst gs.length i = nD + 1 + gs.length) := by
        simp only [rho, if_pos hi]
        cases hs : σ i with
        | some p => left; rfl
        | none =>
          simp only
          by_cases hci : cst i = true
          · left; rw [if_pos hci, if_pos hci]
          · right; rw [if_neg hci, if_neg hci]; exact ⟨rfl, rfl⟩
      have hlt : rho nM nD σ cst gs.length i < nD + 1 + gs.length ∨
          rho nM nD σ cst gs.length i = nD + 1 + gs.length := by
        simp only [rho, if_pos hi]
        cases hs : σ i with
        | some p => left; have := (hσ i p hi hs).1; simp only; omega
        | none =>
          simp only
          by_cases hci : cst i = true
          · left; rw [if_pos hci]; omega
          · right; rw [if_neg hci]
      have hxi : (W gs x ++ [v]).getD i false = (W gs x).getD i false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      rw [hxi, ← ih i]
      rcases key with k | ⟨k1, k2⟩
      · rcases hlt with h1 | h1
        · rw [k, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · exfalso
          -- the index equals the next wire only in the constant-false case, where it moves
          simp only [rho, if_pos hi] at k h1
          cases hs : σ i with
          | some p => rw [hs] at h1; have := (hσ i p hi hs).1; simp only at h1; omega
          | none =>
            rw [hs] at k h1
            simp only at k h1
            by_cases hci : cst i = true
            · rw [if_pos hci] at h1; omega
            · rw [if_neg hci, if_neg hci] at k; omega
      · rw [k1, k2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    · by_cases hi2 : i < nM + gs.length
      · have e1 : rho nM nD σ cst (gs.length + 1) i = nD + 1 + (i - nM) := by
          simp only [rho, if_neg hi]; rw [if_pos (by omega)]
        have e2 : rho nM nD σ cst gs.length i = nD + 1 + (i - nM) := by
          simp only [rho, if_neg hi]; rw [if_pos hi2]
        have := ih i
        rw [e2] at this
        rw [e1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, this, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      · by_cases hi3 : i = nM + gs.length
        · have e1 : rho nM nD σ cst (gs.length + 1) i = nD + 1 + gs.length := by
            simp only [rho, if_neg hi]; rw [if_pos (by omega)]; omega
          rw [e1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          have a1 : nD + 1 + gs.length - (W (tr nM nD σ cst gs) y).length = 0 := by omega
          have a2 : i - (W gs x).length = 0 := by omega
          rw [a1, a2]
        · have e1 : rho nM nD σ cst (gs.length + 1) i = nD + 1 + (gs.length + 1) := by
            simp only [rho, if_neg hi]; rw [if_neg (by omega)]
          rw [e1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]

/-- Substitution: fixing some inputs to constants and renaming the others costs one gate. -/
theorem subst (M : Circuit) (hM : Monotone2 M) (nM nD : ℕ) (σ : ℕ → Option ℕ) (cst : ℕ → Bool) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ M.size + 1 ∧
      ∀ x y : List Bool, y.length = nD → x.length = nM →
        (∀ i p, i < nM → σ i = some p → p < nD ∧ x.getD i false = y.getD p false) →
        (∀ i, i < nM → σ i = none → x.getD i false = cst i) → D.eval y = M.eval x := by
  refine ⟨⟨tr nM nD σ cst M.gates, rho nM nD σ cst M.gates.length M.output⟩,
    tr_mono nM nD σ cst M.gates hM, by simp [Circuit.size, tr_length], ?_⟩
  intro x y hy hx hσ hc
  exact tr_inv nM nD σ cst x y hy hx hσ hc M.gates M.output

/-! ### arithmetic: the clique share is below one eighth -/

theorem bern (d : ℕ) : ∀ n : ℕ, d ^ (n + 1) + (n + 1) * d ^ n ≤ (d + 1) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (d + 1) ^ (n + 2) = (d + 1) * (d + 1) ^ (n + 1) := by ring
    have h2 : (d + 1) * (d ^ (n + 1) + (n + 1) * d ^ n) ≤ (d + 1) * (d + 1) ^ (n + 1) :=
      Nat.mul_le_mul_left _ ih
    have h3 : d ^ (n + 1 + 1) + (n + 1 + 1) * d ^ (n + 1) ≤ (d + 1) * (d ^ (n + 1) + (n + 1) * d ^ n) := by
      have : (d + 1) * (d ^ (n + 1) + (n + 1) * d ^ n)
          = d ^ (n + 1 + 1) + (n + 1 + 1) * d ^ (n + 1) + (n + 1) * d ^ n := by ring
      omega
    calc d ^ (n + 1 + 1) + (n + 1 + 1) * d ^ (n + 1) ≤ _ := h3
      _ ≤ _ := h2
      _ = _ := h1.symm

theorem two_pred_pow (c : ℕ) (hc : 1 ≤ c) : 2 * (c - 1) ^ c ≤ c ^ c := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := bern d d
  have h2 : d ^ (d + 1) ≤ (d + 1) * d ^ d := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d ^ d)]
  omega

theorem share (q q' k c : ℕ) (hc : 1 ≤ c)
    (h : 2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1)) :
    8 * (q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2)) < c ^ (k * (k - 1) / 2) := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h
    omega
  set Lg := Nat.log 2 (q * q') with hLg
  set E := k * (Lg + 1) + 3 with hE
  set P := k * (k - 1) / 2 with hP
  have h1 : c * E ≤ P := by
    rw [hP, Nat.le_div_iff_mul_le (by norm_num)]
    calc c * E * 2 = 2 * c * E := by ring
      _ ≤ _ := h
  have h2 : q.choose k * q' ^ k ≤ (q * q') ^ k := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_pow q k)
  have h3 : (q * q') ^ k < 2 ^ (k * (Lg + 1)) := by
    have : q * q' < 2 ^ (Lg + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    calc (q * q') ^ k < (2 ^ (Lg + 1)) ^ k := Nat.pow_lt_pow_left this hk
      _ = 2 ^ (k * (Lg + 1)) := by rw [← pow_mul, mul_comm]
  have h4 : 2 ^ E * (c - 1) ^ P ≤ c ^ P := by
    have e1 : P = c * E + (P - c * E) := by omega
    have a1 : 2 ^ E * (c - 1) ^ (c * E) ≤ c ^ (c * E) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (two_pred_pow c hc) E
    have a2 : (c - 1) ^ (P - c * E) ≤ c ^ (P - c * E) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    calc 2 ^ E * (c - 1) ^ P = 2 ^ E * (c - 1) ^ (c * E + (P - c * E)) := by rw [← e1]
      _ = (2 ^ E * (c - 1) ^ (c * E)) * (c - 1) ^ (P - c * E) := by rw [pow_add]; ring
      _ ≤ c ^ (c * E) * c ^ (P - c * E) := Nat.mul_le_mul a1 a2
      _ = c ^ P := by rw [← pow_add, ← e1]
  by_cases hz : (c - 1) ^ P = 0
  · rw [hz, Nat.mul_zero, Nat.mul_zero]; exact Nat.pow_pos (by omega)
  · have hpos : 0 < (c - 1) ^ P := Nat.pos_of_ne_zero hz
    have e2 : (2:ℕ) ^ E = 8 * 2 ^ (k * (Lg + 1)) := by rw [hE, pow_add]; ring
    calc 8 * (q.choose k * q' ^ k * (c - 1) ^ P) ≤ 8 * ((q * q') ^ k * (c - 1) ^ P) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ < 8 * (2 ^ (k * (Lg + 1)) * (c - 1) ^ P) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3 hpos) (by norm_num)
      _ = 2 ^ E * (c - 1) ^ P := by rw [e2]; ring
      _ ≤ c ^ P := h4

/-! ### path averaging -/

theorem rises (f : ℕ → ℕ) (L : ℕ) (hf : ∀ m, m < L → f m ≤ f (m + 1)) :
    ∀ n, n ≤ L → ((Finset.range n).filter (fun m => f m < f (m + 1))).card + f 0 ≤ f n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hr : f n < f (n + 1)
    · rw [if_pos hr, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg hr]
      have := hf n (by omega)
      omega

abbrev Om (L q c : ℕ) := Fin L → Fin q → Fin c

theorem averaging (L q c R K : ℕ) (r : ℕ → (Fin L → Fin q → Fin c) → ℕ)
    (E : (Fin L → Fin q → Fin c) → Bool) (hL : 1 ≤ L) (hc : 1 ≤ c)
    (hmono : ∀ m : ℕ, m < L → ∀ ω : Fin L → Fin q → Fin c, r m ω ≤ r (m + 1) ω)
    (hR : ∀ ω : Fin L → Fin q → Fin c, r L ω ≤ R)
    (hK : (Finset.univ.filter (fun ω : Fin L → Fin q → Fin c => E ω = true)).card ≤ K) :
    ∃ m : ℕ, m < L ∧ ∃ ω : Fin L → Fin q → Fin c,
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        r m (fun i : Fin L => if (i : ℕ) = m then χ else ω i) <
            r (m + 1) (fun i : Fin L => if (i : ℕ) = m then χ else ω i) ∨
          E (fun i : Fin L => if (i : ℕ) = m then χ else ω i) = true)).card * L * (c ^ q) ^ L ≤
        (R * (c ^ q) ^ L + L * K) * c ^ q := by
  classical
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hcard : Fintype.card (Om L q c) = (c ^ q) ^ L := by simp [Om]
  let bad : ℕ → (Om L q c) → Prop := fun m ω => r m ω < r (m + 1) ω ∨ E ω = true
  let B : ℕ → Finset (Om L q c) := fun m => Finset.univ.filter (bad m)
  -- step 1: total over the steps
  have s1 : ∑ m ∈ Finset.range L, (B m).card ≤ R * Fintype.card (Om L q c) + L * K := by
    have hB : ∀ m, (B m).card ≤ (Finset.univ.filter (fun ω : (Om L q c) => r m ω < r (m + 1) ω)).card +
        (Finset.univ.filter (fun ω : (Om L q c) => E ω = true)).card := by
      intro m
      have : B m = Finset.univ.filter (fun ω : (Om L q c) => r m ω < r (m + 1) ω) ∪
          Finset.univ.filter (fun ω : (Om L q c) => E ω = true) := by
        ext ω; simp [B, bad]
      rw [this]; exact Finset.card_union_le _ _
    have hsum : ∑ m ∈ Finset.range L, (Finset.univ.filter (fun ω : (Om L q c) => r m ω < r (m + 1) ω)).card
        ≤ R * Fintype.card (Om L q c) := by
      have e : ∑ m ∈ Finset.range L, (Finset.univ.filter (fun ω : (Om L q c) => r m ω < r (m + 1) ω)).card
          = ∑ ω : (Om L q c), ((Finset.range L).filter (fun m => r m ω < r (m + 1) ω)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      rw [e]
      calc ∑ ω : (Om L q c), ((Finset.range L).filter (fun m => r m ω < r (m + 1) ω)).card
          ≤ ∑ _ω : (Om L q c), R := by
            apply Finset.sum_le_sum
            intro ω _
            have := rises (fun m => r m ω) L (fun m hm => hmono m hm ω) L le_rfl
            have := hR ω
            omega
        _ = R * Fintype.card (Om L q c) := by simp [mul_comm]
    calc ∑ m ∈ Finset.range L, (B m).card
        ≤ ∑ m ∈ Finset.range L, ((Finset.univ.filter (fun ω : (Om L q c) => r m ω < r (m + 1) ω)).card +
            (Finset.univ.filter (fun ω : (Om L q c) => E ω = true)).card) := Finset.sum_le_sum (fun m _ => hB m)
      _ = ∑ m ∈ Finset.range L, (Finset.univ.filter (fun ω : (Om L q c) => r m ω < r (m + 1) ω)).card +
            L * (Finset.univ.filter (fun ω : (Om L q c) => E ω = true)).card := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ R * Fintype.card (Om L q c) + L * K := Nat.add_le_add hsum (Nat.mul_le_mul_left _ hK)
  -- step 2: a step with few bad points
  obtain ⟨m, hm, hmB⟩ : ∃ m ∈ Finset.range L, (B m).card * L ≤ R * Fintype.card (Om L q c) + L * K := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega))
    rw [← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc (∑ i ∈ Finset.range L, (B i).card) * L ≤ (R * Fintype.card (Om L q c) + L * K) * L :=
          Nat.mul_le_mul_right _ s1
      _ = L * (R * Fintype.card (Om L q c) + L * K) := by ring
  rw [Finset.mem_range] at hm
  refine ⟨m, hm, ?_⟩
  let upd : (Fin q → Fin c) → (Om L q c) → (Om L q c) := fun χ ω => fun i : Fin L => if (i : ℕ) = m then χ else ω i
  -- step 3: a point with few bad colourings of block m
  have s3 : ∑ ω : (Om L q c), (Finset.univ.filter (fun χ : Fin q → Fin c => bad m (upd χ ω))).card
      ≤ c ^ q * (B m).card := by
    let Pairs : Finset ((Om L q c) × (Fin q → Fin c)) := Finset.univ.filter (fun p => bad m (upd p.2 p.1))
    have e1 : ∑ ω : (Om L q c), (Finset.univ.filter (fun χ : Fin q → Fin c => bad m (upd χ ω))).card
        = Pairs.card := by
      simp only [Pairs, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    rw [e1]
    have e2 := Finset.card_eq_sum_card_fiberwise (s := Pairs) (t := B m)
      (f := fun p => upd p.2 p.1) (by
        intro p hp
        simp only [Pairs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact hp)
    rw [e2]
    calc ∑ b ∈ B m, (Pairs.filter (fun p => upd p.2 p.1 = b)).card ≤ ∑ _b ∈ B m, c ^ q := by
          apply Finset.sum_le_sum
          intro b _
          have : (Pairs.filter (fun p => upd p.2 p.1 = b)).card ≤ (Finset.univ : Finset (Fin q → Fin c)).card := by
            apply Finset.card_le_card_of_injOn (fun p => p.1 ⟨m, hm⟩) (fun _ _ => Finset.mem_univ _)
            intro p1 hp1 p2 hp2 h12
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp1 hp2
            have h1 := hp1.2
            have h2 := hp2.2
            have hχ : p1.2 = p2.2 := by
              have a1 := congrFun h1 ⟨m, hm⟩
              have a2 := congrFun h2 ⟨m, hm⟩
              simp only [upd, if_true] at a1 a2
              rw [a1, a2]
            have hω : p1.1 = p2.1 := by
              funext i
              by_cases hi : (i : ℕ) = m
              · have : i = ⟨m, hm⟩ := Fin.ext hi
                rw [this]; exact h12
              · have a1 := congrFun h1 i
                have a2 := congrFun h2 i
                simp only [upd, if_neg hi] at a1 a2
                rw [a1, a2]
            exact Prod.ext hω hχ
          simpa using this
      _ = c ^ q * (B m).card := by simp [mul_comm]
  obtain ⟨ω, -, hω⟩ : ∃ ω ∈ (Finset.univ : Finset (Om L q c)),
      (Finset.univ.filter (fun χ : Fin q → Fin c => bad m (upd χ ω))).card * Fintype.card (Om L q c) ≤ c ^ q * (B m).card := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    calc _ ≤ c ^ q * (B m).card * Fintype.card (Om L q c) := Nat.mul_le_mul_right _ s3
      _ = _ := by ring
  refine ⟨ω, ?_⟩
  rw [← hcard]
  calc (Finset.univ.filter (fun χ : Fin q → Fin c => bad m (upd χ ω))).card * L * Fintype.card (Om L q c)
      = (Finset.univ.filter (fun χ : Fin q → Fin c => bad m (upd χ ω))).card * Fintype.card (Om L q c) * L := by ring
    _ ≤ c ^ q * (B m).card * L := Nat.mul_le_mul_right _ hω
    _ = c ^ q * ((B m).card * L) := by ring
    _ ≤ c ^ q * (R * Fintype.card (Om L q c) + L * K) := Nat.mul_le_mul_left _ hmB
    _ = (R * Fintype.card (Om L q c) + L * K) * c ^ q := by ring

/-! ### colex pair codes -/

theorem tri_succ (b : ℕ) : (b + 1) * (b + 1 - 1) / 2 = b * (b - 1) / 2 + b := by
  cases b with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem code_lt {a b N : ℕ} (hab : a < b) (hb : b < N) : b * (b - 1) / 2 + a < N * (N - 1) / 2 := by
  have h1 := tri_succ b
  have h2 : (b + 1) * (b + 1 - 1) / 2 ≤ N * (N - 1) / 2 := tri_mono (by omega)
  omega

theorem code_inj {a b a' b' : ℕ} (hab : a < b) (hab' : a' < b')
    (h : b * (b - 1) / 2 + a = b' * (b' - 1) / 2 + a') : a = a' ∧ b = b' := by
  have key : b = b' := by
    rcases Nat.lt_trichotomy b b' with hlt | heq | hgt
    · have h1 := tri_succ b
      have h2 : (b + 1) * (b + 1 - 1) / 2 ≤ b' * (b' - 1) / 2 := tri_mono (by omega)
      omega
    · exact heq
    · have h1 := tri_succ b'
      have h2 : (b' + 1) * (b' + 1 - 1) / 2 ≤ b * (b - 1) / 2 := tri_mono (by omega)
      omega
  subst key
  exact ⟨by omega, rfl⟩

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (p : ℕ) (hp : p < n) :
    (List.ofFn x).getD p false = x ⟨p, hp⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hp]

/-! ### graphs on `q` columns of `q'` points, as colex bit vectors -/

section graphs

variable {q q' : ℕ}

/-- the number of the vertex `(column, point)`: `point + q' * column`. -/
def num (u : Fin q × Fin q') : ℕ := ((finProdFinEquiv u : Fin (q * q')) : ℕ)

theorem num_eq (u : Fin q × Fin q') : num u = (u.2 : ℕ) + q' * (u.1 : ℕ) := by
  simp [num, finProdFinEquiv]

theorem num_lt (u : Fin q × Fin q') : num u < q * q' := (finProdFinEquiv u).isLt

theorem num_inj {u v : Fin q × Fin q'} (h : num u = num v) : u = v :=
  finProdFinEquiv.injective (Fin.ext h)

theorem num_lt_of_col {u v : Fin q × Fin q'} (h : (u.1 : ℕ) < (v.1 : ℕ)) : num u < num v := by
  rw [num_eq, num_eq]
  have h1 : q' * ((u.1 : ℕ) + 1) ≤ q' * (v.1 : ℕ) := Nat.mul_le_mul_left _ h
  have h2 := u.2.isLt
  rw [Nat.mul_add] at h1
  omega

theorem col_lt_of_num {u v : Fin q × Fin q'} (h : num u < num v) (hne : u.1 ≠ v.1) :
    (u.1 : ℕ) < (v.1 : ℕ) := by
  by_contra hc
  have : (v.1 : ℕ) < (u.1 : ℕ) := by
    have : (u.1 : ℕ) ≠ (v.1 : ℕ) := fun e => hne (Fin.ext e)
    omega
  have := num_lt_of_col this
  omega

open Classical in
/-- the colex bit vector of a relation on the vertices (read on pairs in increasing number). -/
noncomputable def bits (A : Fin q × Fin q' → Fin q × Fin q' → Prop) :
    Fin (q * q' * (q * q' - 1) / 2) → Bool :=
  fun p => decide (∃ u v : Fin q × Fin q', num u < num v ∧
    num v * (num v - 1) / 2 + num u = (p : ℕ) ∧ A u v)

theorem bits_true {A : Fin q × Fin q' → Fin q × Fin q' → Prop} (p : Fin (q * q' * (q * q' - 1) / 2)) :
    bits A p = true ↔ ∃ u v : Fin q × Fin q', num u < num v ∧
      num v * (num v - 1) / 2 + num u = (p : ℕ) ∧ A u v := by
  simp [bits]

theorem bits_get {A : Fin q × Fin q' → Fin q × Fin q' → Prop} {u v : Fin q × Fin q'}
    (h : num u < num v) :
    (List.ofFn (bits A)).getD (num v * (num v - 1) / 2 + num u) false = true ↔ A u v := by
  rw [getD_ofFn _ _ (code_lt h (num_lt v)), bits_true]
  constructor
  · rintro ⟨u', v', h', hc, hA⟩
    obtain ⟨e1, e2⟩ := code_inj h' h hc
    rw [num_inj e1, num_inj e2] at hA
    exact hA
  · intro hA
    exact ⟨u, v, h, rfl, hA⟩

theorem bits_mono {A A' : Fin q × Fin q' → Fin q × Fin q' → Prop} (h : ∀ u v, A u v → A' u v)
    (p : Fin (q * q' * (q * q' - 1) / 2)) (hp : bits A p = true) : bits A' p = true := by
  rw [bits_true] at hp ⊢
  obtain ⟨u, v, h1, h2, h3⟩ := hp
  exact ⟨u, v, h1, h2, h u v h3⟩

/-- the clique predicate of the statement, on a list of bits. -/
def CliqueB (N k : ℕ) (x : List Bool) : Prop :=
  ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
    x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true

theorem num_symm (i : Fin (q * q')) : num (finProdFinEquiv.symm i) = (i : ℕ) := by
  show ((finProdFinEquiv (finProdFinEquiv.symm i) : Fin (q * q')) : ℕ) = (i : ℕ)
  rw [Equiv.apply_symm_apply]

theorem clique_mono {k : ℕ} {A A' : Fin q × Fin q' → Fin q × Fin q' → Prop}
    (h : ∀ u v, A u v → A' u v) (hc : CliqueB (q * q') k (List.ofFn (bits A))) :
    CliqueB (q * q') k (List.ofFn (bits A')) := by
  obtain ⟨K, hK, hKK⟩ := hc
  refine ⟨K, hK, fun i hi j hj hij => ?_⟩
  have := hKK i hi j hj hij
  rw [← num_symm i, ← num_symm j] at this ⊢
  have hlt : num (finProdFinEquiv.symm i) < num (finProdFinEquiv.symm j) := by
    rw [num_symm, num_symm]; exact hij
  rw [bits_get hlt] at this ⊢
  exact h _ _ this

/-- the point of line `t` on column `u.1` is `u`. -/
def on (t : Fin (q' * q')) (u : Fin q × Fin q') : Prop :=
  (u.2 : ℕ) = (((finProdFinEquiv.symm t).1 : ℕ) + ((finProdFinEquiv.symm t).2 : ℕ) * (u.1 : ℕ)) % q'

/-- joined by one of the first `m` lines, whose colouring separates the two columns. -/
def Adj {c : ℕ} (ω : Fin (q' * q') → Fin q → Fin c) (m : ℕ) (u v : Fin q × Fin q') : Prop :=
  ∃ t : Fin (q' * q'), (t : ℕ) < m ∧ on t u ∧ on t v ∧ ω t u.1 ≠ ω t v.1

theorem adj_mono {c : ℕ} (ω : Fin (q' * q') → Fin q → Fin c) {m m' : ℕ} (h : m ≤ m')
    (u v : Fin q × Fin q') (ha : Adj ω m u v) : Adj ω m' u v := by
  obtain ⟨t, h1, h2⟩ := ha
  exact ⟨t, by omega, h2⟩

theorem adj_symm {c : ℕ} (ω : Fin (q' * q') → Fin q → Fin c) {m : ℕ}
    (u v : Fin q × Fin q') (ha : Adj ω m u v) : Adj ω m v u := by
  obtain ⟨t, h1, h2, h3, h4⟩ := ha
  exact ⟨t, h1, h3, h2, fun e => h4 e.symm⟩

/-- a clique of the full line graph is a clique in the form of the product count. -/
theorem clique_lines {c k : ℕ} (ω : Fin (q' * q') → Fin q → Fin c)
    (hc : CliqueB (q * q') k (List.ofFn (bits (Adj ω (q' * q'))))) :
    ∃ K : Finset (Fin q × Fin q'), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      ∃ ab : Fin q' × Fin q',
        (u.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (u.1 : ℕ)) % q' ∧
        (v.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (v.1 : ℕ)) % q' ∧
        (fun ab : Fin q' × Fin q' => ω (finProdFinEquiv ab)) ab u.1 ≠
          (fun ab : Fin q' × Fin q' => ω (finProdFinEquiv ab)) ab v.1 := by
  obtain ⟨K, hK, hKK⟩ := hc
  refine ⟨K.map finProdFinEquiv.symm.toEmbedding, by rw [Finset.card_map]; exact hK, ?_⟩
  intro u hu v hv huv
  rw [Finset.mem_map] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hij : i ≠ j := fun e => huv (by rw [e])
  have key : ∀ i j : Fin (q * q'), i ∈ K → j ∈ K → (i : ℕ) < (j : ℕ) →
      Adj ω (q' * q') (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by
    intro i j hi hj hlt
    have := hKK i hi j hj hlt
    rw [← num_symm i, ← num_symm j] at this
    have hlt' : num (finProdFinEquiv.symm i) < num (finProdFinEquiv.symm j) := by
      rw [num_symm, num_symm]; exact hlt
    exact (bits_get hlt').mp this
  have hadj : Adj ω (q' * q') (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by
    rcases Nat.lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · exact key i j hi hj h
    · exact absurd (Fin.ext h) hij
    · exact adj_symm ω _ _ (key j i hj hi h)
  obtain ⟨t, -, h2, h3, h4⟩ := hadj
  refine ⟨finProdFinEquiv.symm t, h2, h3, ?_⟩
  show ω (finProdFinEquiv (finProdFinEquiv.symm t)) _ ≠ ω (finProdFinEquiv (finProdFinEquiv.symm t)) _
  rw [Equiv.apply_symm_apply]
  exact h4

end graphs

/-! ### the main argument -/

theorem sep_count {q c : ℕ} (hc : 2 ≤ c) (S : Finset (Fin q → Fin c)) (hS : 8 * S.card ≤ 3 * c ^ q)
    (a b : Fin q) (hab : a ≠ b) : ∃ χ : Fin q → Fin c, χ ∉ S ∧ χ a ≠ χ b := by
  classical
  by_contra hcon
  have hall : ∀ χ : Fin q → Fin c, χ a ≠ χ b → χ ∈ S := by
    intro χ h
    by_contra hn
    exact hcon ⟨χ, hn, h⟩
  let z0 : Fin c := ⟨0, by omega⟩
  let z1 : Fin c := ⟨1, by omega⟩
  have hz : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  let f : (Fin q → Fin c) → (Fin q → Fin c) :=
    fun χ => Function.update χ a (if χ b = z0 then z1 else z0)
  have hf : ∀ χ, f χ a ≠ f χ b := by
    intro χ
    simp only [f, Function.update_self, Function.update_of_ne hab.symm]
    by_cases h : χ b = z0
    · rw [if_pos h, h]; exact hz.symm
    · rw [if_neg h]; exact fun e => h e.symm
  have hinj : ((Finset.univ.filter (fun χ : Fin q → Fin c => χ a = χ b)).card) ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro χ _
      exact hall _ (hf χ)
    · intro χ1 h1 χ2 h2 h12
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
      funext i
      by_cases hi : i = a
      · subst hi
        have e := congrFun h12 b
        simp only [f, Function.update_of_ne hab.symm] at e
        rw [h1, h2, e]
      · have e := congrFun h12 i
        simp only [f, Function.update_of_ne hi] at e
        exact e
  have hneq : ((Finset.univ.filter (fun χ : Fin q → Fin c => ¬ χ a = χ b)).card) ≤ S.card := by
    apply Finset.card_le_card
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    exact hall χ hχ
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q → Fin c)))
    (fun χ : Fin q → Fin c => χ a = χ b)
  have hcard : (Finset.univ : Finset (Fin q → Fin c)).card = c ^ q := by simp
  have hpos : 0 < c ^ q := Nat.pow_pos (by omega)
  omega

set_option maxHeartbeats 1600000 in
open Classical in
theorem main (q q' k l c g r d : ℕ) (v : Fin g → Fin r → (Fin d → ZMod 2)) (t : Fin g → (Fin d → ZMod 2))
    (lab : Fin g → Fin r → Fin (q * q' * (q * q' - 1) / 2)) (M : Circuit)
    (hp : Nat.Prime q') (hqq : q ≤ q') (hl : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (har : 2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1))
    (hrank : 4 * ∑ i : Fin g, Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (v i))) ≤ q' ^ 2)
    (hM : Monotone2 M)
    (hdec : ∀ (x : Fin (q * q' * (q * q' - 1) / 2) → Bool) (b : Fin g → Bool),
      (∀ i : Fin g, b i = true ↔ t i ∈ Submodule.span (ZMod 2) (Set.image (v i) {j : Fin r | x (lab i j) = true})) →
      (M.eval (List.ofFn x ++ List.ofFn b) = true ↔
        (∃ K : Finset (Fin (q * q')), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) :
    (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ M.size + 1 := by
  have hc2 : 2 ≤ c := by
    have : 2 * 1 ≤ l * (l - 1) := Nat.mul_le_mul hl (by omega)
    omega
  have hq'2 : 2 ≤ q' := hp.two_le
  have hLpos : 1 ≤ q' * q' := Nat.mul_pos (by omega) (by omega)
  -- spans, ranks, the clique event
  let sp : Fin g → (Fin (q * q' * (q * q' - 1) / 2) → Bool) → Submodule (ZMod 2) (Fin d → ZMod 2) :=
    fun i x => Submodule.span (ZMod 2) (Set.image (v i) {j : Fin r | x (lab i j) = true})
  have sp_mono : ∀ (i : Fin g) (x x' : Fin (q * q' * (q * q' - 1) / 2) → Bool),
      (∀ p, x p = true → x' p = true) → sp i x ≤ sp i x' := by
    intro i x x' h
    apply Submodule.span_mono
    apply Set.image_mono
    intro j hj
    exact h _ hj
  let X : ℕ → (Fin (q' * q') → Fin q → Fin c) → (Fin (q * q' * (q * q' - 1) / 2) → Bool) :=
    fun m ω => bits (Adj ω m)
  let rk : ℕ → (Fin (q' * q') → Fin q → Fin c) → ℕ :=
    fun m ω => ∑ i : Fin g, Module.finrank (ZMod 2) (sp i (X m ω))
  let Eb : (Fin (q' * q') → Fin q → Fin c) → Bool :=
    fun ω => decide (CliqueB (q * q') k (List.ofFn (X (q' * q') ω)))
  have X_mono : ∀ (m m' : ℕ) (ω : Fin (q' * q') → Fin q → Fin c), m ≤ m' →
      ∀ p, X m ω p = true → X m' ω p = true := by
    intro m m' ω h p hp
    exact bits_mono (adj_mono ω h) p hp
  have rk_mono : ∀ m : ℕ, m < q' * q' → ∀ ω : Fin (q' * q') → Fin q → Fin c, rk m ω ≤ rk (m + 1) ω := by
    intro m _ ω
    apply Finset.sum_le_sum
    intro i _
    exact Submodule.finrank_mono (sp_mono i _ _ (X_mono m (m + 1) ω (by omega)))
  have rk_top : ∀ ω : Fin (q' * q') → Fin q → Fin c, rk (q' * q') ω ≤
      ∑ i : Fin g, Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (v i))) := by
    intro ω
    apply Finset.sum_le_sum
    intro i _
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
  obtain ⟨m, hm, ω, hbad⟩ := averaging (q' * q') q c _ _ rk Eb hLpos (by omega) rk_mono rk_top le_rfl
  set R := ∑ i : Fin g, Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (v i))) with hR
  set Kc := (Finset.univ.filter (fun ω : Fin (q' * q') → Fin q → Fin c => Eb ω = true)).card with hKc
  let upd : (Fin q → Fin c) → (Fin (q' * q') → Fin q → Fin c) :=
    fun χ => fun i : Fin (q' * q') => if (i : ℕ) = m then χ else ω i
  set S := Finset.univ.filter (fun χ : Fin q → Fin c =>
    rk m (fun i : Fin (q' * q') => if (i : ℕ) = m then χ else ω i) <
        rk (m + 1) (fun i : Fin (q' * q') => if (i : ℕ) = m then χ else ω i) ∨
      Eb (fun i : Fin (q' * q') => if (i : ℕ) = m then χ else ω i) = true) with hSdef
  -- the bad set is small
  have hS8 : 8 * S.card ≤ 3 * c ^ q := by
    have h473 := K473_final q q' k c hq'2 (by rw [(Nat.prime_def_minFac.mp hp).2]; exact hqq) (by omega)
    have hsh := share q q' k c (by omega) har
    set P := k * (k - 1) / 2 with hP
    set T := (c ^ q) ^ (q' * q') with hT
    have hKle : Kc ≤ (Finset.univ.filter (fun ω : Fin q' × Fin q' → Fin q → Fin c =>
        ∃ K : Finset (Fin q × Fin q'), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
          ∃ ab : Fin q' × Fin q',
            (u.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (u.1 : ℕ)) % q' ∧
            (v.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (v.1 : ℕ)) % q' ∧
            ω ab u.1 ≠ ω ab v.1)).card := by
      apply Finset.card_le_card_of_injOn
        (fun (ω : Fin (q' * q') → Fin q → Fin c) => fun ab : Fin q' × Fin q' => ω (finProdFinEquiv ab))
      · intro ω hω
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
        have : CliqueB (q * q') k (List.ofFn (X (q' * q') ω)) := by simpa [Eb] using hω
        exact clique_lines ω this
      · intro ω1 _ ω2 _ h12
        funext t
        have : ω1 (finProdFinEquiv (finProdFinEquiv.symm t)) = ω2 (finProdFinEquiv (finProdFinEquiv.symm t)) :=
          congrFun h12 (finProdFinEquiv.symm t)
        rwa [Equiv.apply_symm_apply] at this
    have h1 : Kc * c ^ P ≤ q.choose k * q' ^ k * (c - 1) ^ P * T :=
      le_trans (Nat.mul_le_mul_right _ hKle) h473
    have hcP : 0 < c ^ P := Nat.pow_pos (by omega)
    have h2 : 8 * Kc ≤ T := by
      apply Nat.le_of_mul_le_mul_right _ hcP
      calc 8 * Kc * c ^ P = 8 * (Kc * c ^ P) := by ring
        _ ≤ 8 * (q.choose k * q' ^ k * (c - 1) ^ P * T) := Nat.mul_le_mul_left _ h1
        _ = 8 * (q.choose k * q' ^ k * (c - 1) ^ P) * T := by ring
        _ ≤ c ^ P * T := Nat.mul_le_mul_right _ (le_of_lt hsh)
        _ = T * c ^ P := by ring
    have h4R : 4 * R ≤ q' * q' := by rw [← sq]; exact hrank
    have hTpos : 0 < T := Nat.pow_pos (Nat.pow_pos (by omega))
    have hLT : 0 < q' * q' * T := Nat.mul_pos hLpos hTpos
    apply Nat.le_of_mul_le_mul_right _ hLT
    have e1 : 8 * (R * T) ≤ 2 * (q' * q' * T) := by
      calc 8 * (R * T) = 2 * (4 * R * T) := by ring
        _ ≤ 2 * (q' * q' * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4R)
    have e2 : 8 * (q' * q' * Kc) ≤ q' * q' * T := by
      calc 8 * (q' * q' * Kc) = q' * q' * (8 * Kc) := by ring
        _ ≤ q' * q' * T := Nat.mul_le_mul_left _ h2
    calc 8 * S.card * (q' * q' * T) = 8 * (S.card * (q' * q') * T) := by ring
      _ ≤ 8 * ((R * T + q' * q' * Kc) * c ^ q) := Nat.mul_le_mul_left _ hbad
      _ = (8 * (R * T) + 8 * (q' * q' * Kc)) * c ^ q := by ring
      _ ≤ (2 * (q' * q' * T) + q' * q' * T) * c ^ q := Nat.mul_le_mul_right _ (Nat.add_le_add e1 e2)
      _ = 3 * c ^ q * (q' * q' * T) := by ring
  -- good colourings: the rank stays and the full graph has no clique
  have X_upd : ∀ χ : Fin q → Fin c, X m (upd χ) = X m ω := by
    intro χ
    funext p
    have : ∀ u v, Adj (upd χ) m u v ↔ Adj ω m u v := by
      intro u v
      constructor
      · rintro ⟨t', h1, h2, h3, h4⟩
        refine ⟨t', h1, h2, h3, ?_⟩
        simp only [upd, if_neg (Nat.ne_of_lt h1)] at h4
        exact h4
      · rintro ⟨t', h1, h2, h3, h4⟩
        refine ⟨t', h1, h2, h3, ?_⟩
        simp only [upd, if_neg (Nat.ne_of_lt h1)]
        exact h4
    have e : (X m (upd χ) p = true) ↔ (X m ω p = true) :=
      ⟨bits_mono (fun u v => (this u v).mp) p, bits_mono (fun u v => (this u v).mpr) p⟩
    exact Bool.eq_iff_iff.mpr e
  have good_span : ∀ χ : Fin q → Fin c, χ ∉ S → ∀ i : Fin g, sp i (X (m + 1) (upd χ)) = sp i (X m ω) := by
    intro χ hχ i
    have hno : ¬ (rk m (upd χ) < rk (m + 1) (upd χ)) := by
      intro h
      exact hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have heq : rk m (upd χ) = rk (m + 1) (upd χ) := le_antisymm (rk_mono m hm _) (not_lt.mp hno)
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin g)),
        Module.finrank (ZMod 2) (sp i (X m (upd χ))) ≤ Module.finrank (ZMod 2) (sp i (X (m + 1) (upd χ))) :=
      fun i _ => Submodule.finrank_mono (sp_mono i _ _ (X_mono m (m + 1) _ (by omega)))
    have := (Finset.sum_eq_sum_iff_of_le hterm).mp heq i (Finset.mem_univ _)
    have h2 := Submodule.eq_of_le_of_finrank_eq (sp_mono i _ _ (X_mono m (m + 1) (upd χ) (by omega))) this
    rw [← h2, X_upd]
  have good_noclique : ∀ χ : Fin q → Fin c, χ ∉ S →
      ¬ CliqueB (q * q') k (List.ofFn (X (m + 1) (upd χ))) := by
    intro χ hχ hcl
    have h1 : CliqueB (q * q') k (List.ofFn (X (q' * q') (upd χ))) :=
      clique_mono (adj_mono (upd χ) (by omega)) hcl
    exact hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simpa [Eb] using h1)⟩)
  -- the line of step m
  let mm : Fin (q' * q') := ⟨m, hm⟩
  let Pt : Fin q → Fin q × Fin q' := fun a =>
    (a, ⟨(((finProdFinEquiv.symm mm).1 : ℕ) + ((finProdFinEquiv.symm mm).2 : ℕ) * (a : ℕ)) % q',
      Nat.mod_lt _ (by omega)⟩)
  have on_Pt : ∀ a : Fin q, on mm (Pt a) := fun a => rfl
  have on_eq : ∀ u : Fin q × Fin q', on mm u → u = Pt u.1 := by
    intro u hu
    exact Prod.ext rfl (Fin.ext hu)
  let Yrel : List Bool → Fin q × Fin q' → Fin q × Fin q' → Prop := fun y u w =>
    on mm u ∧ on mm w ∧ (u.1 : ℕ) < (w.1 : ℕ) ∧
      y.getD ((w.1 : ℕ) * ((w.1 : ℕ) - 1) / 2 + (u.1 : ℕ)) false = true
  let xy : List Bool → (Fin (q * q' * (q * q' - 1) / 2) → Bool) := fun y =>
    bits (fun u w => Adj ω m u w ∨ Yrel y u w)
  have xy_ge : ∀ (y : List Bool) p, X m ω p = true → xy y p = true := by
    intro y p hp
    exact bits_mono (fun u w h => Or.inl h) p hp
  -- every pair of the line is an edge under some good colouring, so the spans never move
  have xy_span : ∀ (y : List Bool) (i : Fin g), sp i (xy y) = sp i (X m ω) := by
    intro y i
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hj' : xy y (lab i j) = true := hj
      rw [bits_true] at hj'
      obtain ⟨u, w, h1, h2, h3 | h3⟩ := hj'
      · apply Submodule.subset_span
        refine ⟨j, ?_, rfl⟩
        show X m ω (lab i j) = true
        rw [bits_true]
        exact ⟨u, w, h1, h2, h3⟩
      · obtain ⟨o1, o2, hlt, -⟩ := h3
        obtain ⟨χ, hχ, hsep⟩ := sep_count hc2 S hS8 u.1 w.1 (fun e => by rw [e] at hlt; omega)
        rw [← good_span χ hχ i]
        apply Submodule.subset_span
        refine ⟨j, ?_, rfl⟩
        show X (m + 1) (upd χ) (lab i j) = true
        rw [bits_true]
        refine ⟨u, w, h1, h2, mm, Nat.lt_succ_self m, o1, o2, ?_⟩
        simp only [upd, mm, if_true]
        exact hsep
    · exact sp_mono i _ _ (xy_ge y)
  let b0 : Fin g → Bool := fun i => decide (t i ∈ sp i (X m ω))
  -- the restricted circuit
  let cond : ℕ → Fin q × Fin q → Prop := fun p ab =>
    (ab.1 : ℕ) < (ab.2 : ℕ) ∧ num (Pt ab.2) * (num (Pt ab.2) - 1) / 2 + num (Pt ab.1) = p ∧
      ∀ hp : p < q * q' * (q * q' - 1) / 2, X m ω ⟨p, hp⟩ = false
  let σ : ℕ → Option ℕ := fun p =>
    if h : ∃ ab : Fin q × Fin q, cond p ab then
      some ((h.choose.2 : ℕ) * ((h.choose.2 : ℕ) - 1) / 2 + (h.choose.1 : ℕ))
    else none
  let cst : ℕ → Bool := fun p =>
    if hp : p < q * q' * (q * q' - 1) / 2 then X m ω ⟨p, hp⟩ else (List.ofFn b0).getD (p - (q * q' * (q * q' - 1) / 2)) false
  obtain ⟨D, hDm, hDs, hD⟩ := subst M hM (q * q' * (q * q' - 1) / 2 + g) (q * (q - 1) / 2) σ cst
  have hDeval : ∀ y : Fin (q * (q - 1) / 2) → Bool,
      D.eval (List.ofFn y) = M.eval (List.ofFn (xy (List.ofFn y)) ++ List.ofFn b0) := by
    intro y
    apply hD _ _ (by simp) (by simp)
    · intro i p hi hσ
      simp only [σ] at hσ
      split_ifs at hσ with h
      have hch := h.choose_spec
      set ab := h.choose with hab
      obtain ⟨c1, c2, c3⟩ := hch
      have hp : p = (ab.2 : ℕ) * ((ab.2 : ℕ) - 1) / 2 + (ab.1 : ℕ) := (Option.some.inj hσ).symm
      have hnum : num (Pt ab.1) < num (Pt ab.2) := num_lt_of_col c1
      have hin : i < q * q' * (q * q' - 1) / 2 := by rw [← c2]; exact code_lt hnum (num_lt _)
      refine ⟨by rw [hp]; exact code_lt c1 ab.2.isLt, ?_⟩
      rw [List.getD_append _ _ _ _ (by simpa using hin), getD_ofFn _ _ hin]
      have hX := c3 hin
      apply Bool.eq_iff_iff.mpr
      rw [bits_true]
      constructor
      · rintro ⟨u, w, h1, h2, h3⟩
        have h2' : num w * (num w - 1) / 2 + num u =
            num (Pt ab.2) * (num (Pt ab.2) - 1) / 2 + num (Pt ab.1) := h2.trans c2.symm
        obtain ⟨e1, e2⟩ := code_inj h1 hnum h2'
        have eu := num_inj e1
        have ew := num_inj e2
        rcases h3 with h3 | h3
        · exfalso
          have : X m ω ⟨i, hin⟩ = true := by
            rw [bits_true]
            exact ⟨u, w, h1, by rw [e1, e2]; exact c2, h3⟩
          rw [hX] at this
          exact Bool.false_ne_true this
        · obtain ⟨-, -, -, h4⟩ := h3
          rw [eu, ew] at h4
          rw [hp]
          exact h4
      · intro hy
        rw [hp] at hy
        exact ⟨Pt ab.1, Pt ab.2, hnum, c2, Or.inr ⟨on_Pt _, on_Pt _, c1, hy⟩⟩
    · intro i hi hσ
      simp only [σ] at hσ
      split_ifs at hσ with h
      by_cases hin : i < q * q' * (q * q' - 1) / 2
      · rw [List.getD_append _ _ _ _ (by simpa using hin), getD_ofFn _ _ hin]
        simp only [cst, dif_pos hin]
        cases hX : X m ω ⟨i, hin⟩ with
        | true => exact xy_ge _ _ hX
        | false =>
          apply Bool.eq_false_iff.mpr
          intro hxy
          rw [bits_true] at hxy
          obtain ⟨u, w, h1, h2, h3 | h3⟩ := hxy
          · have : X m ω ⟨i, hin⟩ = true := by
              rw [bits_true]
              exact ⟨u, w, h1, h2, h3⟩
            rw [hX] at this
            exact Bool.false_ne_true this
          · obtain ⟨o1, o2, hlt, -⟩ := h3
            apply h
            refine ⟨(u.1, w.1), hlt, ?_, fun _ => hX⟩
            show num (Pt w.1) * (num (Pt w.1) - 1) / 2 + num (Pt u.1) = i
            rw [← on_eq u o1, ← on_eq w o2]
            exact h2
      · simp only [cst, dif_neg hin]
        rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_lt hin)]
        simp
  have hb0 : ∀ (x : Fin (q * q' * (q * q' - 1) / 2) → Bool), (∀ i, sp i x = sp i (X m ω)) →
      ∀ i : Fin g, b0 i = true ↔ t i ∈ Submodule.span (ZMod 2) (Set.image (v i) {j : Fin r | x (lab i j) = true}) := by
    intro x hx i
    have := hx i
    simp only [b0, decide_eq_true_eq]
    rw [← this]
  have h476 := K476_final q k l c D hl hlc hDm ?_ ?_
  · exact le_trans h476 hDs
  · -- accepts every graph with a clique
    intro y ⟨K, hK, hKK⟩
    rw [hDeval y]
    apply (hdec (xy (List.ofFn y)) b0 (hb0 _ (xy_span _))).mpr
    have hinj : Function.Injective (fun a : Fin q => (finProdFinEquiv (Pt a) : Fin (q * q'))) := by
      intro a b hab
      have := finProdFinEquiv.injective hab
      exact congrArg Prod.fst this
    refine ⟨K.map ⟨_, hinj⟩, by rw [Finset.card_map]; exact hK, ?_⟩
    intro i hi j hj hij
    rw [Finset.mem_map] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    have hlt : num (Pt a) < num (Pt b) := hij
    have hne : (Pt a).1 ≠ (Pt b).1 := by
      intro e
      have : Pt a = Pt b := by
        have e' : a = b := e
        rw [e']
      rw [this] at hlt
      omega
    have hab : (a : ℕ) < (b : ℕ) := col_lt_of_num hlt hne
    show (List.ofFn (xy (List.ofFn y))).getD (num (Pt b) * (num (Pt b) - 1) / 2 + num (Pt a)) false = true
    rw [bits_get hlt]
    exact Or.inr ⟨on_Pt a, on_Pt b, hab, hKK a ha b hb hab⟩
  · -- rejects the complete multipartite graph of every good colouring
    refine ⟨S, hS8, ?_⟩
    intro χ hχ y hy
    rw [hDeval y]
    have hxy : xy (List.ofFn y) = X (m + 1) (upd χ) := by
      funext p
      apply Bool.eq_iff_iff.mpr
      rw [bits_true, bits_true]
      constructor
      · rintro ⟨u, w, h1, h2, h3 | h3⟩
        · refine ⟨u, w, h1, h2, ?_⟩
          obtain ⟨t', a1, a2, a3, a4⟩ := h3
          refine ⟨t', by omega, a2, a3, ?_⟩
          simp only [upd, if_neg (Nat.ne_of_lt a1)]
          exact a4
        · obtain ⟨o1, o2, hlt, hyb⟩ := h3
          refine ⟨u, w, h1, h2, mm, Nat.lt_succ_self m, o1, o2, ?_⟩
          simp only [upd, mm, if_true]
          rw [hy u.1 w.1 hlt] at hyb
          simpa using hyb
      · rintro ⟨u, w, h1, h2, t', a1, a2, a3, a4⟩
        refine ⟨u, w, h1, h2, ?_⟩
        by_cases ht : (t' : ℕ) = m
        · right
          have et : t' = mm := Fin.ext ht
          subst et
          simp only [upd, mm, if_true] at a4
          have hlt : (u.1 : ℕ) < (w.1 : ℕ) := col_lt_of_num h1 (fun e => a4 (by rw [e]))
          refine ⟨a2, a3, hlt, ?_⟩
          rw [hy u.1 w.1 hlt]
          simpa using a4
        · left
          simp only [upd, if_neg ht] at a4
          exact ⟨t', by omega, a2, a3, a4⟩
    rw [hxy]
    have hiff := hdec (X (m + 1) (upd χ)) b0 (hb0 _ (good_span χ hχ))
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact good_noclique χ hχ (hiff.mp htrue)

end PEqualNP.Outside.L_clb_496_aux

theorem PEqualNP.Outside.L_clb_496 : ∀ (q q' k l c g r d : ℕ) (v : Fin g → Fin r → (Fin d → ZMod 2)) (t : Fin g → (Fin d → ZMod 2))
  (lab : Fin g → Fin r → Fin (q * q' * (q * q' - 1) / 2)) (M : PEqualNP.CircuitLowerBounds.Circuit),
  Nat.Prime q' → q ≤ q' → 2 ≤ l → l * (l - 1) ≤ c →
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
  4 * ∑ i : Fin g, Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (v i))) ≤ q' ^ 2 →
  PEqualNP.MetaComplexity.Monotone2 M →
  (∀ (x : Fin (q * q' * (q * q' - 1) / 2) → Bool) (b : Fin g → Bool),
    (∀ i : Fin g, b i = true ↔ t i ∈ Submodule.span (ZMod 2) (Set.image (v i) {j : Fin r | x (lab i j) = true})) →
    (M.eval (List.ofFn x ++ List.ofFn b) = true ↔
      (∃ K : Finset (Fin (q * q')), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ M.size + 1 := fun q q' k l c g r d v t lab M hp hqq hl hlc har hrank hM hdec =>
  PEqualNP.Outside.L_clb_496_aux.main q q' k l c g r d v t lab M hp hqq hl hlc har hrank hM hdec
