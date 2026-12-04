import Mathlib
import PEqualNP.Defs
/-
SPDX-License-Identifier: Apache-2.0
One-NOT live-trace search engine adapted verbatim from odinfree's PEqualNP/Outside/V_meta_124723__k14.lean,
itself adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645, Demi Plessas),
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044, Junko Tambo) and
PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075, Uwe Schwarz), all Apache-2.0.
The table data below (claim chain, case splits, chunking, witness) was generated independently for this table.
-/
namespace PEqualNP.Outside.L_meta_135992
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j0:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j0 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j0 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j0 k (nu - 1) (insert z av))
def k7:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k7 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k7 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k7 u (un - 1) (insert z av0) av)
def Ag (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o6 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ag bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i0:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o6 bop uop false s z s'/\i0 nu zs s') \/
   (0 < nu/\o6 bop uop true s z s'/\i0 (nu - 1) zs s')
variable {bop uop goal}
theorem x9 {k e nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k e av) (f:e ≤ nu2) :
  j0 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem H8 {k n e nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k e av)
  (i:k ≤ n) (f:e ≤ nu2):j0 bop uop goal n nu2 av:=by
 have h1:j0 bop uop goal k nu2 av:=x9 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem A3 {k nu:ℕ} {f av2:Finset α} (h:j0 bop uop goal k nu f) (e:f ⊆ av2) :
  j0 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem M6 {u un:ℕ} {e j av2:Finset α}
  (h:k7 bop uop u un e j) (f:av2 ⊆ j):k7 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem Y0 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k7 bop uop u un av0 av) (hb:j0 bop uop goal m mn av) :
  j0 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using x9 (A3 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem W6 {u un:ℕ} {e av:Finset α} (h:k7 bop uop u un e av) :
 k7 bop uop (u+1) un e av:=Or.inl h
theorem W8 {u un:ℕ} {e av:Finset α} (h:k7 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  k7 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem W9 {u un:ℕ} {e av:Finset α} (h:k7 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k7 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem W4 {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:k7 bop uop u un j s) (hs:o6 bop uop h s z s') :
  k7 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using M6 (W8 hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using M6 (W9 hr ha hz) (Finset.insert_subset_insert z f)
theorem W5 {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i0 bop uop goal e zs s) (j:e ≤ nu2) :
  i0 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem X7 {k nu:ℕ} {av:Finset α} (h:j0 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,i0 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,l⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le e,s,hs,l⟩
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,l⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       Or.inl ⟨⟨{a,b},rest,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase i] using l
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,W5 l (by omega)⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       Or.inr ⟨m,⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase i] using l
theorem W1 {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) :
  j0 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,A3 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,A3 hb f⟩)
theorem m1 {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) :
  s.card ≤ zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,i⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,i⟩⟩
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Ke (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),f a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Kf (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i0 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem N2 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m1 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m1 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def D5 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Ag bop uop e A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l5:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (D5 bop uop false ls s z s'/\l5 nu z zs s') \/
   (0 < nu/\D5 bop uop true ls s z s'/\l5 (nu - 1) z zs s')
variable {bop uop goal}
theorem m0 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l5 bop uop goal nu ls zs s) :
  i0 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Kl {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l5 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l5 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m1 (m0 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m1 (m0 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Lk {q p:Bool} {s0 s1 h8:Finset ℕ} {z1 z2:ℕ}
  (h1:o6 bop uop q s0 z1 s1) (h2:o6 bop uop p s1 z2 h8)
  (a2:¬ D5 bop uop p z1 s1 z2 h8) :
  (∃ s' ⊆ s0,o6 bop uop q s' z1 h8) \/
  (z2 < z1/\∃ sm,o6 bop uop p s0 z2 sm/\o6 bop uop q sm z1 h8):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have ab:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a2 ⟨A2,r2,v,hc,j,hs1',z⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm));have ac:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have t:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have u:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase t).symm;have m:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm);have e:r1=A2 ∪ Q:=by
  ext x
  have aa:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [m,i,u]
  . simpa [Finset.mem_insert,hx] using aa
 by_cases n:z2 ∈ s0
 . left
   have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have r:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ n)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,y,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl r
       . exact Or.inr h
   . rw [z,f,Finset.insert_comm]
 . right
   refine ⟨ac,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,v,n,?_,rfl⟩,
    ⟨A1,insert z2 Q,y,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact ab he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [z,f,Finset.insert_comm]
def B1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B1 xs ys)
 | _,_=>False
lemma Kk (e:List ℕ) {xs ys:List ℕ} (h:B1 xs ys) :
  B1 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Lw:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B1 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero f;subst hx;exact ⟨[],rfl,hP,fun ys k _=>by rw [List.eq_nil_of_length_eq_zero k];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,l,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],l,fun ys k m j=>?_⟩
  cases ys with
  | nil=>simp at k
  | cons b yt =>
   rcases j with n | ⟨rfl,hlex'⟩
   . exact Nat.find_min e n ⟨yt,Nat.succ.inj k,m⟩
   . exact h yt (Nat.succ.inj k) m hlex'
def p6 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o6 f e false s0 z sm/\p6 f e un zs sm s) \/
   (0 < un/\o6 f e true s0 z sm/\p6 f e (un - 1) zs sm s)
lemma Kw {u1 u2:ℕ} {p q:List ℕ} {s0 s1 h8:Finset ℕ}
  (h1:p6 bop uop u1 p s0 s1) (h2:p6 bop uop u2 q s1 h8) :
  p6 bop uop (u1+u2) (p++q) s0 h8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Ll {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 h8:Finset ℕ} {z:ℕ}
  (h1:p6 bop uop un p s0 s1) (h2:o6 bop uop e s1 z h8) :
  p6 bop uop (un+e.toNat) (p++[z]) s0 h8:=by
 apply Kw h1
 cases e with
 | false=>exact ⟨h8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Jx {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:p6 bop uop u1 p s0 s1) (h2:i0 bop uop goal u2 q s1) :
  i0 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Kh {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:p6 bop uop un p s0 s) :
  k7 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 h8:Finset ℕ),
   k7 bop uop u e f s1->p6 bop uop un1 p s1 h8 ->
   k7 bop uop (u+p.length) (e+un1) f h8:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 h8 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 h8 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=W4 hr k
     have res:=ih (u+1) e un1 sm h8 (by simpa using hr') j
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=W4 hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm h8 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Jz:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  p6 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\p6 bop uop e L h f/\o6 bop uop i f z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 h s hr;simp only [List.nil_append] at hr
  rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨o,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,h,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,h,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 h s hr
  rcases hr with ⟨sm,⟨n,j⟩ | ⟨o,n,j⟩⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp un z1 sm s j
    exact ⟨i,e,f,l,⟨sm,Or.inl ⟨n,k⟩⟩,m⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp (un - 1) z1 sm s j
    exact ⟨i,e+1,f,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,n,by simpa using k⟩⟩,m⟩
lemma Ku {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (aa:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i0 bop uop goal k zs s)
  (a2:∀ ys,ys.length=t->(∃ s' ⊆ av0,i0 bop uop goal k ys s')->¬ B1 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f ≤ k ->
   p++o=full_zs ->
   full_zs.length=t ->
   p6 bop uop h p s0 s ->
   i0 bop uop goal f o s ->
   l5 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ am;exact am
 | cons z2 o ih =>
  intro p h f s hsum j x n am;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i ≤ f ->
    o6 bop uop m s z2 s_next ->
    i0 bop uop goal i o s_next ->
    D5 bop uop m (p.getLastD 0) s z2 s_next /\
    l5 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have aj:D5 bop uop m (p.getLastD 0) s z2 s_next:=by
    cases hpeq:p.reverse with
    | nil =>
     have hp:p=[]:=List.reverse_eq_nil_iff.mp hpeq;subst hp
     rcases q with ⟨A,rest,av,hz,hs,hs'⟩
     exact ⟨A,rest,av,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:p=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have y:p.getLastD 0=z1:=by rw [hp];simp
     rw [y]
     by_contra hnot
     obtain ⟨isU1,u_prev,s_prev,hu_eq,u,ap⟩ :=
      Jz prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Lk ap q hnot with ⟨s',hs'sub,l⟩ | ⟨aw,sm,ad,ac⟩
     . have ai:k7 bop uop prev_rev.reverse.length u_prev av0 s' :=
        M6 (Kh hs0 u) hs'sub
       have v:i0 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have al:j0 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using W1 v
       have ag:j0 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        x9 (Y0 ai al) (by omega)
       obtain ⟨zs',hzs'_le,s_w,aq,ah⟩:=X7 ag;have ak:zs'.length < t:=by
        rw [← j,hp] at x;simp only [List.length_append,List.length_cons,List.length_nil] at x;omega
       exact aa zs' ak s_w aq ah
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:i0 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:i0 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ac,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ad,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ad,by simpa using h1⟩⟩
       have af:i0 bop uop goal k ys s0 :=
        W5 (Jx u z) (by omega)
       have ab:ys.length=t:=by
        rw [← j,hp] at x;simp only [ys,List.length_append,List.length_cons,List.length_nil] at x ⊢;omega
       have au:B1 ys full_zs:=by
        have ao:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [← j,hp];simp
        rw [ao];exact Kk prev_rev.reverse (Or.inl aw)
       exact a2 ys ab ⟨s0,hs0,af⟩ au
   have hreach':p6 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Ll n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨aj,htl_por⟩
  rcases am with ⟨s_next,⟨q,e⟩ | ⟨ar,q,e⟩⟩
  . obtain ⟨an,ae⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨an,ae⟩⟩
  . obtain ⟨an,ae⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨ar,an,ae⟩⟩
theorem Lo {k nu:ℕ} {j:Finset ℕ} (h:j0 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ j,l5 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=X7 h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i0 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t ≤ k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i0 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ i0 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Lw t (fun xs=>∃ s ⊆ j,i0 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Ku hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem Pl {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Qc {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem m3 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Pl L f c h1 h2
theorem c7 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Qc L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Pn {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem G8 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ab {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
      exact ⟨[],l1,post,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
      exact ⟨[],l1,post,Or.inr rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma i1 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma p8 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem c9 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma I3 (x l:ℕ):b3 x l=(x/64^l) % 64:=by
 unfold b3;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m5 (x:ℕ):b3 x 0=x % 64:=by rw [I3];simp
lemma m4 (x l:ℕ):b3 x (l+1)=b3 (x/64) l:=by
 rw [I3,I3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r6 (x y l:ℕ):b3 (x&&&y) l=b3 x l&&&b3 y l:=by
 unfold b3;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma o4 (x y l:ℕ):b3 (x|||y) l=b3 x l|||b3 y l:=by
 unfold b3;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma M7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l+b3 y l < 64) ->
  x+y < 64^L/\∀ l < L,b3 (x+y) l=b3 x l+b3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [m5] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b3 (x/64) l+b3 (y/64) l < 64:=fun l hl=>by
   simpa [m4] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m5,m5,m5,i]
    | succ l=>rw [m4,m4,m4,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 y l ≤ b3 x l) ->
  x - y < 64^L/\∀ l < L,b3 (x - y) l=b3 x l - b3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [m5] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b3 (y/64) l ≤ b3 (x/64) l:=fun l hl=>by
   simpa [m4] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64 ≤ x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b3 b l ≤ b3 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [m5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m4] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m5,m5,m5,i]
  | succ l=>rw [m4,m4,m4,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def j9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j9 K rest
lemma v7:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 ≤ b3 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g1]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [← Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [Nat.testBit_land,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,Bool.true_and] at h1;rw [Nat.testBit_land];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',Nat.testBit_land];exact h1
  rw [f];unfold g1;have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m5];exact h0
    | succ l=>rw [m4];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m4] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma H1 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (h:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  j9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b3 (j9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m4];have f:((32+K - p.2)+64*j9 K rest)/64=j9 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma q6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma P6 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma I5 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Ma {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ld {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ln {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Mb {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Mg {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l7:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l7 n
lemma X9 (L:ℕ):l7 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l7;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma G6 (L l:ℕ) (hl:l < L):b3 (l7 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l7
  cases l with
  | zero=>rw [m5];omega
  | succ l =>
   rw [m4];have e:(1+64*l7 L)/64=l7 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Jy (L:ℕ):g1 L=32*l7 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g1 l7;rw [ih];omega
lemma Lf (L:ℕ):Nat.shiftRight (g1 L) 5=l7 L:=by
 change (g1 L)>>>5=l7 L;rw [Nat.shiftRight_eq_div_pow,Jy];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma I0 (x y l:ℕ):b3 (x^^^y) l=b3 x l^^^b3 y l:=by
 unfold b3;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Y6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma X2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l=b3 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [m5] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m4] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Mh {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Mr {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma O0 (a b:ℕ):a ≤ a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
   have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
   have hih:=ih (x/2) (y/2) hx' hy';have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_div_two,Nat.testBit_lor]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_div_two,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_lor]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_lor]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma N7 (a b:ℕ):a&&&b ≤ a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact O0 (a&&&b) a
lemma X3 (a b:ℕ):a&&&b ≤ b:=by
 rw [Nat.and_comm];exact N7 b a
end BitPacked
section MaskOps
def d8 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f3 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Z8 (M a b:ℕ):d8 M a b=d8 M b a:=by
 simp [d8,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma p5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q2 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma D6 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma v9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma X0 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i7 M' av (a&&&M')) (hb:i7 M' av (b&&&M'))
  (hz:z ∈ d8 M a b) :
  i7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d8 M' a' b'):=by
 simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [p5] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,p5];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q2] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,v9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,v9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma X1 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i7 M' av (a&&&M')) (hz:z ∈ f3 M a) :
  i7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f3 M' a'):=by
 simp only [f3,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [D6 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def f1 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma q7 (M' w:ℕ):f1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f1;simp
theorem W0 {M M' target:ℕ} (v:M'&&&M=M')
  (ae:target&&&M'≠0) (ad:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i0 (d8 M) (f3 M) target nu zs s ->
   (∀ w ∈ s,i7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f1 M' w=true)).card ≤ zs.length /\
    j0 (d8 M') (f3 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have ag:f1 M' target=false:=by
   cases h:f1 M' target
   . rfl
   . rcases (q7 M' target).mp h with h0 | h1
     . exact absurd h0 ae
     . exact absurd h1 ad
  have ah:({target}:Finset ℕ).filter (fun w=>f1 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [ag]
  refine ⟨0,by simp [ah],?_⟩
  rcases i target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ae
  . exact absurd h1 ad
  . exact hm
 | cons z zs ih =>
  intro nu s av y i
  rcases y with ⟨s',⟨⟨A,rest,⟨a,b,af,rfl,hz⟩,t,hs,rfl⟩,r⟩ |
            ⟨ac,⟨A,rest,⟨a,rfl,hz⟩,t,hs,rfl⟩,r⟩⟩
  . have a2:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i7 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>f1 M' w=true)).card ≤
      (rest.filter (fun w=>f1 M' w=true)).card +
      (if f1 M' a=true then 1 else 0)+(if f1 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>f1 M' w=true))
      (rest.filter (fun w=>f1 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f1 M' w=true)).card ≤
       (if f1 M' a=true then 1 else 0)+(if f1 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>f1 M' w=true)).card =
      (rest.filter (fun w=>f1 M' w=true)).card+(if f1 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a2 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:f1 M' a=true->f1 M' b=true->f1 M' z=true:=by
     intro k n;rw [q7] at k n ⊢;simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [p5]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q2]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:f1 M' a=true\/f1 M' b=true\/f1 M' z=true
    . have j:i7 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (q7 M' a).mp k with h0 | h1
         . simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p5,h0];left;simp
           . rw [q2,h0,Nat.zero_or];exact hb_inv
         . simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [q2,h1,Nat.or_comm,v9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q7 M' b).mp n with h0 | h1
         . simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p5,h0];left;simp
           . rw [q2,h0,Nat.or_zero];exact ha_inv
         . simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p5,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [q2,h1,v9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q7 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:f1 M' a <;> cases n:f1 M' b
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':f1 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f1 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f1 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases X0 av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a2:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i7 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have ab:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:f1 M' z=f1 M' a:=by
     rw [ab,Bool.eq_iff_iff,q7,q7,D6 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>f1 M' w=true)).card ≤
      (rest.filter (fun w=>f1 M' w=true)).card+(if f1 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if f1 M' a=true then {a} else ∅)
      (rest.filter (fun w=>f1 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>f1 M' w=true)).card =
      (rest.filter (fun w=>f1 M' w=true)).card+(if f1 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a2 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f1 M' a=true
    . have j:i7 M' av (z&&&M'):=by
       rcases (q7 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,x9 hb' (by omega)⟩
    . rcases X1 v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,x9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨ac,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def t4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t4 l
theorem P1 (l:List Bool) (i:ℕ):(t4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [t4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [t4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [t4];cases b
   . simp
   . simp;omega
lemma J5 (w p:ℕ):Nat.beq (Nat.land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)) pairs
def p3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Ty (pairs:List (ℕ×ℕ)) (w:ℕ):p4 pairs w=t4 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p4 tl w))) (Nat.mul 2 (p4 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)=_;rw [J5,ih,List.map_cons,t4];cases w.testBit pq.1 <;> simp
lemma Tx (pairs:List (ℕ×ℕ)) (w:ℕ):p3 pairs w=t4 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p3 tl w))) (Nat.mul 2 (p3 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)=_;rw [J5,ih,List.map_cons,t4];cases w.testBit pq.2 <;> simp
lemma Y4 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma o3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Ty,P1,Y4]
lemma o2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Tx,P1,Y4]
lemma Ql (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a&&&b)=p4 pairs a&&&p4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,o3,o3,o3];split_ifs <;> simp
lemma Rh (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a|||b)=p4 pairs a|||p4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,o3,o3,o3];split_ifs <;> simp
lemma Qi (pairs:List (ℕ×ℕ)) (a b:ℕ):p3 pairs (a&&&b)=p3 pairs a&&&p3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,o2,o2,o2];split_ifs <;> simp
lemma Qr (pairs:List (ℕ×ℕ)) (a b:ℕ):p3 pairs (a|||b)=p3 pairs a|||p3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,o2,o2,o2];split_ifs <;> simp
lemma Qm {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p4 pairs (M^^^a)=(2^pairs.length - 1)^^^p4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,o3,o3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Qj {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p3 pairs (M^^^a)=(2^pairs.length - 1)^^^p3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,o2,o2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def D9 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 (e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def P3 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def r0 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>P3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!P3 (p,q)).map fun q=>(p,q))
lemma N6 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r0 M target e<->pq ∈ D9 M target e:=by
 simp only [r0,D9,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:P3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma O6 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ r0 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [N6] at f;simp only [D9,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure i3 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
inductive l6 where
 | nil:l6
 | cons:E->ℕ->l6->l6
inductive d4 where
 | nil:d4
 | cons:E->ℕ->ℕ->d4->d4
section FastEval
def d5 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def G5 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem Z (n:ℕ) (f:ℕ->Bool):d5 n f=f n:=rfl
theorem x3 {α:Type} (n:ℕ) (f:ℕ->α):G5 n f=f n:=rfl
def b5 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem c5 (x y:Bool):b5 x y=(x||y):=by cases x <;> rfl
lemma f7 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g8 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def x2 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Qn (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [c9]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Px (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x2 ls a s=true:=by
 unfold x2;simp only [c9]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m2 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [c9]
 by_cases h0:Nat.beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:Nat.beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,Bool.false_eq_true,↓reduceIte]
     have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:Nat.beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,Bool.false_eq_true,↓reduceIte]
       have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases hble:Nat.ble s ls
       . have e:ls < s:=by
          by_contra hge
          have:Nat.ble s ls=true:=Nat.ble_eq.mpr (by omega)
          rw [this] at hble;cases hble
         simp [h0',ha',hb',e]
       . have hle:s ≤ ls:=Nat.ble_eq.mp hble
         simp [h0',ha',hb',show ¬ ls < s by omega]
def d6 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b4 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d6 d w) ih) ws
theorem w9 (d:Bool):b4 d []=0:=rfl
theorem l8 (d:Bool) (w:E) (ws:List E):b4 d (w::ws)=(d6 d w)|||b4 d ws:=rfl
theorem w3 (d:Bool) (l1 l2:List E):b4 d (l1++l2)=b4 d l1|||b4 d l2:=by
 induction l1 with
 | nil=>simp [w9]
 | cons x xs ih=>simp [l8,ih,Nat.or_assoc]
theorem O2 (d:Bool) (l:List E):b4 d l.reverse=b4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,w3,ih,l8,l8,w9,Nat.or_zero,Nat.or_comm]
theorem k5 (d:Bool) (ws:List E) (r:ℕ) :
  (b4 d ws).testBit r=ws.any (fun w=>(d6 d w).testBit r):=by
 induction ws with
 | nil=>simp [w9]
 | cons w ws ih=>simp [l8,ih]
def a7 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def a3 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def B4 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=B4 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,h8::_=>Nat.lor (d6 d w2) h8::rest
  | _,[]=>[0]
theorem Od (d:Bool):∀ ws:List E,
  B4 d ws=match ws with | []=>[] | _::tl=>b4 d tl::B4 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold B4
   simp only [ih];rfl
theorem l3 (ws:List E):a7 ws=b4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (a7 ws)=Nat.lor w.s0 (b4 false ws);rw [ih]
theorem k0 (ws:List E):a3 ws=b4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (a3 ws)=Nat.lor w.s1 (b4 true ws);rw [ih]
def p0:List E->l6
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (p0 tl)
def d7:List E->d4
 | []=>.nil
 | w::tl=>.cons w (a3 tl) (a7 tl) (d7 tl)
noncomputable def B0 (l:l6):List E :=
 l6.rec (motive:=fun _=>List E) [] (fun w _ _ ih=>w::ih) l
noncomputable def f0 (l:d4):List E :=
 d4.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem N5 (ws:List E):B0 (p0 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::B0 (p0 tl)=w::tl;rw [ih]
theorem i4 (ws:List E):f0 (d7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::f0 (d7 tl)=w::tl;rw [ih]
def J2 (ws:List E) (k:ℕ->d4->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d4->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=Nat.lor w.s0 suf0;
    let nsuf1:=Nat.lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Aa (ws:List E) (k:ℕ->d4->Bool) :
  J2 ws k=k (a7 ws) (d7 ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->d4->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=Nat.lor w.s0 suf0;
      let e:=Nat.lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (a7 l) (a3 l) (d7 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [Z];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def J1 (ws:List E) (k:ℕ->l6->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l6->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=Nat.lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem I6 (ws:List E):∀ k,J1 ws k=k (a7 ws) (p0 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change J1 tl _=_;rw [ih];simp only [Z];rfl
def f5:List E->ℕ
 | []=>0
 | w::tl=>w.s1|||f5 tl
def f8:List E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f5 tl)|||f8 tl
lemma H9 (l1 l2:List E):f5 (l1++l2)=f5 l1|||f5 l2:=by
 induction l1 with
 | nil=>simp [f5]
 | cons w tl ih=>simp [f5,ih,Nat.or_assoc]
lemma P0 (l1 l2:List E):f8 (l1++l2)=(f5 l1&&&f5 l2)|||f8 l1|||f8 l2:=by
 induction l1 with
 | nil=>simp [f5,f8]
 | cons w tl ih =>
  simp only [List.cons_append,f8,f5,H9,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f5 tl).testBit r <;> cases (f5 l2).testBit r <;> cases (f8 tl).testBit r <;> cases (f8 l2).testBit r <;> rfl
lemma O7 (l:List E):f5 l.reverse=f5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,H9,ih];simp [f5,Nat.or_comm]
lemma Z2 (l:List E):f8 l.reverse=f8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,P0,O7,ih];simp only [f5,f8,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Z3 (ws:List E) (r:ℕ) :
  (f5 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f5]
 | cons w tl ih=>simp [f5,ih]
lemma G9 (ws:List E) (r:ℕ) :
  (f8 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f8,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw [Z3,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw [Z3,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u7 (ws:List E) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma y0 (ws:List E):∀ s d k,
  u7 ws s d k=k (s|||f5 ws) (d|||(s&&&f5 ws)|||f8 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u7,f5,f8]
 | cons w tl ih =>
  intro s d k;change u7 tl (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f5,g9,Nat.or_assoc]
  . simp only [f5,f8,g9,i1]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f5 tl).testBit r <;> cases (f8 tl).testBit r <;> rfl
noncomputable def P2 (ws:d4) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d4.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma Z1 (ws:d4):∀ s d k,P2 ws s d k=u7 (f0 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def B3 (e:ℕ) (w:E):Bool :=
 Nat.beq (Nat.land e w.s0) 0||Nat.beq (Nat.land e w.a0) 0
def u9 (e:ℕ) (w:E):ℕ :=
 if Nat.beq (Nat.land e w.s0) 0 then
  (if Nat.beq (Nat.land e w.a0) 0 then w.s1 else w.a0)
 else w.s0
def l9 (e:ℕ):List E->ℕ
 | []=>0
 | w::tl=>u9 e w|||l9 e tl
lemma N8 (e:ℕ) (l1 l2:List E) :
  l9 e (l1++l2)=l9 e l1|||l9 e l2:=by
 induction l1 with
 | nil=>simp [l9]
 | cons w tl ih=>simp [l9,ih,Nat.or_assoc]
lemma X6 (e:ℕ) (l:List E):l9 e l.reverse=l9 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,N8,ih];simp [l9,Nat.or_comm]
lemma Lr (e:ℕ) (ws:List E) (r:ℕ) :
  (l9 e ws).testBit r=ws.any (fun w=>(u9 e w).testBit r):=by
 induction ws with
 | nil=>simp [l9]
 | cons w tl ih=>simp [l9,ih]
def o8 (e:ℕ) (ws:List E) (f:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma O8 (e:ℕ) (ws:List E):∀ f k,
  o8 e ws f k=(ws.all (B3 e)&&k (f|||l9 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [o8,l9]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (o8 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (o8 e tl (Nat.lor f w.a0) k) (o8 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [c9,ih,List.all_cons,B3,u9,l9,g9,Nat.or_assoc]
  cases Nat.beq (Nat.land e w.s0) 0 <;> cases Nat.beq (Nat.land e w.a0) 0 <;> simp
noncomputable def w8 (e:ℕ) (ws:d4) (f:ℕ) (k:ℕ->Bool):Bool :=
 d4.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma Z0 (e:ℕ) (ws:d4):∀ f k,w8 e ws f k=o8 e (f0 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (w8 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (w8 e tl (Nat.lor f w.a0) k) (w8 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [ih];rfl
def o9 (e:ℕ) (ws:List E):Bool :=
 u7 ws 0 0 fun _ d =>
  let once:=Nat.xor e d;
   o8 once ws 0 fun cov=>Nat.beq cov e
lemma O9 (e:ℕ) (ws:List E) :
  o9 e ws=(ws.all (B3 (e^^^f8 ws))&&Nat.beq (l9 (e^^^f8 ws) ws) e):=by
 unfold o9;rw [y0,O8];simp [p8]
noncomputable def A0 (j m k l:ℕ) (e:E) (h i:List E) (f:d4):Bool :=
 u7 h (Nat.lor k e.s1) (Nat.land k e.s1) fun s1 d1 =>
 u7 i s1 d1 fun h8 d2 =>
 P2 f h8 d2 fun _ d3 =>
 let once:=Nat.xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (o8 once h (Nat.lor cov0 e.s0) fun c1 =>
      o8 once i c1 fun c2 =>
      w8 once f c2 fun c3=>Nat.beq c3 j)
     (Nat.beq (Nat.land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (o8 once h (Nat.lor cov0 e.a0) fun c1 =>
      o8 once i c1 fun c2 =>
      w8 once f c2 fun c3=>Nat.beq c3 j)
     (o8 once h (Nat.lor cov0 e.s1) fun c1 =>
      o8 once i c1 fun c2 =>
      w8 once f c2 fun c3=>Nat.beq c3 j)
     (Nat.beq (Nat.land once e.a0) 0))
    (Nat.beq (Nat.land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go m) (Nat.beq (Nat.land once l) 0))
   (Bool.rec (motive:=fun _=>Bool) (go l) (go k) (Nat.beq (Nat.land once l) 0))
   (Nat.beq (Nat.land once m) 0)
noncomputable def H5 (l i h f:ℕ) (j k:List E) (e:d4):Bool :=
 u7 j h 0 fun s1 d1 =>
 u7 k s1 d1 fun h8 d2 =>
 P2 e h8 d2 fun _ d3 =>
  let once:=Nat.xor l d3;
   let go (cov0:ℕ):Bool :=
    o8 once j cov0 fun c1 =>
    o8 once k c1 fun c2 =>
    w8 once e c2 fun c3=>Nat.beq c3 l
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go i) (Nat.beq (Nat.land once f) 0))
    (Bool.rec (motive:=fun _=>Bool) (go f) (go h) (Nat.beq (Nat.land once f) 0))
    (Nat.beq (Nat.land once i) 0)
def u0 (f e j k h i:ℕ):Bool :=
 let L9:=Nat.lor e j;
  b5 (Nat.beq (Nat.lor L9 h) f)
  (b5 (Nat.beq (Nat.lor L9 i) f)
   (let M0:=Nat.lor e k;
    b5 (Nat.beq (Nat.lor M0 h) f)
      (Nat.beq (Nat.lor M0 i) f)))
def g3 (f h e:List E):List E:=f.reverse++(h.reverse++e)
lemma v6 (j:ℕ) (nw e:E) (h i:List E) (f:d4) :
  A0 j nw.s0 nw.s1 nw.a0 e h i f =
   o9 j (nw::e::g3 h i (f0 f)):=by
 unfold A0;rw [y0,y0,Z1,y0,O9];have k :
   ((((Nat.land nw.s1 e.s1|||(Nat.lor nw.s1 e.s1&&&f5 h)|||f8 h) |||
    ((Nat.lor nw.s1 e.s1|||f5 h)&&&f5 i)|||f8 i) |||
    (((Nat.lor nw.s1 e.s1|||f5 h)|||f5 i)&&&f5 (f0 f))|||f8 (f0 f))) =
   f8 (nw::e::g3 h i (f0 f)):=by
  simp only [g3,f8,f5,P0,H9,Z2,O7,i1,g9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f5 h).testBit r <;>
  cases (f8 h).testBit r <;> cases (f5 i).testBit r <;> cases (f8 i).testBit r <;>
  cases (f5 (f0 f)).testBit r <;> cases (f8 (f0 f)).testBit r <;> rfl
 rw [show Nat.xor j _=j^^^f8 (nw::e::g3 h i (f0 f)) from congrArg (j^^^·) k]
 set once:=j^^^f8 (nw::e::g3 h i (f0 f))
 simp only [c9,Z0,O8,g3,List.all_cons,List.all_append,List.all_reverse,
  B3,u9,l9,N8,X6,g9,Nat.or_assoc,Bool.and_assoc]
 cases Nat.beq (Nat.land once nw.s0) 0 <;> cases Nat.beq (Nat.land once nw.a0) 0 <;>
 cases Nat.beq (Nat.land once e.s0) 0 <;> cases Nat.beq (Nat.land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma H0 (i:ℕ) (nw:E) (f h:List E) (e:d4) :
  H5 i nw.s0 nw.s1 nw.a0 f h e =
   o9 i (nw::g3 f h (f0 e)):=by
 unfold H5;rw [y0,y0,Z1,y0,O9];have j :
   ((((0|||(nw.s1&&&f5 f)|||f8 f) |||
    ((nw.s1|||f5 f)&&&f5 h)|||f8 h) |||
    (((nw.s1|||f5 f)|||f5 h)&&&f5 (f0 e))|||f8 (f0 e))) =
   f8 (nw::g3 f h (f0 e)):=by
  simp only [g3,f8,f5,P0,H9,Z2,O7,i1,g9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f5 f).testBit r <;> cases (f8 f).testBit r <;>
  cases (f5 h).testBit r <;> cases (f8 h).testBit r <;>
  cases (f5 (f0 e)).testBit r <;> cases (f8 (f0 e)).testBit r <;> rfl
 rw [show Nat.xor i _=i^^^f8 (nw::g3 f h (f0 e)) from congrArg (i^^^·) j]
 set once:=i^^^f8 (nw::g3 f h (f0 e))
 simp only [c9,Z0,O8,g3,List.all_cons,List.all_append,List.all_reverse,
  B3,u9,l9,N8,X6,g9,Nat.or_assoc,Bool.and_assoc]
 cases Nat.beq (Nat.land once nw.s0) 0 <;> cases Nat.beq (Nat.land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def y3 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Ri (z:ℕ) (ws:List E):y3 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (y3 z xs) true (Nat.beq z x.tt)=_;rw [c9,ih,List.map_cons,List.contains_cons];have hq:Nat.beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q4 (e z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (y3 z ws))
   false (Nat.beq z e))
  false (Nat.beq z 0)
def j3 (z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y3 z ws))
  false (Nat.beq z 0)
def j4 (e z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y3 z ws))
  false (Nat.beq z e)
theorem Y5 {e z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map E.tt) :
  q4 e z ws=true:=by
 unfold q4;simp only [c9,Ri];have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z e=false:=by
  cases h:Nat.beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
theorem Ki {e z:ℕ} {ws:List E} (h:q4 e z ws=true) :
  j3 z ws=true:=by
 unfold q4 at h;unfold j3;simp only [c9] at h ⊢
 cases h0:Nat.beq z 0 <;> cases h1:Nat.beq z e <;> cases hm:y3 z ws <;> simp_all
theorem Kq {e z:ℕ} {ws:List E} (h:q4 e z ws=true) :
  j4 e z ws=true:=by
 unfold q4 at h;unfold j4;simp only [c9] at h ⊢
 cases h0:Nat.beq z 0 <;> cases h1:Nat.beq z e <;> cases hm:y3 z ws <;> simp_all
def d0 (xs e:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun e=>k e)
  (fun x _ ih e=>ih (x::e)) xs e
theorem j2 (xs:List E):∀ e k,d0 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change d0 xs (x::e) k=_;rw [ih];simp
def q9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Z6 (target:ℕ) (ws:List E):q9 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [q9];rfl
  | cons _ _=>simp [q9]
def r3 (nb:Bool) (target e:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v0 (nb:Bool) (f target e:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=Nat.land a.tt b.tt;
     let aob:=Nat.lor a.tt b.tt;
      b5 (Nat.beq a.tt target)
      (b5 (Nat.beq b.tt target)
      (b5 (Nat.beq ab target)
      (b5 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (b5 (Nat.beq ab e)
        (b5 (Nat.beq aob e)
         (let na:=Nat.xor f a.tt;
         let nbw:=Nat.xor f b.tt;
          b5 (Nat.beq (Nat.land na b.tt) target)
          (b5 (Nat.beq (Nat.lor na b.tt) target)
          (b5 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=Nat.land a.tt b.tt;
      let aob:=Nat.lor a.tt b.tt;
       b5 (Nat.beq a.tt target)
       (b5 (Nat.beq b.tt target)
       (b5 (Nat.beq c.tt target)
       (b5 (Nat.beq (Nat.land ab c.tt) target)
       (b5 (Nat.beq (Nat.lor aob c.tt) target)
       (b5 (Nat.beq (Nat.lor ab c.tt) target)
       (b5 (Nat.beq (Nat.land aob c.tt) target)
       (b5 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (b5 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (b5 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem t0 (ws:List E):f9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f9 _+1=_+1;rw [ih]
def g5 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool :=
 let x:=Nat.lor a.a b.a;
 let y:=Nat.land a.b b.b;
 let zc:=Nat.lor x y;
 let znc:=Nat.xor e zc;
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩
def g6 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool :=
 let x:=Nat.land a.a b.a;
 let y:=Nat.lor a.b b.b;
 let zc:=Nat.lor x y;
 let znc:=Nat.xor e zc;
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩
def y2 (k j e i ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  List E->List E->Bool :=
 fun rem pre =>
  List.rec (motive:=fun _=>List E->Bool) (fun _=>false)
   (fun a post ih pre =>
    b5
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=Nat.xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=Nat.lor (Nat.lor (a7 pre) (a7 post)) a.a0;
            let zlo:=Nat.xor j a.lo;
            let zhi:=Nat.xor j a.hi;
             d0 pre post fun r =>
              let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b5
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (Nat.beq baseZ0 j))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (Nat.beq (Nat.lor baseZ0 a.s0) j))
                  (Nat.beq (Nat.land pza e) e))
                f))
           (q4 k tt ws))
          (Nat.beq (Nat.land pz0 e) e))
        (x2 ls a.tt tt))
      (Nat.beq (Nat.lor i a.s1) j))
     (ih (a::pre)))
   rem pre
noncomputable def D4 (o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (l h:ℕ) (k n:List E) (i:l6) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=Nat.land a.lo b.lo;
    let zhi:=Nat.land a.hi b.hi;
    let zs1:=Nat.xor zlo zhi;
    let zs0:=Nat.land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=Nat.xor zs1 zs0;
        g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 n (B0 i) fun m=>d0 k m fun r=>j tt pz0 (nw::r))
       (j3 tt ws))
      (Nat.beq (Nat.lor (Nat.lor l h) zs0) o))
   (Nat.beq (Nat.land pz0 f) f)
noncomputable def D7 (k p f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (n h:ℕ) (l o:List E) (i:l6) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=Nat.lor a.lo b.lo;
    let zhi:=Nat.lor a.hi b.hi;
    let zs1:=Nat.xor zlo zhi;
    let zs0:=Nat.land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=Nat.xor zs1 zs0;
        g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 o (B0 i) fun m=>d0 l m fun r=>j tt pz0 (nw::r))
       (j4 k tt ws))
      (Nat.beq (Nat.lor (Nat.lor n h) zs0) p))
   (Nat.beq (Nat.land pz0 f) f)
noncomputable def D8 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (m:l6) (i:List E) (f:ℕ):Bool :=
 l6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   b5
    (l6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      b5 (let tt:=Nat.land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (D4 l h e pz j ws a b pm0 suf0 i mid post tt) (h7 ls a.tt b.tt tt))
      (b5 (let tt:=Nat.lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (D7 k l h e pz j ws a b pm0 suf0 i mid post tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::mid) (Nat.lor pm0 b.s0))))
     rest [] f)
    (ih (a::i) (Nat.lor f a.s0)))
  m i f
noncomputable def A6 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (l:Bool) (a b:E) (x s:ℕ) (u v:List E) (j:l6) (tt o n p:ℕ):Bool :=
 let zs1:=Nat.xor n p;
 let zs0:=Nat.land n zs1;
 let baseZ:=Nat.lor (Nat.lor x s) zs0;
  let mkC (k:E->List E->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=Nat.xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g5 f tt n p zs0 zs1 za0 a b fun nw =>
       d0 v (B0 j) fun m=>d0 u m fun r=>k nw r)
      (g6 f tt n p zs0 zs1 za0 a b fun nw =>
       d0 v (B0 j) fun m=>d0 u m fun r=>k nw r)
      l)
    (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 t tt ws) l)
  b5 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt o (nw::r)) (Nat.beq baseZ q))
  (b5
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub o a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (Nat.beq (Nat.land pza e) e))
    (Nat.beq (Nat.lor baseZ a.s0) q))
  (b5
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub o b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb e) e))
    (Nat.beq (Nat.lor baseZ b.s0) q))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub o a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzab (nw::a::b::r)) (Nat.beq (Nat.land pzab e) e))
    (Nat.ble (Nat.succ sz) i))))
noncomputable def I1 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (n:l6) (j:List E) (i:ℕ):Bool :=
 l6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih j i =>
   b5
    (l6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      b5
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
            A6 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (b5
       (let tt:=Nat.lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
            A6 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::mid) (Nat.lor pm0 b.s0))))
     rest [] i)
    (ih (a::j) (Nat.lor i a.s0)))
  n j i
noncomputable def y1 (ls:ℕ)
  (e f:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool)
  (l2:d4):Bool :=
 let inFree (a:E) (pre:List E) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b5 (let tt:=Nat.land a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
    (b5 (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:E) (pre:List E) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b5
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
      (b5 (let tt:=Nat.land a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
         (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt))
      (Nat.beq b.tt ls))
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:E) (pre:List E) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b5
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
       false (Nat.ble b.tt ls))
      (let tt:=Nat.land a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
      (Nat.beq b.tt ls))
    (b5 (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:E) (pre:List E) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b5
     (let tt:=Nat.lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:E) (pre:List E) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b5
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls))
    (b5 (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d4.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       b5
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (Nat.ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (Nat.beq a.tt ls))
        (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)))
      l2 [] 0 0)
     (b5 (inFree a [] rest 0 0)
      (d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        b5
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (Nat.ble a2.tt ls))
         (ih (a2::pre) (Nat.lor pre1 a2.s1) (Nat.lor pre0 a2.s0)))
       rest [a] a.s1 a.s0))
     (Nat.beq a.tt ls))
   l2)
  (d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    b5 (inFree a pre rest pre1 pre0) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)))
   l2 [] 0 0)
  (Nat.beq ls 0)
noncomputable def E8 (k j f e i ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d4):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1:ℕ) (pre mid:List E) (post:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let other1:=Nat.lor pm1 suf1;
  let baseZ:=Nat.lor other1 zs1;
   b5
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=Nat.land zlo zs1;
       let za0:=Nat.xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pz0 (nw::r))
         (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pz0 (nw::r))
         isOr)
      (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 k tt ws) isOr))
     (Nat.beq baseZ j))
   (b5
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=Nat.land zlo zs1;
        let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pza (nw::a::r))
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pza (nw::a::r))
             isOr)
            (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 k tt ws) isOr))
           (A0 j zs0 zs1 za0 a pre mid post))
          (u0 j other1 zs0 za0 a.s0 a.a0))
       (Nat.beq (Nat.land pza f) f))
     (Nat.beq (Nat.lor baseZ a.s1) j))
   (b5
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=Nat.land zlo zs1;
        let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pzb (nw::b::r))
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pzb (nw::b::r))
             isOr)
            (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 k tt ws) isOr))
           (A0 j zs0 zs1 za0 b pre mid post))
          (u0 j other1 zs0 za0 b.s0 b.a0))
       (Nat.beq (Nat.land pzb f) f))
     (Nat.beq (Nat.lor baseZ b.s1) j))
    (Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=Nat.land zlo zs1;
      Bool.rec (motive:=fun _=>Bool) false
       (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (let za0:=Nat.xor zs1 zs0;
           Bool.rec (motive:=fun _=>Bool)
            (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pzab (nw::a::b::r))
            (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pzab (nw::a::b::r))
            isOr)
          (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 k tt ws) isOr))
         (Nat.beq (Nat.land pzab f) f))
       (Nat.beq (Nat.lor i zs0) j))
     (Nat.beq (Nat.lor i zs1) j))))
 let doAnd (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;
     let zhi:=Nat.land a.hi b.hi;
      bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 let doOr (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;
     let zhi:=Nat.lor a.hi b.hi;
      bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 y1 ls doAnd doOr l2
noncomputable def E7 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d4):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let zs0:=Nat.land zlo zs1;
  let base0:=Nat.lor (Nat.lor pm0 suf0) zs0;
   b5
    (let other1:=Nat.lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=Nat.xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pz0 (nw::r))
           (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 i tt ws) isOr))
         (H5 j zs0 zs1 za0 pre mid post))
        (b5 (Nat.beq (Nat.lor other1 zs0) j) (Nat.beq (Nat.lor other1 za0) j)))
      (Nat.beq (Nat.lor other1 zs1) j))
   (b5
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pza (nw::a::r))
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 i tt ws) isOr))
       (Nat.beq (Nat.land pza f) f))
     (Nat.beq (Nat.lor base0 a.s0) j))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pzb (nw::b::r))
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 mid (f0 post) fun m=>d0 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 i tt ws) isOr))
       (Nat.beq (Nat.land pzb f) f))
     (Nat.beq (Nat.lor base0 b.s0) j)))
 let doAnd (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 let doOr (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 y1 ls doAnd doOr l2
noncomputable def E9 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d4):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1:ℕ) (pre mid:List E) (post:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let baseZ:=Nat.lor (Nat.lor pm1 suf1) zs1;
   let mkC (k:E->List E->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=Nat.land zlo zs1;
      let za0:=Nat.xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 mid (f0 post) fun m=>d0 pre m fun r=>k nw r)
        (g6 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 mid (f0 post) fun m=>d0 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 l tt ws) isOr)
   b5 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (Nat.beq baseZ j))
   (b5
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (Nat.beq (Nat.land pza e) e))
     (Nat.beq (Nat.lor baseZ a.s1) j))
   (b5
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb e) e))
     (Nat.beq (Nat.lor baseZ b.s1) j))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (h tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (o9 j (nw::a::b::r)))
        i)
      (Nat.beq (Nat.land pzab e) e))))
 let doAnd (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 e) e)
 let doOr (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 e) e)
 y1 ls doAnd doOr l2
noncomputable def I4 (i target j h e nk:ℕ)
  (f:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 let sz:=f9 ws;
  let maxNext:=Nat.succ nk;
   b5 (q9 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (J1 ws fun wsCut0 l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (I1 i j h e maxNext sz ls pz f ws l0 [] 0)
        (D8 i j h e ls pz f ws l0 [] 0)
        (Nat.beq sz (Nat.succ maxNext)))
       (Nat.beq wsCut0 j))
     (Nat.ble sz (Nat.succ maxNext)))
noncomputable def I7 (h target k f e nk:ℕ)
  (i j:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 let sz:=f9 ws;
  let maxNext:=Nat.succ nk;
   b5 (q9 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (J2 ws fun wsCut0 l2 =>
         b5 (E9 h k f e ls pz (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) j ws l2)
           (y2 h k f wsCut0 ls pz true i ws ws []))
        (J2 ws fun wsCut0 l2 =>
         b5 (E8 h k f e wsCut0 ls pz j ws l2)
           (y2 h k f wsCut0 ls pz true i ws ws []))
        (Nat.beq (Nat.succ sz) maxNext))
       (J2 ws fun wsCut0 l2 =>
        b5 (E7 h k f e ls pz j ws l2)
          (y2 h k f wsCut0 ls pz false i ws ws []))
       (Nat.beq sz maxNext))
      (J1 ws fun wsCut0 l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (D8 h k f e ls pz i ws l0 [] 0)
        (Nat.beq wsCut0 k))
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.ble sz (Nat.succ maxNext)))
noncomputable def r8 (h target e i f:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 let laneOnes:=Nat.shiftRight f 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
   (fun _ _ ws=>q9 target ws,fun _ _ ws=>q9 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
     (fun _ _ ws=>r3 false target e ws,fun _ _ ws=>r3 true target e ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
       (fun _ _ ws=>v0 false h target e ws,fun _ _ ws=>v0 true h target e ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
         (fun ih0 ih1 =>
          (I4 h target i f laneOnes (Nat.succ (Nat.succ k2)) ih0,
           I7 h target i f laneOnes (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i5 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool :=
 if nb then (r8 h target e i f k).2 ls pz ws
 else (r8 h target e i f k).1 ls pz ws
theorem H2 (h target f i e k:ℕ) :
  r8 h target f i e (k+3) =
   (I4 h target i e (Nat.shiftRight e 5) (k+2)
    (r8 h target f i e (k+2)).1,
    I7 h target i e (Nat.shiftRight e 5) (k+2)
    (r8 h target f i e (k+2)).1
    (r8 h target f i e (k+2)).2):=by
 rfl
def x1 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List E):List i3 :=
 if e then (if Nat.beq (b4 false c) h then [⟨ls,pz,c⟩] else [])
 else if f then (if o9 h c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i8 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb j:ℕ) (r k:List E) (h:Bool):List i3 :=
 let tt:=if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
       else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))
 if !Nat.beq (Nat.land pz0 f) f then [] else
 if !(if h then j4 l tt ws else j3 tt ws) then [] else
 let x:=if h then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if h then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let laneOnes:=Nat.shiftRight f 5
 let znc:=Nat.xor laneOnes zc
 let zlo:=if h then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if h then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let za0:=Nat.xor zs1 zs0
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=Nat.lor j (b4 d k)
 let baseZ:=Nat.lor other (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) e&&Nat.beq baseZ i &&
   (!(d&&Nat.beq sz e)||(Nat.beq (Nat.lor other zs0) i||Nat.beq (Nat.lor other za0) i))
  then x1 i false (d&&Nat.beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz e&&Nat.beq (Nat.land pza f) f &&
   ((d&&Nat.beq sz e)||Nat.beq (Nat.lor baseZ sa) i) &&
   (!(d&&Nat.beq (Nat.succ sz) e)||u0 i other zs0 za0 a.s0 a.a0)
  then x1 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz e&&Nat.beq (Nat.land pzb f) f &&
   ((d&&Nat.beq sz e)||Nat.beq (Nat.lor baseZ sb) i) &&
   (!(d&&Nat.beq (Nat.succ sz) e)||u0 i other zs0 za0 b.s0 b.a0)
  then x1 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) e&&Nat.beq (Nat.land pzab f) f
  then x1 i (d&&Nat.beq (Nat.succ sz) e) (d&&Nat.beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def i9 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (j:List E) :
  List E->List E->ℕ->List i3
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d6 d b
  let r:=g3 j mid post
  i8 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  i8 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  i9 h i f d e sz ls pz ws a sa j post (b::mid) (Nat.lor pmCut sb)
def h9 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List i3
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d6 d a
  i9 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  h9 h i f d e sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def A5 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List E) (a:E) (h:ℕ) (r k:List E):List i3 :=
 let tt:=Nat.xor i a.tt
 if !x2 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 e) e then [] else
 if !q4 i tt ws then [] else
 let zlo:=Nat.xor j a.lo
 let zhi:=Nat.xor j a.hi
 let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=Nat.lor (Nat.lor h (b4 false k)) a.a0
 (if Nat.ble sz f&&Nat.beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) f&&Nat.beq (Nat.land pza e) e&&Nat.beq (Nat.lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def r4 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List i3
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  A5 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  r4 h i f e sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
def j5 (f h e nk:ℕ) (p:Bool×i3):List (Bool×i3) :=
 let sz:=f9 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b4 false p.2.ws) h then
   (h9 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (h9 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (r4 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j8 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List E) (f:i3->Bool) :
  (x1 i e h ls pz c).any f =
   if e then (Nat.beq (b4 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (o9 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x1;cases e <;> cases h <;> cases Nat.beq (b4 false c) i <;> cases o9 i c <;> simp
lemma G7 (nw a b:E) (f h e:List E) :
  b4 false (nw::a::b::g3 f h e) =
   Nat.lor (a7 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g3,l3,l8,w3,O2,d6,c9,g9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b4 false f).testBit r <;> cases (b4 false h).testBit r <;> cases (b4 false e).testBit r <;> rfl
lemma v8 (nw a:E) (f h e:List E) :
  b4 false (nw::a::g3 f h e) =
   Nat.lor (Nat.lor (Nat.lor (Nat.lor (a7 f) (a7 h)) (a7 e)) nw.s0) a.s0:=by
 simp only [g3,l3,l8,w3,O2,d6,c9,g9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b4 false f).testBit r <;> cases (b4 false h).testBit r <;> cases (b4 false e).testBit r <;> rfl
theorem Lm (p o f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (n:ℕ) (q r i:List E) :
  (Bool.rec (motive:=fun _=>Bool) false
   (D4 o f (Nat.shiftRight f 5) pz m ws a b n (a7 i) q r (p0 i) (Nat.land a.tt b.tt))
   (h7 ls a.tt b.tt (Nat.land a.tt b.tt))) =
  (i8 p o f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 n (g3 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold D4 g5 i8 g3;simp only [Z,c9,j2,N5,l3,j8,Bool.false_and,Bool.false_eq_true,↓reduceIte];have l:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
 have k:Nat.ble (Nat.succ e) e=false:=by
  cases h:Nat.ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:Nat.ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (Nat.land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j3 (Nat.land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        List.any_append,List.any_nil,Bool.or_false,j7,j8]
       cases Nat.beq (Nat.lor (Nat.lor n (b4 false i)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) o <;> simp
theorem Lt (m p f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (o:ℕ) (q r i:List E) :
  (Bool.rec (motive:=fun _=>Bool) false
   (D7 m p f (Nat.shiftRight f 5) pz n ws a b o (a7 i) q r (p0 i) (Nat.lor a.tt b.tt))
   (h7 ls a.tt b.tt (Nat.lor a.tt b.tt))) =
  (i8 m p f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 o (g3 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold D7 g6 i8 g3;simp only [Z,c9,j2,N5,l3,j8,Bool.false_and,Bool.false_eq_true,↓reduceIte];have l:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
 have k:Nat.ble (Nat.succ e) e=false:=by
  cases h:Nat.ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:Nat.ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (Nat.lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j4 m (Nat.lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        List.any_append,List.any_nil,Bool.or_false,j7,j8]
       cases Nat.beq (Nat.lor (Nat.lor o (b4 false i)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) p <;> simp
theorem H4 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  ∀ o j m,
   D8 i n e (Nat.shiftRight e 5) ls pz h ws (p0 o) j m =
    (h9 i n e false f (Nat.succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   l6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     b5 (d5 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (D4 n e (Nat.shiftRight e 5) pz h ws a b k suf0 j l post tt) (h7 ls a.tt b.tt tt))
     (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (D7 i n e (Nat.shiftRight e 5) pz h ws a b k suf0 j l post tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (Nat.lor k b.s0))))
    (p0 o) l k =
   (i9 i n e false f (Nat.succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change b5 (d5 (Nat.land a.tt b.tt) fun tt=>Bool.rec false (D4 n e (Nat.shiftRight e 5) pz h ws a b k (a7 post) j l (p0 post) tt) (h7 ls a.tt b.tt tt))
    (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>Bool.rec false (D7 i n e (Nat.shiftRight e 5) pz h ws a b k (a7 post) j l (p0 post) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [c5,c5,ih];simp only [i9,d6,List.any_append];rw [Bool.or_assoc]
   congr 1
   . rw [Z];simpa only [g3,List.append_assoc] using Lm i n e f ls pz h ws a b k j l post
   . congr 1
     rw [Z];simpa only [g3,List.append_assoc] using Lt i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold D8
  change b5 _ (D8 i n e (Nat.shiftRight e 5) ls pz h ws (p0 rest) (a::j) (Nat.lor m a.s0))=_;rw [c5,ih];simp only [h9,d6,List.any_append]
  congr 1
  exact p a j rest [] m
theorem Y3 (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (x:sz ≤ f) :
  ∀ v l o,
   I1 j q e (Nat.shiftRight e 5) f sz ls pz k ws (p0 v) l o =
    (h9 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:Nat.ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ f;omega)
 have t:Nat.ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:E) (m:ℕ) (l n h:List E),
   (Bool.rec (motive:=fun _=>Bool) false
    (d5 (Nat.sub pz (if i then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d5 (if i then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
       d5 (if i then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
        A6 j q e (Nat.shiftRight e 5) f sz pz k ws i a b m (a7 h) l n (p0 h)
         (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) pz0 zlo zhi)
      (Nat.beq (Nat.land pz0 e) e))
    (h7 ls a.tt b.tt (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt))) =
   (i8 j q e false f sz ls pz ws a b a.s0 b.s0 m (g3 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold A6 g5 g6 i8 g3;simp only [Z,c9,j2,c5,N5,l3,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,Bool.false_eq_true]
  . cases h7 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases j3 (Nat.land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,j7,j8,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases h7 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases j4 j (Nat.lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,j7,j8,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro v;induction v with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro l o
  conv_lhs=>unfold I1
  change b5 _ (I1 j q e (Nat.shiftRight e 5) f sz ls pz k ws (p0 rest) (a::l) (Nat.lor o a.s0))=_;rw [c5,ih];simp only [h9,d6,List.any_append]
  congr 1
  clear ih;have y:∀ p n m,
    l6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      b5
       (d5 (Nat.land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d5 (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d5 (Nat.land a.lo b.lo) fun zlo=>d5 (Nat.land a.hi b.hi) fun zhi =>
            A6 j q e (Nat.shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (b5
       (d5 (Nat.lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d5 (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d5 (Nat.lor a.lo b.lo) fun zlo=>d5 (Nat.lor a.hi b.hi) fun zhi =>
            A6 j q e (Nat.shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::n) (Nat.lor m b.s0))))
     (p0 p) n m =
    (i9 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change b5 (d5 (Nat.land a.tt b.tt) _) (b5 (d5 (Nat.lor a.tt b.tt) _) _)=_;rw [c5,c5,ih2];simp only [i9,d6,List.any_append,List.append_assoc]
    congr 1
    . rw [Z]
      have hF:=r false a b m l n h;simp only [Bool.false_eq_true,↓reduceIte,g3,List.append_assoc] at hF;exact hF
    . congr 1
      rw [Z];have hT:=r true a b m l n h;simp only [Bool.false_eq_true,↓reduceIte,g3,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem O5 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (u:sz ≤ f) (v:e=Nat.ble (Nat.succ sz) f) :
  ∀ q l,
   y2 k o i j ls pz e m ws q l=true ->
    (r4 k o i f sz ls pz ws q l (a7 l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:Nat.ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change b5 _ (y2 k o i j ls pz e m ws post (a::l))=true at h;rw [c5,Bool.or_eq_true] at h;simp only [r4,List.any_append,Bool.or_eq_true]
  rcases h with h1 | h2
  . left
    unfold A5;simp only [Z,c9,j2,c5,l3] at h1
    by_cases hw:Nat.beq (Nat.lor j a.s1) o=true
    . simp only [hw,↓reduceIte,Z,c9] at h1
      by_cases hp:x2 ls a.tt (Nat.xor k a.tt)=true
      . simp only [hp,↓reduceIte,Z,c9] at h1
        by_cases hg:Nat.beq (Nat.land (Nat.sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,Z,c9] at h1
          by_cases hf:q4 k (Nat.xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,Z,c9,j2,c5,l3,Bool.or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
             j7,List.any_cons,List.any_nil,Bool.or_false,p,Bool.true_and,
             ← v,l3,Bool.or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:Nat.beq (Nat.lor (Nat.lor (b4 false l) (b4 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact Bool.and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,Z,c9] at hk
                by_cases n:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,Z,c9] at hk
                  by_cases r:Nat.beq (Nat.lor (Nat.lor (Nat.lor (b4 false l) (b4 false post)) a.a0) a.s0) o=true
                  . simp only [r,↓reduceIte] at hk
                    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,n⟩,r⟩,hk⟩
                  . simp only [r,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have t:a7 (a::l)=Nat.lor (a7 l) a.s0:=by
     change a.s0|||a7 l=a7 l|||a.s0;exact Nat.or_comm _ _
    rw [← t];exact ih (a::l) h2
noncomputable abbrev K7 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (a:E) (pre:List E) (l:d4) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b5 (d5 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)
   (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev T9 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (a:E) (pre:List E) (l:d4) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b5 (Bool.rec (motive:=fun _=>Bool)
    (d5 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
    (b5 (d5 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (d5 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt))
    (Nat.beq b.tt ls)) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))) l mid pm1 pm0
noncomputable abbrev T8 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (a:E) (pre:List E) (l:d4) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b5 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d5 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))
    (d5 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (Nat.beq b.tt ls))
   (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev Q9 (ls:ℕ) (doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (a:E) (pre:List E) (l:d4) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b5 (d5 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
   (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))) l mid pm1 pm0
noncomputable abbrev Q8 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (a:E) (pre:List E) (l:d4) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b5 (Bool.rec (motive:=fun _=>Bool) (d5 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))
   (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev Fk (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (l:d4) (pre:List E) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>b5 (K7 doAnd doOr a pre rest [] pre1 pre0) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0))) l pre pre1 pre0
noncomputable abbrev Fl (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (l:d4) (pre:List E) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   b5 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (T8 ls doAnd doOr a pre rest [] pre1 pre0) (T9 ls doAnd doOr a pre rest [] pre1 pre0) (Nat.ble a.tt ls))
    (K7 doAnd doOr a pre rest [] pre1 pre0) (Nat.beq a.tt ls)) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0))) l pre pre1 pre0
noncomputable abbrev Fm (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool) (l:d4) (pre:List E) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   b5 (Bool.rec (motive:=fun _=>Bool) (Q8 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (Q9 ls doOr a2 pre rest2 [] pre1 pre0) (Nat.ble a2.tt ls))
   (ih (a2::pre) (Nat.lor pre1 a2.s1) (Nat.lor pre0 a2.s0))) l pre pre1 pre0
theorem O4 (v aa n k sz ls pz:ℕ) (t:ℕ->ℕ->List E->Bool) (ws:List E)
  (q u:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool)
  (ab:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h7 ls a.tt b.tt (Nat.land a.tt b.tt)=true ->
   q a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) (Nat.land a.tt b.tt)=true ->
   (i8 v aa n true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 e) (a3 f)) (g3 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (aj:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h7 ls a.tt b.tt (Nat.lor a.tt b.tt)=true ->
   u a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) (Nat.lor a.tt b.tt)=true ->
   (i8 v aa n true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 e) (a3 f)) (g3 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  y1 ls q u (d7 ws)=true ->
   (h9 v aa n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:E) (xs:List E),Nat.lor (a3 xs) x.s1=a3 (x::xs):=fun x xs=>by
  change a3 xs|||x.s1=x.s1|||a3 xs;exact Nat.or_comm _ _
 have r:∀ (x:E) (xs:List E),Nat.lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (a3 e) (a3 f)) b.s1=Nat.lor (a3 e) (a3 (b::f)):=fun e f b=>by
  change (a3 e|||a3 f)|||b.s1=a3 e|||(b.s1|||a3 f);rw [Nat.or_assoc,Nat.or_comm (a3 f) b.s1]
 have o:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (a7 e) (a7 f)) b.s0=Nat.lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s0]
 have i:∀ x y:ℕ,Nat.ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold y1;dsimp only;have ac:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   K7 q u a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true ->
   (i9 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ao h;change b5 (d5 (Nat.land a.tt b.tt) fun tt=>q a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) tt)
    (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>u a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) tt) _)=true at h
   rw [c5,c5,Z,Z,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact ab a b e f post p (m2 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact aj a b e f post p (m2 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) ao h3
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   T9 ls q u a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true ->
   (i9 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change b5 _ _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . simp only [c5,Z,c9] at h1
     by_cases ag:Nat.beq b.tt ls=true
     . simp only [ag,↓reduceIte,Z,Bool.or_eq_true] at h1
       have aq:b.tt=ls:=Nat.beq_eq.mp ag
       rcases h1 with au | ar
       . left;left;exact ab a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl aq)))) au
       . left;right;exact aj a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl aq)))) ar
     . simp only [ag,Bool.false_eq_true,↓reduceIte,Z,c9] at h1
       cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte,Z,c9] at h1
         left;right;exact aj a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have aw:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   T8 ls q u a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true ->
   (i9 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ak h;change b5 _ (b5 _ _)=true at h;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c5,Z,c9] at h1
     by_cases ag:Nat.beq b.tt ls=true
     . simp only [ag,↓reduceIte,Z] at h1
       exact ab a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp ag))))) h1
     . simp only [ag,Bool.false_eq_true,↓reduceIte,Z,c9] at h1
       cases hb1:Nat.ble b.tt ls
       . simp only [hb1,Bool.false_eq_true,↓reduceIte] at h1
         cases hb2:Nat.ble (Nat.land a.tt b.tt) ls
         . simp only [hb2,Bool.false_eq_true,↓reduceIte] at h1
           exact ab a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [Z] at h2;have z:ls < Nat.lor a.tt b.tt:=lt_of_lt_of_le ak (O0 a.tt b.tt);exact aj a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) ak h3
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   Q9 ls u a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true ->
   (i9 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change b5 _ _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . simp only [c5,Z,c9] at h1
     cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte,Z,c9] at h1
       left;right;exact aj a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have an:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   Q8 ls q u a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true ->
   (i9 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ak h;change b5 _ (b5 _ _)=true at h;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c5,Z,c9] at h1
     cases hb1:Nat.ble b.tt ls
     . simp only [hb1,Bool.false_eq_true,↓reduceIte,Z,c9] at h1
       cases hb2:Nat.ble (Nat.land a.tt b.tt) ls
       . simp only [hb2,Bool.false_eq_true,↓reduceIte] at h1
         exact ab a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [Z] at h2;have z:ls < Nat.lor a.tt b.tt:=lt_of_lt_of_le ak (O0 a.tt b.tt);exact aj a b e f post p (m2 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) ak h3
 have ad:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   Fk q u (d7 m) e (a3 e) (a7 e)=true ->
   (h9 v aa n true k sz ls pz ws m e (a3 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p ao h;change b5 _ _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [h9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have af:a3 e=Nat.lor (a3 e) (a3 []):=by change a3 e=a3 e|||0;simp
     have al:a7 e=Nat.lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [af,al] at h1;rw [af];exact ac a e rest [] (by simpa using p) (Or.inl ao) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) ao h2
 have ae:∀ m e,
   ws=e.reverse++m ->
   Fl ls q u (d7 m) e (a3 e) (a7 e)=true ->
   (h9 v aa n true k sz ls pz ws m e (a3 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change b5 _ _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [h9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have af:a3 e=Nat.lor (a3 e) (a3 []):=by change a3 e=a3 e|||0;simp
     have al:a7 e=Nat.lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [af,al] at h1;rw [af];rw [c9] at h1
     by_cases ah:Nat.beq a.tt ls=true
     . simp only [ah,↓reduceIte] at h1
       exact ac a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ah)) h1
     . simp only [ah,Bool.false_eq_true,↓reduceIte] at h1
       rw [c9] at h1
       cases hble:Nat.ble a.tt ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte] at h1
         exact aw a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ai:∀ m e,
   ws=e.reverse++m ->
   Fm ls q u (d7 m) e (a3 e) (a7 e)=true ->
   (h9 v aa n true k sz ls pz ws m e (a3 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change b5 _ _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [h9,d6,c9,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have af:a3 e=Nat.lor (a3 e) (a3 []):=by change a3 e=a3 e|||0;simp
     have al:a7 e=Nat.lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [af,al] at h1;rw [af];rw [c9] at h1
     cases hble:Nat.ble a2.tt ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte] at h1
       exact an a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [c9] at h
 by_cases h0:Nat.beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ad ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,Bool.false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=true at h;rw [c9] at h
    by_cases ah:Nat.beq a.tt ls=true
    . simp only [ah,↓reduceIte] at h;rw [c5,Bool.or_eq_true] at h
      simp only [h9,d6,c9,List.any_append,Bool.or_eq_true]
      rcases h with h1 | h2
      . left
        exact ac a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ah)) h1
      . right
        have ax:a3 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ay:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ap:Nat.lor 0 a.s1=a3 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [← ax,← ay] at h2;rw [ap];exact ai rest [a] rfl h2
    . simp only [ah,Bool.false_eq_true,↓reduceIte] at h
      exact ae (a::rest) [] rfl h
theorem M9 (ab ad p k sz ls pz:ℕ) (z:ℕ->ℕ->List E->Bool) (ws:List E)
  (b2:(ws.map E.tt).Nodup)
  (t aa:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d4->ℕ->Bool)
  (ah:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i8 ab ad p true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 e) (a3 f)) (g3 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (Nat.land a.tt b.tt)=true /\
   t a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) (Nat.land a.tt b.tt)=true)
  (aw:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i8 ab ad p true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 e) (a3 f)) (g3 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (Nat.lor a.tt b.tt)=true /\
   aa a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) (Nat.lor a.tt b.tt)=true) :
  (h9 ab ad p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   y1 ls t aa (d7 ws)=true:=by
 have l:∀ (x:E) (xs:List E),Nat.lor (a3 xs) x.s1=a3 (x::xs):=fun x xs=>by
  change a3 xs|||x.s1=x.s1|||a3 xs;exact Nat.or_comm _ _
 have v:∀ (x:E) (xs:List E),Nat.lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (a3 e) (a3 f)) b.s1=Nat.lor (a3 e) (a3 (b::f)):=fun e f b=>by
  change (a3 e|||a3 f)|||b.s1=a3 e|||(b.s1|||a3 f);rw [Nat.or_assoc,Nat.or_comm (a3 f) b.s1]
 have q:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (a7 e) (a7 f)) b.s0=Nat.lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s0]
 have i:∀ x y:ℕ,y < x->Nat.ble x y=false:=by
  intro x y h;cases hb:Nat.ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold y1;dsimp only;have ai:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (i9 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K7 t aa a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 (d5 (Nat.land a.tt b.tt) fun tt=>t a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) tt)
    (b5 (d5 (Nat.lor a.tt b.tt) fun tt=>aa a b (Nat.lor (a3 e) (a3 f)) (a3 post) (Nat.lor (a7 e) (a7 f)) (a7 post) e f (d7 post) tt) _)=true
   rw [c5,c5,Z,Z,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ah a b e f post u h1).2
   . right;left;simpa only [Z] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls ->
   (i9 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   T9 ls t aa a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r ag h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ _=true;rw [c5,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c5,Z,c9];have ⟨o,ae⟩:=ah a b e f post u h1;have hpor':=(m2 _ _ _ _).mp o;have al:Nat.land a.tt b.tt ≤ ls:=le_trans (N7 a.tt b.tt) ag
     have ba:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr ba,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,ae,true_or,or_true]
   . left
     simp only [c5,Z,c9];have ⟨o,ae⟩:=aw a b e f post u h2
     by_cases aq:Nat.beq b.tt ls=true
     . simp only [aq,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,ae,true_or,or_true]
     . have ac:b.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       have hpor':=(m2 _ _ _ _).mp o;have ak:ls < Nat.lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
       simp only [aq,i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,c9,ae,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r ag h3
 have bc:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (i9 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   T8 ls t aa a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [i9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ (b5 _ _)=true;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c5,Z,c9];have ⟨o,ae⟩:=ah a b e f post u h1
     by_cases aq:Nat.beq b.tt ls=true
     . simp only [aq,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,ae,true_or,or_true]
     . have ac:b.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       have hpor':=(m2 _ _ _ _).mp o;have ak:ls < Nat.land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
       have au:ls < b.tt:=lt_of_lt_of_le ak (X3 a.tt b.tt);simp only [aq,i _ _ au,i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,c9,ae,true_or,or_true]
   . right;left;simpa only [Z] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls->(∀ b ∈ m,b.tt≠ls) ->
   (i9 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   Q9 ls aa a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r ag an h;have ac:b.tt≠ls:=an b (by simp)
   simp only [i9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ _=true;rw [c5,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m2 _ _ _ _).mp (ah a b e f post u h1).1;have al:Nat.land a.tt b.tt ≤ ls:=le_trans (N7 a.tt b.tt) ag
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ac h | omega
   . left
     simp only [c5,Z,c9];have ⟨o,ae⟩:=aw a b e f post u h2;have hpor':=(m2 _ _ _ _).mp o;have ak:ls < Nat.lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
     simp only [i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,c9,ae,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r ag (fun x hx=>an x (by simp [hx])) h3
 have b0:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (i9 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (a3 e) (a3 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   Q8 ls t aa a e (d7 m) f (Nat.lor (a3 e) (a3 f)) (Nat.lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r an h;have ac:b.tt≠ls:=an b (by simp)
   simp only [i9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ (b5 _ _)=true;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c5,Z,c9];have ⟨o,ae⟩:=ah a b e f post u h1;have hpor':=(m2 _ _ _ _).mp o;have ak:ls < Nat.land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
     have au:ls < b.tt:=lt_of_lt_of_le ak (X3 a.tt b.tt);simp only [i _ _ au,i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,Z,c9,ae,true_or,or_true]
   . right;left;simpa only [Z] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>an x (by simp [hx])) h3
 have aj:∀ m e,
   ws=e.reverse++m ->
   (h9 ab ad p true k sz ls pz ws m e (a3 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Fk t aa (d7 m) e (a3 e) (a7 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [h9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ _=true;rw [c5,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ao:a3 e=Nat.lor (a3 e) (a3 []):=by change a3 e=a3 e|||0;simp
     have ax:a7 e=Nat.lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [ao] at h1;rw [ao,ax];exact ai a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have am:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (h9 ab ad p true k sz ls pz ws m e (a3 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Fl ls t aa (d7 m) e (a3 e) (a7 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [h9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ _=true;rw [c5,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ao:a3 e=Nat.lor (a3 e) (a3 []):=by change a3 e=a3 e|||0;simp
     have ax:a7 e=Nat.lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [ao] at h1;rw [ao,ax];rw [c9]
     by_cases ar:Nat.beq a.tt ls=true
     . simp only [ar,↓reduceIte]
       exact ai a e rest [] (by simpa using u) h1
     . simp only [ar,Bool.false_eq_true,↓reduceIte]
       have r:a.tt≠ls:=fun he=>ar (Nat.beq_eq.mpr he)
       cases hble:Nat.ble a.tt ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte]
         exact bc a e rest [] (by simpa using u) n r h1
       . simp only [hble,↓reduceIte]
         exact bb a e rest [] (by simpa using u) n r (Nat.ble_eq.mp hble) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n h2
 have av:∀ m e,
   ws=e.reverse++m ->
   ls≠0->(∀ x ∈ m,x.tt≠ls) ->
   (h9 ab ad p true k sz ls pz ws m e (a3 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Fm ls t aa (d7 m) e (a3 e) (a7 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n an h;have ap:a2.tt≠ls:=an a2 (by simp)
   have af:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>an x (by simp [hx])
   simp only [h9,d6,c9,List.any_append,Bool.or_eq_true] at h;change b5 _ _=true;rw [c5,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ao:a3 e=Nat.lor (a3 e) (a3 []):=by change a3 e=a3 e|||0;simp
     have ax:a7 e=Nat.lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [ao] at h1;rw [ao,ax]
     cases hble:Nat.ble a2.tt ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte]
       exact b0 a2 e rest2 [] (by simpa using u) n ap af h1
     . simp only [hble,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ap (Nat.ble_eq.mp hble) af h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n af h2
 intro h;rw [c9]
 by_cases h0:Nat.beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact aj ws [] rfl h
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=true;rw [c9]
    by_cases ar:Nat.beq a.tt ls=true
    . simp only [ar,↓reduceIte];rw [c5,Bool.or_eq_true]
      simp only [h9,d6,c9,List.any_append,Bool.or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ai a [] rest [] rfl h1
      . right
        have bd:a3 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have be:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b1:Nat.lor 0 a.s1=a3 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ay:a.tt ∉ rest.map E.tt:=(List.nodup_cons.mp b2).1;have af:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ay (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp ar).symm⟩)
        rw [b1] at h2;rw [← bd,← be];exact av rest [a] rfl n af h2
    . simp only [ar,Bool.false_eq_true,↓reduceIte]
      exact am (a::rest) [] rfl n h
abbrev f4 (guard:ℕ) (isOr:Bool) (a b:E):E :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 let lo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let hi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a0:=Nat.xor s1 s0
 let xa:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let yb:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,Nat.xor (Nat.shiftRight guard 5) zc⟩
noncomputable abbrev w6 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 d5 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d5 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    d5 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    d5 (Nat.xor zlo zhi) fun zs1 =>
    d5 (Nat.lor (Nat.lor (a3 pre) (a3 mid)) (a3 post)) fun other1 =>
    d5 (Nat.lor other1 zs1) fun baseZ =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     b5 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.land zlo zs1) fun zs0=>d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pz0 (nw::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (Nat.beq baseZ m60))
     (b5 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.land zlo zs1) fun zs0=>d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pza (nw::a::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (A0 m60 zs0 zs1 za0 a pre mid (d7 post))) (u0 m60 other1 zs0 za0 a.s0 a.a0)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor baseZ a.s1) m60))
     (b5 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.land zlo zs1) fun zs0=>d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pzb (nw::b::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (A0 m60 zs0 zs1 za0 b pre mid (d7 post))) (u0 m60 other1 zs0 za0 b.s0 b.a0)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pzab (nw::a::b::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pzab (nw::a::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (Nat.beq (Nat.land pzab guard) guard)) (Nat.beq (Nat.lor (a7 ws) zs0) m60)) (Nat.beq (Nat.lor (a7 ws) zs1) m60)))))
   (Nat.beq (Nat.land pz0 guard) guard)
noncomputable abbrev w5 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 d5 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d5 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    d5 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    d5 (Nat.xor zlo zhi) fun zs1 =>
    d5 (Nat.land zlo zs1) fun zs0 =>
    d5 (Nat.lor (Nat.lor (Nat.lor (a7 pre) (a7 mid)) (a7 post)) zs0) fun base0 =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     b5 (d5 (Nat.lor (Nat.lor (a3 pre) (a3 mid)) (a3 post)) fun other1=>Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pz0 (nw::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (H5 m60 zs0 zs1 za0 pre mid (d7 post))) (b5 (Nat.beq (Nat.lor other1 zs0) m60) (Nat.beq (Nat.lor other1 za0) m60))) (Nat.beq (Nat.lor other1 zs1) m60))
     (b5 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pza (nw::a::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pzb (nw::b::r)) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor base0 b.s0) m60))))
   (Nat.beq (Nat.land pz0 guard) guard)
noncomputable abbrev w7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 d5 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d5 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    d5 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    d5 (Nat.xor zlo zhi) fun zs1 =>
    d5 (Nat.lor (Nat.lor (Nat.lor (a3 pre) (a3 mid)) (a3 post)) zs1) fun baseZ =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     let mkC (k:E->List E->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.land zlo zs1) fun zs0=>d5 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g5 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>k nw r) (g6 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 mid (f0 (d7 post)) fun m=>d0 pre m fun r=>k nw r) isOr) (Bool.rec (motive:=fun _=>Bool) (j3 tt ws) (j4 cell tt ws) isOr)
     b5 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pz0 (nw::r)) (Nat.beq baseZ m60))
     (b5 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pza (nw::a::r)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor baseZ a.s1) m60))
     (b5 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor baseZ b.s1) m60))
      (d5 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (o9 m60 (nw::a::b::r))) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) (Nat.beq (Nat.land pzab guard) guard)))))
   (Nat.beq (Nat.land pz0 guard) guard)
theorem Pz (o p f e sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (af:Nat.succ sz=e) :
  E8 o p f (Nat.shiftRight f 5) (a7 ws) ls pz m ws (d7 ws)=true ->
   (h9 o p f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have z:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have y:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have x:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ab:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:Nat.beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr af;have a2:Nat.beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:Nat.beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   w6 o p f pz m ws n a b j k i=true ->
   (i8 o p f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 j) (a3 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i t l h
  cases n <;> (
   simp only [w6,Bool.false_eq_true,↓reduceIte] at l h;rw [Z] at h;obtain ⟨ag,h⟩:=f7 h;rw [Z,Z,Z,Z,Z,c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i8
   simp only [Bool.false_eq_true,↓reduceIte,l,ag,Bool.not_true,z,y,x,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k0,List.any_append,j7,j8,Bool.or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     simp only [k0] at hb;rw [Z,Z] at h1
     (first | unfold g5 at h1 | unfold g6 at h1)
     simp only [Z,j2,i4] at h1;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true];left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k0] at hb;rw [Z] at h2
     obtain ⟨ae,h2⟩:=f7 h2;rw [Z,Z] at h2;obtain ⟨u,h2⟩:=f7 h2;simp only [k0] at u;obtain ⟨r,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     (first | unfold g5 at h2 | unfold g6 at h2);simp only [Z,j2,i4] at h2
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true]
     first
     | (have hd:=v6 p (f4 f false a b) a j k (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [hd] at r)
     | (have hd:=v6 p (f4 f true a b) a j k (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [hd] at r)
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k0] at hb;rw [Z] at h3
     obtain ⟨ad,h3⟩:=f7 h3;rw [Z,Z] at h3;obtain ⟨u,h3⟩:=f7 h3;simp only [k0] at u;obtain ⟨r,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     (first | unfold g5 at h3 | unfold g6 at h3);simp only [Z,j2,i4] at h3
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true]
     first
     | (have hd:=v6 p (f4 f false a b) b j k (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [hd] at r)
     | (have hd:=v6 p (f4 f true a b) b j k (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [hd] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ad,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨_,h4⟩:=f7 h4;rw [Z] at h4
     obtain ⟨ac,h4⟩:=f7 h4;rw [Z] at h4;obtain ⟨v,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4;rw [Z] at h4;(first | unfold g5 at h4 | unfold g6 at h4);simp only [Z,j2,i4] at h4
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true]
     first
     | (have hc:=(G7 (f4 f false a b) a b j k i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     | (have hc:=(G7 (f4 f true a b) a b j k i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     right;exact Bool.and_eq_true_iff.mpr ⟨v,Bool.and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 unfold E8;exact O4 o p f e sz ls pz m ws _ _
  (fun a b j k i t l h=>q false a b j k i t l (by simpa only [w6,Z,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b j k i t l h=>q true a b j k i t l (by simpa only [w6,Z,↓reduceIte] using h))
theorem Py (o q f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E) :
  E7 o q f (Nat.shiftRight f 5) ls pz m ws (d7 ws)=true ->
   (h9 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:Nat.ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:Nat.ble (Nat.succ e) e=false:=by cases h:Nat.ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have x:Nat.beq (Nat.succ e) e=false:=by cases h:Nat.beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   w5 o q f pz m ws n a b j k i=true ->
   (i8 o q f true e e ls pz ws a b a.s1 b.s1 (Nat.lor (a3 j) (a3 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [w5,Bool.false_eq_true,↓reduceIte] at l h;rw [Z] at h;obtain ⟨ac,h⟩:=f7 h;rw [Z,Z,Z,Z,Z,c5,c5,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i8;simp only [Bool.false_eq_true,↓reduceIte,l,ac,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k0,List.any_append,List.any_nil,j7,j8,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [Z] at h1;obtain ⟨hb,h1⟩:=f7 h1;simp only [k0] at hb;rw [Z] at h1
     obtain ⟨z,h1⟩:=f7 h1;simp only [k0] at z;obtain ⟨a2,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     (first | unfold g5 at h1 | unfold g6 at h1);simp only [Z,j2,i4] at h1
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j7,j8,Bool.or_eq_true,Bool.or_false]
     first
     | (have hd:=H0 q (f4 f false a b) j k (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [hd] at a2)
     | (have hd:=H0 q (f4 f true a b) j k (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [hd] at a2)
     rw [c5] at z;left;left;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb,z⟩,Bool.and_eq_true_iff.mpr ⟨a2,h1⟩⟩
   . obtain ⟨r,h2⟩:=f7 h2;rw [Z] at h2
     obtain ⟨ab,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [Z] at h2;(first | unfold g5 at h2 | unfold g6 at h2);simp only [Z,j2,i4] at h2
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j7,j8,Bool.or_eq_true,Bool.or_false]
     first
     | (have hc:=(v8 (f4 f false a b) a j k i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(v8 (f4 f true a b) a j k i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨ab,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f7 h3;rw [Z] at h3
     obtain ⟨aa,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [Z] at h3;(first | unfold g5 at h3 | unfold g6 at h3);simp only [Z,j2,i4] at h3
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j7,j8,Bool.or_eq_true,Bool.or_false]
     first
     | (have hc:=(v8 (f4 f false a b) b j k i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(v8 (f4 f true a b) b j k i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact Bool.and_eq_true_iff.mpr ⟨aa,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold E7;exact O4 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [w5,Z,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [w5,Z,↓reduceIte] using h))
theorem Qa (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:Nat.succ sz < e) :
  E9 m q f (Nat.shiftRight f 5) ls pz (Nat.beq (Nat.succ (Nat.succ sz)) e) k ws (d7 ws)=true ->
   (h9 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:Nat.beq (Nat.succ sz) e=false:=by cases h:Nat.beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   h7 ls a.tt b.tt (if l then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   w7 m q f e sz pz k ws l a b n o i=true ->
   (i8 m q f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 n) (a3 o)) (g3 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [w7,Bool.false_eq_true,↓reduceIte] at j h;rw [Z] at h;obtain ⟨aa,h⟩:=f7 h;rw [Z,Z,Z,Z,c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i8
   simp only [Bool.false_eq_true,↓reduceIte,j,aa,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k0,List.any_append,j7,j8,Bool.or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     simp only [k0] at hb;rw [Z,Z] at h1;(first | unfold g5 at h1 | unfold g6 at h1);simp only [Z,j2,i4] at h1;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true]
     left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k0] at hb;rw [Z] at h2;obtain ⟨a2,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     rw [Z,Z] at h2;(first | unfold g5 at h2 | unfold g6 at h2);simp only [Z,j2,i4] at h2;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true]
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a2,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k0] at hb;rw [Z] at h3;obtain ⟨z,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     rw [Z,Z] at h3;(first | unfold g5 at h3 | unfold g6 at h3);simp only [Z,j2,i4] at h3;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true]
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [Z] at h4;obtain ⟨r,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4
     rw [Z,Z] at h4;(first | unfold g5 at h4 | unfold g6 at h4);simp only [Z,j2,i4] at h4;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true];right;rw [Bool.and_eq_true];refine ⟨r,?_⟩
     cases hc:Nat.beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,Bool.false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨ab,h4⟩:=f7 h4;exact Bool.and_eq_true_iff.mpr ⟨ab,h4⟩)
 unfold E9;exact O4 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [w7,Z,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [w7,Z,↓reduceIte] using h))
theorem Ph (i target k j f k2:ℕ) (p:Bool×i3) :
  i5 i target k j f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (q9 target p.2.ws||(j5 i j f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i5 i target k j f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold i5 j5
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,H2];unfold I4;simp only [Z,c5,I6,l3,Bool.or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f7 e;obtain ⟨l,e⟩:=f7 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (f9 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [hsz] at e
       have s:f9 p.2.ws ≤ Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:f9 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Y3 i j f (Nat.succ (Nat.succ (Nat.succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [H4 i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i5 j5
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,H2];unfold I7;simp only [Z,c5,I6,Aa,l3,Bool.or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f7 e;have hle_all:f9 p.2.ws ≤ Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp m
     cases hszT:Nat.beq (f9 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true];have hneT:f9 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:Nat.beq (f9 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [hsz0] at e
         have hne0:f9 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:Nat.beq (Nat.succ (f9 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [hsz1] at e
           rw [Bool.or_eq_true] at e;have hne1:Nat.succ (f9 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:Nat.succ (f9 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Qa i j f (Nat.succ (Nat.succ (Nat.succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact O5 i j f (b4 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [Bool.or_eq_true] at e;have n:Nat.succ (f9 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Pz i j f (Nat.succ (Nat.succ (Nat.succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [l3] using hb)
           . right;exact O5 i j f (b4 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [Bool.or_eq_true] at e;have o:f9 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Py i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=Nat.ble (Nat.succ (f9 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases hb2:Nat.ble (Nat.succ (f9 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact O5 i j f (b4 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f7 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [H4 i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem t6 (i target f l e k2:ℕ) (ps:List (Bool×i3))
  (k:ps.all (fun p=>!q9 target p.2.ws)=true)
  (j:(ps.flatMap (j5 i l e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i5 i target f l e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i5 i target f l e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:q9 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i5 i target f l e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Ph i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (j5 i l e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem v5 (h target f k e k2:ℕ) (rs:List i3)
  (j:rs.all (fun s=>!q9 target s.ws)=true)
  (i:(rs.flatMap (fun s=>j5 h k e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i5 h target f k e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i5 h target f k e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=t6 h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f2 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t9 (h e f k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub f (f2 l)) e) e &&
 Nat.beq (b4 (!Nat.beq l.length (k+1)) l) h &&
 (if Nat.beq l.length k then o9 h l else true)
end FastEval
section Soundness
def E4 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b3 x l ≤ 1/\(b3 x l=1->P l)
structure c4 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p4 pairs w.tt
 hhi:w.hi=p3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:E4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:E4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l7 lanes.length^^^w.c
lemma n9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c4 M pairs lanes w) :
  E4 w.c lanes.length (fun l=>f1 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,o4];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=P6 i f;refine ⟨h1,fun he=>(q7 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma k8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c4 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,o3,o2];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma k9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c4 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,o3,o2];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma r5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c4 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,o3,o2];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Mf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c4 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Qp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c4 M pairs lanes a) (hb:c4 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  c4 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ql]
 . rw [ha.hhi,hb.hhi,Qi]
 . refine ⟨q1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [o4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p5]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨q6 ha.hb.1,fun l hl=>?_⟩
   rw [r6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=I5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p5,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Rj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c4 M pairs lanes a) (hb:c4 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  c4 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Rh]
 . rw [ha.hhi,hb.hhi,Qr]
 . refine ⟨q6 ha.ha.1,fun l hl=>?_⟩
   rw [r6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=I5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [o4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,v9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,v9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Qq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c4 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c4 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Qm (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Qj (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,o3,o2]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D6 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D6 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Ob {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:c4 M pairs lanes a) (hb:c4 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 ≤ b3 pz l)
  (q:∀ l < lanes.length,b3 pz l ≤ 62)
  (m:Bool) :
  (if m then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
   else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:E),c4 M pairs lanes w->∀ l < lanes.length,¬(b3 w.a l=1/\b3 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Y6 (X9 _) (n9 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Y6 (X9 _) (n9 hb).1;have r:a.c < 64^lanes.length:=(n9 ha).1;have hbc_lt:b.c < 64^lanes.length:=(n9 hb).1
 have hadd:=M7 lanes.length pz (a.c&&&b.c) i (q6 r) (fun l hl=>by
  rw [r6];have:=q l hl;have:=((n9 ha).2 l hl).1;have:=((n9 hb).2 l hl).1
  have:=(I5 (by omega:b3 a.c l ≤ 1) (by omega:b3 b.c l ≤ 1)).1;omega)
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true,i1,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=q1 (q6 ha.ha.1) (q6 hb.ha.1);have h:zc < 64^lanes.length:=q1 (q1 ha.ha.1 hb.ha.1) (q6 ha.hb.1);have e:∀ l < lanes.length,b3 d l ≤ 1/\b3 d l+b3 (a.c&&&b.c) l=b3 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Mh h1 h2 h3 h4 h5 h6;have o:b3 a.nc l=1^^^(b3 a.a l|||b3 a.b l):=by
     rw [ha.hnc,ha.hc,I0,G6 _ _ hl,o4]
    have n:b3 b.nc l=1^^^(b3 b.a l|||b3 b.b l):=by
     rw [hb.hnc,hb.hc,I0,G6 _ _ hl,o4]
    have u:b3 a.c l=b3 a.a l|||b3 a.b l:=by rw [ha.hc,o4]
    have t:b3 b.c l=b3 b.a l|||b3 b.b l:=by rw [hb.hc,o4]
    simpa [d,zc,o4,r6,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact X2 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b3 (pz - d) l=b3 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=q1 (q6 ha.hb.1) (q6 hb.hb.1);have h:zc < 64^lanes.length:=q1 (q6 ha.ha.1) (q1 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,b3 d l ≤ 1/\b3 d l+b3 (a.c&&&b.c) l=b3 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Mr h1 h2 h3 h4 h5 h6;have o:b3 a.nc l=1^^^(b3 a.a l|||b3 a.b l):=by
     rw [ha.hnc,ha.hc,I0,G6 _ _ hl,o4]
    have n:b3 b.nc l=1^^^(b3 b.a l|||b3 b.b l):=by
     rw [hb.hnc,hb.hc,I0,G6 _ _ hl,o4]
    have u:b3 a.c l=b3 a.a l|||b3 a.b l:=by rw [ha.hc,o4]
    have t:b3 b.c l=b3 b.a l|||b3 b.b l:=by rw [hb.hc,o4]
    simpa [d,zc,o4,r6,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact X2 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b3 (pz - d) l=b3 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Ko {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c4 M pairs lanes a) (hb:c4 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b3 (a.c&&&b.c) l ≤ b3 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,Bool.false_eq_true,r6,o4]
 . exact Ld h1 h2 h3 h4
 . exact Ln h1 h2 h3 h4
lemma Qe (M p q a b z:ℕ) (hz:z ∈ d8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qo (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f3,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma A7 (M p q a b z:ℕ) (hz:z ∈ d8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Po (M p q a b z:ℕ) (hz:z ∈ d8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma z9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,c4 M pairs lanes w)
  (h:i0 (d8 M) (f3 M) target nu zs (ws.map E.tt).toFinset) :
  b4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ke (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Qe M pairs[r].1 pairs[r].2) (Qo M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [k9 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [k9 (f w hw)] at e;simp [hr] at e
lemma N3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,c4 M pairs lanes w)
  (h:i0 (d8 M) (f3 M) target 0 zs (ws.map E.tt).toFinset) :
  b4 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Kf (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (A7 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k8 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [k8 (f w hw)] at e;simp [hr] at e
lemma x8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,c4 M pairs lanes w)
  (h:i0 (d8 M) (f3 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b4 false ws=2^pairs.length - 1:=by
 have hcard_le:=m1 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [k5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=N2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (A7 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k8 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [k8 (i w hw)] at e;simp [hr] at e
theorem M4 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i0 (d8 M) (f3 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s ai hc
  rcases ai with ⟨s',⟨⟨A,rest,⟨a,b,ak,rfl,hz⟩,n,hs,rfl⟩,q⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,n,hs,rfl⟩,q⟩⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m1 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases k:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases k with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have j:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem p];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=N2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (A7 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases A7 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at k;obtain ⟨i,m⟩:=k
      have aj:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [ak,i]),Finset.card_insert_of_notMem m]
      have j:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem p];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',l,o⟩:=ih nu (insert z rest) q j;have y:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have v:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases ac:z ∈ R'
      . have ab:z ∉ S':=Finset.disjoint_left.mp l ac
        have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ab (he ▸ hu));refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b y),
         e.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu ad
          rcases Finset.mem_insert.mp hu with rfl | ag
          . exact i (e ad)
          . rcases Finset.mem_insert.mp ag with rfl | af
            . exact m (e ad)
            . exact Finset.disjoint_left.mp l (Finset.mem_erase.mp af).2 ad
        . rcases o r hr with ⟨w,hw,aa⟩ | ⟨w,hw,a2⟩
          . by_cases t:w=z
            . subst t
              rcases A7 M pairs[r].1 pairs[r].2 a b w hz aa with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [t,hw],aa⟩
          . exact Or.inr ⟨w,hw,a2⟩
      . by_cases ab:z ∈ S'
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ac (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           f.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b v),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu ae
            rcases Finset.mem_insert.mp hu with rfl | ag
            . exact i (f ae)
            . rcases Finset.mem_insert.mp ag with rfl | af
              . exact m (f ae)
              . exact Finset.disjoint_right.mp l (Finset.mem_erase.mp af).2 ae
          . rcases o r hr with ⟨w,hw,aa⟩ | ⟨w,hw,a2⟩
            . exact Or.inl ⟨w,hw,aa⟩
            . by_cases t:w=z
              . subst t
                rcases Po M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [t,hw],a2⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ac (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ab (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m1 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have aj:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem p];simp only [List.length_cons] at hc;omega
    have ah:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=N2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (A7 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ah,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma W7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List E) (j:∀ w ∈ ws,c4 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  o9 (2^pairs.length - 1) ws=true:=by
 rw [O9,Bool.and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f8 ws
 have q:∀ w ∈ ws,Nat.land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [i1,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,Bool.and_eq_true] at e;have hws0:=e.2;rw [k8 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [Bool.and_eq_true,Bool.not_eq_true'] at hws0
  have h:w.s1.testBit r=true:=by rw [k9 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(f8 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (j w' hw')];simp [hr,f,k]
    have heq:=G9 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (j w' hw')];simp [hr,f,k]
    have heq:=G9 ws r i w hw w' hw' h hw'_s1;rw [← heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,Nat.land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [i1,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,Bool.and_eq_true] at e;have hwa0:=e.2;rw [r5 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [Bool.and_eq_true,Bool.not_eq_true'] at hwa0
  have h:w.s1.testBit r=true:=by rw [k9 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(f8 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (j w' hw')];simp [hr,f,k]
    have heq:=G9 ws r i w hw w' hw' h hw'_s1;rw [← heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (j w' hw')];simp [hr,f,k]
    have heq:=G9 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold B3;rw [Bool.or_eq_true]
   by_cases h1:Nat.land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Lr,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:Nat.beq (Nat.land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold u9;simp only [m,↓reduceIte]
       by_cases n:Nat.beq (Nat.land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [k9 (j w hw)];simp [hr,f,k]
       . simp only [n,Bool.false_eq_true,↓reduceIte];rw [k8 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:Nat.beq (Nat.land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold u9;simp only [n,↓reduceIte]
       by_cases m:Nat.beq (Nat.land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [k9 (j w hw)];simp [hr,f,k]
       . simp only [m,Bool.false_eq_true,↓reduceIte];rw [r5 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(u9 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold u9 at o;split_ifs at o
       . rw [k9 (j w hw)] at o;simp [hr] at o
       . rw [r5 (j w hw)] at o;simp [hr] at o
       . rw [k8 (j w hw)] at o;simp [hr] at o
lemma M8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,c4 M pairs lanes w)
  (h:i0 (d8 M) (f3 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  o9 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=m1 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=x8 hp j i h (Nat.le_refl _) (by omega)
   refine W7 ws i (ws.map E.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [k5,Nat.testBit_two_pow_sub_one] at hbit
   simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [k8 (i w hw)] at e;simp only [hr,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at e
   exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    M4 hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact W7 ws i R S hR hS f m
lemma Ls {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:E} {r:List E} (v:((nw::r).map E.tt).Nodup)
  (t:∀ w ∈ nw::r,c4 M pairs lanes w)
  (h:i0 (d8 M) (f3 M) target nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::r).length=k) :
  (Nat.beq (Nat.lor (b4 true r) nw.s0) (2^pairs.length - 1) ||
   Nat.beq (Nat.lor (b4 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=m1 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=x8 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k5,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [k8 (t w hw)] at j;simp only [hi,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact M4 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,c4 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length ≤ i->(b4 true r).testBit i=false:=fun i hi=>by
  rw [k5];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k9 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [g9,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,Bool.or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [k8 hwf_nw];simp [hi,m,l]
       . left;rw [k5,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k9 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [k5,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k9 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [k8 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [g9,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,Bool.or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [k5,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k9 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [r5 hwf_nw];simp [hi,m,l]
       . left;rw [k5,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k9 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [r5 hwf_nw];simp [hi]
lemma Y1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:E} {r:List E} (v:((nw::kw::r).map E.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,c4 M pairs lanes w)
  (h:i0 (d8 M) (f3 M) target nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::kw::r).length=k) :
  u0 (2^pairs.length - 1) (b4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=m1 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=x8 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k5,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [k8 (q w hw)] at j;simp only [hi,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact M4 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,c4 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length ≤ i->(b4 true r).testBit i=false:=fun i hi=>by
  rw [k5];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k9 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   Nat.lor (Nat.lor (b4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a2 aa ab ac;apply Nat.eq_of_testBit_eq;intro i;rw [g9,g9,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,Bool.or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (aa rfl)
        . left;right;simp only [↓reduceIte,Bool.false_eq_true];rw [k8 hwf_nw];simp [hi,n,m]
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ac rfl)
          . right;simp only [↓reduceIte,Bool.false_eq_true];rw [k8 hwf_kw];simp [hi,n,m]
        . left;left;rw [k5,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [k9 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,Bool.false_eq_true];rw [r5 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a2 rfl)
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,Bool.false_eq_true];rw [r5 hwf_kw];simp [hi,n,m]
          . exact absurd hu (ab rfl)
        . left;left;rw [k5,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [k9 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,Bool.false_eq_true]
    . rw [r5 hwf_nw,r5 hwf_kw];simp [hi]
    . rw [r5 hwf_nw,k8 hwf_kw];simp [hi]
    . rw [k8 hwf_nw,r5 hwf_kw];simp [hi]
    . rw [k8 hwf_nw,k8 hwf_kw];simp [hi]
 unfold u0;simp only [Z,c5,Bool.or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma N4 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (j:(ws.map E.tt).Nodup)
  (h:i0 (d8 M) (f3 M) target nb.toNat zs (ws.map E.tt).toFinset) (t:zs.length ≤ 1) :
  r3 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=G8 j h;simp [r3,c5,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [r3,c5,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [r3,c5,Bool.or_eq_true,Nat.beq_eq,i1];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [r3,c5,Bool.or_eq_true,Nat.beq_eq,g9];right;rw [h1,h2,Nat.or_comm,← he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=G8 j hs';simp only [f3,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [r3,c5,hx,u]
lemma X4 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (bh:(ws.map E.tt).Nodup) (aq:∀ w ∈ ws,w.tt&&&M=w.tt) (bg:target≠0) (bf:target≠M)
  (h:i0 (d8 M) (f3 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  v0 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=N4 bh h h1
   cases ws with
   | nil=>simp [r3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v0,r3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [r3,c5,Bool.or_eq_true,Nat.beq_eq] at hr1;simp only [v0,Z,c5,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [r3] at hr1
 . have ao:zs.length=2:=by omega
   have hcard_ws:=m1 h;rw [List.toFinset_card_of_nodup bh,List.length_map,ao] at hcard_ws
   match zs,ao with
   | [z1,z2],_ =>
    have bn:∃ isU1 isU2 s1 h8,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      o6 (d8 M) (f3 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      o6 (d8 M) (f3 M) isU2 s1 z2 h8/\h8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨h8,⟨ap,ai⟩ | ⟨bp,ap,ai⟩⟩⟩ | ⟨bq,hs1,⟨h8,⟨ap,ai⟩ | ⟨bp,ap,ai⟩⟩⟩⟩
     . exact ⟨false,false,s1,h8,by simp,hs1,ap,ai⟩
     . exact ⟨false,true,s1,h8,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,false,s1,h8,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,true,s1,h8,by cases nb <;> simp at bq bp,hs1,ap,ai⟩
    obtain ⟨isU1,isU2,s1,h8,aa,⟨A1,rest1,s,ba,hs0,rfl⟩,⟨A2,rest2,o,b2,hs1,rfl⟩,ai⟩:=bn;have bl:z2 ∉ rest2:=fun hm=>b2 (hs1 ▸ Finset.mem_union_right _ hm);have bm:rest2=∅:=by
     have hc:=congrArg Finset.card ai;rw [Finset.card_insert_of_notMem bl,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst bm;have hz2g:z2=target:=Finset.singleton_injective (by simpa using ai)
    subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have aj:z1 ∉ rest1:=fun hm=>ba (hs0 ▸ Finset.mem_union_right _ hm);have av:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,av with
    | [x],_,_ =>
     have ak:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,ay,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_left _ (by simp)
      have hb:b ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_left _ (by simp)
      simp only [Finset.mem_singleton] at ha hb;exact ay (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,ah⟩
      have bo:x.tt=a:=(Finset.mem_singleton.mp (ak ▸ Finset.mem_union_left _ (by simp))).symm
      have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have al:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_right _ hu
       simpa [bo] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,ab,rfl,m⟩;have an:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 al;have hu:u=z1\/u=a:=by simpa using an (by simp)
       have hv:v=z1\/v=a:=by simpa using an (by simp)
       have l:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl ab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hza:=j a (bo ▸ aq x (by simp))
       simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
       rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases m.1 with h | h
         . exact bg (h.trans (e ▸ hza.1))
         . exact bf (h.trans (e ▸ hza.2))
       . rcases m.1 with h | h
         . exact bg (h.trans (Nat.and_comm _ _ ▸ e ▸ hza.1))
         . exact bf (h.trans (Nat.or_comm _ _ ▸ e ▸ hza.2))
      | true =>
       cases nb <;> simp at aa
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp bh).1
     have b0:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← b0] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      have ax:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp))
       have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl ay | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have ae:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ah
       rcases ax with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact ah.1
       . rcases ah.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have z:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
        simpa using this
       have a2:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases z with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
          exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
          exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,ac⟩:=a2;simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have am:target=z1&&&w\/target=z1|||w:=by
        rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v0,Z,c5,Bool.or_eq_true,Nat.beq_eq,i1,g9]
       rcases ae with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases am with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at aa
       | true =>
        rcases o with ⟨u,rfl,m⟩
        have b1:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1);have ad:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp m).1;rw [← b1] at h1
         have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
        simp only [v0,Z,c5,Bool.or_eq_true,Nat.beq_eq,i1,g9,p8]
        rcases ae with he | he
        . right;right;right;right;left;exact he.symm.trans ad
        . right;right;right;right;right;left;exact he.symm.trans ad
     | true =>
      cases nb with
      | false=>simp at aa
      | true =>
       cases isU2 with
       | true=>simp at aa
       | false =>
        rcases s with ⟨a,rfl,ah⟩
        rcases o with ⟨u,v,ab,rfl,m⟩
        have bd:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp))
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have z:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
         simpa using this
        have a2:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases z with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
           exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
           exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,ac⟩:=a2;simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have am:target=z1&&&w\/target=z1|||w:=by
         rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v0,Z,c5,Bool.or_eq_true,Nat.beq_eq,i1,g9,p8]
        rcases bd with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso
          have hza:=j x.tt (aq x (by simp))
          rcases am with h | h
          . exact bg (h.trans (e ▸ hza.1))
          . exact bf (h.trans (e ▸ hza.2))
        . rcases am with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases am with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso
          have hza:=j y.tt (aq y (by simp))
          rcases am with h | h
          . exact bg (h.trans (e ▸ hza.1))
          . exact bf (h.trans (e ▸ hza.2))
    | [x,y,w],_,_ =>
     have ar:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp bh;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have az:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have ag:(A1 ∪ rest1).card=3:=by
      rw [← az,Finset.card_insert_of_notMem (by simp [ar.1,ar.2.1]),
        Finset.card_insert_of_notMem (by simp [ar.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have af:rest1.card ≤ 1:=by
       cases isU2
       . rcases o with ⟨u,v,ab,rfl,_⟩
         have bj:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair ab]
         rw [Finset.card_insert_of_notMem aj] at bj;omega
       . rcases o with ⟨u,rfl,_⟩
         have bk:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem aj] at bk;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have bk:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem aj] at bk;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have af:rest1.card=1:=by
        have bj:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair ab]
        rw [Finset.card_insert_of_notMem aj] at bj;omega
       obtain ⟨c,bb⟩:=Finset.card_eq_one.mp af;subst bb;have l:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl ab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have au:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [az];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have be:a≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at ag;have:=Finset.card_insert_le a {b};simp at this;omega
       have bc:b≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at ag;have:=Finset.card_insert_le a {b};simp at this;omega
       have aw:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl ay
         | exact absurd rfl be
         | exact absurd rfl bc
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [d8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ah m;have am:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v0,Z,c5,Bool.or_eq_true,Nat.beq_eq,i1,g9];have bi:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases aw with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases ah.1 with rfl | rfl <;> rcases am with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [← h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def g2 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>b3 w.c l).sum
lemma Kv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:(ws.map E.tt).Nodup) (h:∀ w ∈ ws,c4 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g2 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>f1 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g2]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,c4 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(n9 hwf_w).2 l hl;simp only [g2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have i:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>f1 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f1 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g2 at iht;omega
  . have k:b3 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def o7 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b3 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   k7 (d8 M_l) (f3 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i7 M_l av (w.tt&&&M_l)) /\
   b3 pz l+lb_l+g2 ws l=32+u+k
lemma Le {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List E}
  (h:o7 avM_fn lanes k nu2 pz ws) (hle:e ≤ nu2) :
  o7 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma D3 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d8 p.1) (f3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (a2:(ws.map E.tt).Nodup) (v:∀ w ∈ ws,c4 M pairs lanes w)
  (i:o7 avM_fn lanes k nu pz ws)
  (y:i0 (d8 M) (f3 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [v7 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map E.tt).toFinset,i7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=W0 e n j zs nu (ws.map E.tt).toFinset av y h;have hb_all:=Y0 o s;have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact z (H8 hb_all (by omega) x)
 have hfc:=Kv a2 v hl;omega
lemma Kr {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List E} {a b:E} :
  ∀ (l1 k:List E) (accCut:ℕ) (f:List E) (c:i3),
   (c ∈ i8 j m i d e sz ls pz ws a b (d6 d a) (d6 d b)
      (Nat.lor accCut (b4 d l1)) (g3 l (l1.reverse++k) f) f false \/
    c ∈ i8 j m i d e sz ls pz ws a b (d6 d a) (d6 d b)
      (Nat.lor accCut (b4 d l1)) (g3 l (l1.reverse++k) f) f true) ->
   c ∈ i9 j m i d e sz ls pz ws a (d6 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,i9,List.mem_append,List.reverse_nil,w9,g9,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,i9,List.mem_append];right;apply ih (y::k) (Nat.lor accCut (d6 d y)) f c;simpa [List.reverse_cons,List.append_assoc,l8,g9,Nat.or_assoc] using hc
lemma Ks {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 j:List E) (accCut:ℕ) (l1 e:List E) (c:i3),
   (c ∈ i8 i k h d f sz ls pz ws a b (d6 d a) (d6 d b)
      (Nat.lor (Nat.lor accCut (b4 d l0)) (b4 d l1)) (g3 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ i8 i k h d f sz ls pz ws a b (d6 d a) (d6 d b)
      (Nat.lor (Nat.lor accCut (b4 d l0)) (b4 d l1)) (g3 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ h9 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,h9,List.mem_append,List.reverse_nil,w9,g9,Nat.or_zero] at hc ⊢;left;exact Kr l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,h9,List.mem_append];right;apply ih (y::j) (Nat.lor accCut (d6 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,l8,g9,Nat.or_assoc] using hc
lemma Lx {j k h:ℕ} {e sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 i:List E) (accCut:ℕ) (f:List E) (c:i3),
   c ∈ A5 j k h e sz ls pz ws a (Nat.lor accCut (b4 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ r4 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,r4,List.mem_append,List.reverse_nil,w9,g9,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,r4,List.mem_append];right;apply ih (y::i) (Nat.lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,l8,d6,g9,Nat.or_assoc] using hc
lemma Y7 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):g2 l1 l=g2 l2 l :=
 (hp.map _).sum_eq
lemma Kd {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (j:Bool)
  (i:c4 M pairs lanes a) (m:c4 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ac:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (al:nw.tt ∈ d8 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ae:o7 avM_fn lanes (k+1) nu pz ws)
  (ai:∀ l < lanes.length,32 ≤ b3 pz l)
  (z y:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z,y with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match z,y with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  o7 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l ≤ 62 /\
   b3 pz0 l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l):=by
 have hac_bl:=n9 i;have hbc_bl:=n9 m;have ag:a.c&&&b.c < 64^lanes.length:=q6 hac_bl.1;have ak:nw.c < 64^lanes.length:=by
  rw [ac];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q1 (q1 i.ha.1 m.ha.1) (q6 i.hb.1)
  . exact q1 (q6 i.ha.1) (q1 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,b3 nw.c l ≤ 1:=by
  intro l hl;rw [ac];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,Bool.false_eq_true,r6,o4]
  . exact Mb h1 h2 h3 h4
  . exact Mg h1 h2 h3 h4
 have ad:∀ l < lanes.length,b3 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [r6];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (I5 h1 h2).1
 have hadd:=M7 lanes.length pz (a.c&&&b.c) ae.1 ag (fun l hl=>by
  have:=(ae.2 l hl).1;have:=ad l hl;omega)
 have hsub0:=k4 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 ak (fun l hl=>by
  rw [hadd.2 l hl];have:=ai l hl;have:=t l hl;omega)
 have hcl:=Ko i m j;have e:∀ l < lanes.length,b3 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b3 ((pz+(a.c&&&b.c)) - nw.c) l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ae.2 l hl).1;have h32:=ai l hl;have hcz:=t l hl;have hle_cz:b3 (a.c&&&b.c) l ≤ b3 nw.c l:=by rw [ac];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    k7 (d8 M_l) (f3 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i7 M_l av' (w.tt&&&M_l)) /\
    b3 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,ab,f,ah⟩:=ae.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have aa:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b3 a.c l+b3 b.c l+g2 r l:=by
   rw [Y7 s l];simp only [g2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g2 (nw::r) l=b3 nw.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons]
  have ⟨_,_,af⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:b3 a.c l=0/\b3 b.c l=0
  . rcases X0 av (f a o) (f b n) al with a2 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,W6 ab,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | an | am | ap
        . exact a2
        . rw [an];exact f a o
        . rw [am];exact f b n
        . exact f w (aa w ap)
      . have ar:b3 (a.c&&&b.c) l=0:=by rw [r6,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,W8 ab ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | an | am | ap
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [an];rcases f a o with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [am];rcases f b n with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (aa w ap) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have ar:b3 (a.c&&&b.c) l=0:=by rw [r6,q.1,q.2];rfl
        omega
  . have aq:b3 a.c l=1\/b3 b.c l=1:=by omega
    have a2:i7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases aq with hca | hcb
     . rcases (q7 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p5,h0];left;simp
         . rw [q2,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [q2,h1,Nat.or_comm,v9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (q7 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p5,h0];left;simp
         . rw [q2,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p5,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [q2,h1,v9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,ab,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | an | am | ap
      . exact a2
      . rw [an];exact f a o
      . rw [am];exact f b n
      . exact f w (aa w ap)
    . have hrel:=(Ma hca1 hcb1).2 aq
      rw [r6] at af;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ao:g2 (nw::b::r) l=b3 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ao];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ao:g2 (nw::a::r) l=b3 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ao];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=k4 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ao:g2 (nw::a::b::r) l=b3 a.c l+b3 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ao];omega
lemma Kj {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (ab:c4 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ac:nw.c=a.c)
  (v:nw.tt ∈ f3 M a.tt)
  (s:ws.Perm (a::r))
  (j:o7 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32 ≤ b3 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  o7 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l ≤ 62/\b3 pz0 l=b3 pz l - b3 a.c l):=by
 have hac_bl:=n9 ab;have hsub0:=k4 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    k7 (d8 M_l) (f3 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i7 M_l av' (w.tt&&&M_l)) /\
    b3 (pz - a.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl;have aa:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ad,q,e,ae⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b3 a.c l+g2 r l:=by
   rw [Y7 s l];simp only [g2,List.map_cons,List.sum_cons]
  have hsum_nwr:g2 (nw::r) l=b3 a.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons,ac]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:b3 a.c l=0
  . rcases X1 (t _ aa) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,W6 q,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a2
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a2)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,W9 q ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a2
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [z];rcases e a i with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases e w (o w a2) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b3 a.c l=1:=by omega
    have n:i7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,D6 (t _ aa)]
     rcases (q7 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | z | a2
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a2)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=k4 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g2 (nw::a::r) l=b3 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
lemma Y2 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List E} {e f:ℕ}
  (i:∀ w ∈ ws,c4 M pairs lanes w)
  (hlo:∀ r,pairs.length ≤ r->e.testBit r=false)
  (hhi:∀ r,pairs.length ≤ r->f.testBit r=false)
  (h:Nat.lor (a7 ws) (Nat.land e (Nat.xor e f))=2^pairs.length - 1) :
  Nat.lor (a7 ws) (Nat.xor e f)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [g9,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i1,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_two_pow_sub_one] at hb;simp only [hr,decide_true,Bool.or_eq_true,Bool.and_eq_true] at hb
   rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(a7 ws).testBit r=false:=by
    rw [l3,k5];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k8 (i w hw)];simp [hr]
   have h2:(Nat.xor e f).testBit r=false:=by
    rw [p8,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem N1 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (aa:∀ w ∈ ws,c4 M pairs lanes w)
  (ab:sz ≤ f) (ae:e=Nat.ble (Nat.succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (r4 M (2^pairs.length - 1) i f sz ls pz ws p l (a7 l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    y2 M (2^pairs.length - 1) i (a7 ws) ls pz e m ws p l=true:=by
 have t:Nat.ble sz f=true:=Nat.ble_eq.mpr ab;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [r4,List.any_append,Bool.or_eq_true] at h;change b5 _ (y2 M (2^pairs.length - 1) i (a7 ws) ls pz e m ws post (a::l))=true;rw [c5,Bool.or_eq_true]
  rcases h with h1 | h2
  . left
    unfold A5 at h1
    cases hp':x2 ls a.tt (Nat.xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h1
    cases hg':Nat.beq (Nat.land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h1
    cases hf':q4 M (Nat.xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,List.any_cons,List.any_nil,Bool.or_false,t,Bool.true_and,← ae,l3,Bool.or_eq_true] at h1;simp only [Z,c9,j2,c5,l3]
    have n:Nat.beq (Nat.lor (b4 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=aa a u;have ac:∀ r,pairs.length ≤ r->(b4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,k5,k9 hwf_a];have h1:ws.any (fun w=>(d6 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k8 (aa w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),Nat.lor (Nat.lor (b4 false l) (b4 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/Nat.lor x a.s0=2^pairs.length - 1) ->
       Nat.lor (b4 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [g9,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [← g9,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [← hx] at q;have o:b4 false ws|||a.s1=((b4 false l|||b4 false post)|||a.a0)|||a.s0:=by
         rw [y,w3,O2,l8,← Mf hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,d6,c9]
         cases (b4 false l).testBit j <;> cases (b4 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [o];exact q
      . simp only [hr,decide_false];exact ac r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr
     rcases h1 with hd | hk
     . have hb:=(Bool.and_eq_true_iff.mp hd).1
       exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).2
       exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [n,hp',hg',hf',↓reduceIte];rw [Bool.or_eq_true]
    rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right
      obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp hk;obtain ⟨h2',ad⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ha,z⟩:=Bool.and_eq_true_iff.mp h2';simp only [ha,z,ad,hn,↓reduceIte]
  . right
    have a2:a7 (a::l)=Nat.lor (a7 l) a.s0:=by
     change a.s0|||a7 l=a7 l|||a.s0;exact Nat.or_comm _ _
    rw [← a2] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
theorem Md {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List E->Bool) (ws:List E)
  (aj:(ws.map E.tt).Nodup) (ae:∀ w ∈ ws,c4 M pairs lanes w) (ai:Nat.succ sz=e) :
  (h9 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   E8 M (2^pairs.length - 1) f (Nat.shiftRight f 5) (a7 ws) ls pz o ws (d7 ws)=true:=by
 have aa:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have a2:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have z:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ad:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ac:Nat.beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr ai;have ab:Nat.beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:Nat.beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i8 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 k) (a3 l)) (g3 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   w6 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:c4 M pairs lanes a:=ae a (q ▸ by simp)
  have m:c4 M pairs lanes b:=ae b (q ▸ by simp)
  cases p <;> (
   unfold i8 at h;simp only [Bool.false_eq_true,↓reduceIte,aa,a2,z,ad,ac,ab,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k0] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j3 (Nat.land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true] at h)
   | (
    cases j:h7 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j4 M (Nat.lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true] at h)
   refine ⟨j,?_⟩;simp only [w6,Bool.false_eq_true,↓reduceIte];rw [Z];apply g8 hgd;rw [Z,Z,Z,Z,Z,c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← k0] at hb;apply g8 hb;apply g8 hf;rw [Z,Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨h1'',v⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ah,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨u,hn⟩:=Bool.and_eq_true_iff.mp h2'
     simp only [← k0] at hb;apply g8 hb;rw [Z];apply g8 ah;rw [Z,Z];simp only [← k0] at v;apply g8 v
     first
     | (have hd:=v6 (2^pairs.length - 1) (f4 f false a b) a k l (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [← hd] at u)
     | (have hd:=v6 (2^pairs.length - 1) (f4 f true a b) a k l (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [← hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨h1'',v⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ag,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨u,hn⟩:=Bool.and_eq_true_iff.mp h2'
     simp only [← k0] at hb;apply g8 hb;rw [Z];apply g8 ag;rw [Z,Z];simp only [← k0] at v;apply g8 v
     first
     | (have hd:=v6 (2^pairs.length - 1) (f4 f false a b) b k l (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [← hd] at u)
     | (have hd:=v6 (2^pairs.length - 1) (f4 f true a b) b k l (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [← hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;right;right
     obtain ⟨y,h2'⟩:=Bool.and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (
      have hc:=(G7 (f4 f false a b) a b k l i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← q] at hc;rw [← hc] at x
      have af:Nat.beq (Nat.lor (a7 ws) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Y2 ae
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,Nat.testBit_land,n.hlo,m.hlo,o3,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,Nat.testBit_land,n.hhi,m.hhi,o2,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp x))
      apply g8 af)
     | (
      have hc:=(G7 (f4 f true a b) a b k l i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← q] at hc;rw [← hc] at x
      have af:Nat.beq (Nat.lor (a7 ws) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Y2 ae
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,Nat.testBit_lor,n.hlo,m.hlo,o3,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,Nat.testBit_lor,n.hhi,m.hhi,o2,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp x))
      apply g8 af)
     rw [Z];apply g8 x;rw [Z];apply g8 y;apply g8 hf;rw [Z];(first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn)
 unfold E8;exact M9 M (2^pairs.length - 1) f e sz ls pz o ws aj _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=t false a b k l i q h;exact ⟨hp,by simpa only [w6,Z,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=t true a b k l i q h;exact ⟨hp,by simpa only [w6,Z,↓reduceIte] using hd⟩)
theorem Mc (m q f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (ac:(ws.map E.tt).Nodup) :
  (h9 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   E7 m q f (Nat.shiftRight f 5) ls pz n ws (d7 ws)=true:=by
 have v:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:Nat.ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:Nat.ble (Nat.succ e) e=false:=by cases h:Nat.ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have x:Nat.beq (Nat.succ e) e=false:=by cases h:Nat.beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i8 m q f true e e ls pz ws a b a.s1 b.s1 (Nat.lor (a3 k) (a3 l)) (g3 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   w5 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i8 at h;simp only [Bool.false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k0] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j3 (Nat.land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j7,j8,Bool.or_eq_true,Bool.or_false] at h)
   | (
    cases j:h7 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j4 m (Nat.lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j7,j8,Bool.or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [w5,Bool.false_eq_true,↓reduceIte];rw [Z];apply g8 hgd;rw [Z,Z,Z,Z,Z,c5,c5,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨a2,hn⟩:=Bool.and_eq_true_iff.mp h2';rw [Z];simp only [← k0] at hb;apply g8 hb;rw [Z];simp only [← k0] at z;rw [← c5] at z;apply g8 z
     first
     | (have hd:=H0 q (f4 f false a b) k l (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [← hd] at a2)
     | (have hd:=H0 q (f4 f true a b) k l (d7 i);simp only [f4,Bool.false_eq_true,↓reduceIte,i4] at hd;rw [← hd] at a2)
     apply g8 a2;apply g8 hf;(first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;left
     obtain ⟨ab,h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(v8 (f4 f false a b) a k l i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(v8 (f4 f true a b) a k l i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     apply g8 r;rw [Z];apply g8 ab;apply g8 hf;rw [Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;right
     obtain ⟨aa,h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(v8 (f4 f false a b) b k l i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(v8 (f4 f true a b) b k l i).symm;simp only [f4,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     apply g8 r;rw [Z];apply g8 aa;apply g8 hf;rw [Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn)
 unfold E7;exact M9 m q f e e ls pz n ws ac _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [w5,Z,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [w5,Z,↓reduceIte] using hd⟩)
theorem Me (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (aa:(ws.map E.tt).Nodup) (hsz:Nat.succ sz < e) :
  (h9 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   E9 k q f (Nat.shiftRight f 5) ls pz (Nat.beq (Nat.succ (Nat.succ sz)) e) l ws (d7 ws)=true:=by
 have v:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:Nat.beq (Nat.succ sz) e=false:=by cases h:Nat.beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (i8 k q f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (a3 n) (a3 o)) (g3 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if m then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   w7 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold i8 at h;simp only [Bool.false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k0] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j3 (Nat.land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true] at h)
   | (
    cases i:h7 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j4 k (Nat.lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j7,j8,Bool.or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [w7,Bool.false_eq_true,↓reduceIte];rw [Z];apply g8 hgd;rw [Z,Z,Z,Z,c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← k0] at hb;apply g8 hb;apply g8 hf;rw [Z,Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨a2,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← k0] at hb;apply g8 hb;rw [Z];apply g8 a2;apply g8 hf;rw [Z,Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← k0] at hb;apply g8 hb;rw [Z];apply g8 z;apply g8 hf;rw [Z,Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=Bool.and_eq_true_iff.mp h4
     rw [Z];apply g8 r;apply g8 hf;rw [Z,Z]
     (first | unfold g5 | unfold g6);simp only [Z,j2,i4]
     cases hc:Nat.beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,Bool.false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨ab,hn⟩:=Bool.and_eq_true_iff.mp h2';exact g8 ab hn)
 unfold E9;exact M9 k q f e sz ls pz l ws aa _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [w7,Z,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [w7,Z,↓reduceIte] using hd⟩)
theorem Lz {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:i3)
  (m:(e.ws.map E.tt).Nodup) (l:∀ w ∈ e.ws,c4 M pairs lanes w)
  (o:e.ws.length ≤ k+4) :
  (q9 target e.ws||(j5 M (2^pairs.length - 1) (g1 lanes.length) (k+2) (nb,e)).any
   (fun q=>i5 M target i (2^pairs.length - 1) (g1 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i5 M target i (2^pairs.length - 1) (g1 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have j:Nat.ble (f9 e.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [t0];exact Nat.ble_eq.mpr o
 cases nb
 . unfold i5 j5
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,H2];unfold I4;simp only [Z,c5,c9,I6,l3,j,↓reduceIte,Bool.or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b4 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at f ⊢
       cases hsz:Nat.beq (f9 e.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true]
         have t:f9 e.ws ≤ Nat.succ (k+2):=by
          rw [t0] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Y3 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f9 e.ws) e.ls e.pz _ e.ws t];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [H4 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold i5 j5
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,H2];unfold I7;simp only [Z,c5,c9,I6,Aa,l3,j,↓reduceIte,Bool.or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:Nat.beq (f9 e.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hszT,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at f ⊢
       have n:f9 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [t0] at n
       cases hsz0:Nat.beq (f9 e.ws) (Nat.succ (k+2))
       . simp only [hsz0,↓reduceIte,Bool.false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [t0,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:Nat.beq (Nat.succ (f9 e.ws)) (Nat.succ (k+2))
         . simp only [hsz1,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true]
           have hne1:Nat.succ e.ws.length≠k+3:=fun he=>by rw [t0,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have s:Nat.succ (f9 e.ws) < Nat.succ (k+2):=by rw [t0];omega
           rcases f with hb | hu
           . left;exact Me M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f9 e.ws) e.ls e.pz _ e.ws m s hb
           . right;rw [← l3];exact N1 (g1 lanes.length) (Nat.succ (k+2)) (f9 e.ws) e.ls e.pz true _ e.ws l (by rw [t0];omega) (Nat.ble_eq.mpr (by rw [t0];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,Bool.or_eq_true]
           have p:Nat.succ (f9 e.ws)=Nat.succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [← l3];exact Md (g1 lanes.length) (Nat.succ (k+2)) (f9 e.ws) e.ls e.pz _ e.ws m l p hb
           . right;rw [← l3];exact N1 (g1 lanes.length) (Nat.succ (k+2)) (f9 e.ws) e.ls e.pz true _ e.ws l (by rw [t0];omega) (Nat.ble_eq.mpr (by rw [t0];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,Bool.or_eq_true]
         have r:f9 e.ws=Nat.succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [r] at hb;exact Mc M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws m hb
         . right
           have u:false=Nat.ble (Nat.succ (f9 e.ws)) (Nat.succ (k+2)):=by
            cases hb2:Nat.ble (Nat.succ (f9 e.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [← l3];exact N1 (g1 lanes.length) (Nat.succ (k+2)) (f9 e.ws) e.ls e.pz false _ e.ws l (by omega) u e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:Nat.beq (b4 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [H4 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Oe {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ay:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d8 p.1) (f3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (cj:(ws.map E.tt).Nodup) (ce:∀ w ∈ ws,c4 M pairs lanes w)
  (bm:o7 avM_fn lanes (k+3) nb.toNat pz ws)
  (bb:l5 (d8 M) (f3 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (bk:zs.length ≤ k+3) (dm:ws.map E.tt≠[target]) :
  ∃ (c:i3) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b4 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ h9 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ h9 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ r4 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c4 M pairs lanes w) /\
    o7 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l5 (d8 M) (f3 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=m0 bb
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=G8 cj bb;exact absurd (by simp [hx]) dm
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=g1 lanes.length
  have ba:∀ l < lanes.length,32 ≤ b3 pz l :=
   (v7 lanes.length pz bm.1).mp (D3 ay cj ce bm htr bk)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at bk;omega
  have aj:∀ (cx:ℕ) (rest:Finset ℕ) (htl_tr:i0 (d8 M) (f3 M) target cx zs' (insert z rest))
    (bz c1:Bool) (de cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c4 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (bz=true->cws.length=k+3)->(c1=true->cws.length=k+2) ->
    ⟨de,cpz,cws⟩ ∈ x1 m60 bz c1 de cpz cws:=by
   intro cx rest htl_tr bz c1 de cpz cws hnc n al hT hS;unfold x1;cases bz
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases c1
     . simp
     . have hd:=M8 hp hnc n (al ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=x8 hp hnc n (al ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases bb with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cw,rfl,hz⟩,bd,b1,hs,rfl⟩,y⟩ |
            ⟨dj,⟨A,rest,⟨a_tt,rfl,hz⟩,bd,b1,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m0 y
    have bp:z ∉ rest:=fun hm=>b1 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m1 htl_tr;rw [Finset.card_insert_of_notMem bp] at htr_card;have bf:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cv:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bu,rfl⟩:=List.mem_map.mp bf;obtain ⟨wb,bt,rfl⟩:=List.mem_map.mp cv;have cy:wa≠wb:=fun he=>cw (congrArg E.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:E} {l0 l1 post:List E},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l5 (d8 M) (f3 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c4 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b4 d cws=m60) ->
      ∃ c ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c4 M pairs lanes w) /\
        o7 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l5 (d8 M) (f3 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 post ct bj cm hz' cb ak cu;have htl_tr_out:=m0 ak
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bj];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have am:((a::b::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp cj;have ax:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp am).1 (List.mem_cons_of_mem _ hm);have bs:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).1
     have aq:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp am).1 (by simp [he])
     have cq:ws.length=r.length+2:=by simpa using q.length_eq
     have aa:c4 M pairs lanes a:=ce a (q.mem_iff.mpr (by simp))
     have ap:c4 M pairs lanes b:=ce b (q.mem_iff.mpr (by simp))
     have ao:∀ w ∈ r,c4 M pairs lanes w:=fun w hw=>ce w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have cf:q4 M z ws=true :=
      Y5 hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cs:h7 ls a.tt b.tt z=true:=Qn ls a.tt b.tt z cb;have d1:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,ah⟩:=d1
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let za0:=zs1^^^zs0
     let znc:=l7 lanes.length^^^zc
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ad:c4 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ah;exact Qp aa ap
      . subst ah;exact Rj aa ap
     have ai:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have br:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(q.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← br,← cm]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ax (h ▸ hv);have h2:v≠b.tt:=fun h=>bs (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     let ag:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Kd (nw:=nw) isOr aa ap ah rfl hz' q (Le bm ct) ba e ag;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bo:∃ cws cpz,
       cws=(match e,ag with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,ag with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c4 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have an:z ∉ r.map E.tt:=fun hm=>bp (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (cm ▸ by simp [he])
      have cg:z≠b.tt:=fun he=>b1 (cm ▸ by simp [he])
      cases hka:e <;> cases hkb:ag
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have m:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨an,aq⟩;have ac:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;exact ao w hw,ac,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have m:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cg,an],List.nodup_cons.mpr ⟨bs,aq⟩⟩
        have ac:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact ap;exact ao w hw,ac,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have m:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ax,aq⟩⟩
        have ac:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;exact ao w hw,ac,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have m:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,cg,an],List.nodup_cons.mpr ⟨by simp [hab',ax],List.nodup_cons.mpr ⟨bs,aq⟩⟩⟩
        have ac:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have f:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;rcases List.mem_cons.mp hw with rfl | hw;exact ap;exact ao w hw,ac,f⟩
     obtain ⟨cws,cpz,ae,a2,hnc,n,al,f⟩:=bo;have hstep_inv':o7 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ae,a2];exact hstep_inv
     have o:cpz&&&gd=gd:=D3 ay hnc n hstep_inv' (al ▸ htl_tr_out) hle';have b0:pz0&&&gd=gd:=by
      rw [v7 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(v7 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:b3 cpz l ≤ b3 pz0 l:=by
       rw [a2];have hac_bl:=n9 aa;have hbc_bl:=n9 ap;have dc:∀ j < lanes.length,31 ≤ b3 pz0 j:=by
        intro j hj;have hq:b3 pz0 j+b3 nw.c j=b3 pz j+b3 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=ba j hj
        have:=(n9 ad).2 j hj |>.1
        omega
       cases e <;> cases ag
       . exact le_refl _
       . rw [(k4 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(k4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=k4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=k4 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=dc j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have co:b4 d cws=m60:=cu cws hnc n al;have af:Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post)=b4 d r:=by
      simp [r,w3,Nat.or_assoc]
     have cz:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws a b (d6 d a) (d6 d b)
       (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) r post isOr:=by
      unfold i8;have hpor':h7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah ⊢ <;> simpa [i1,g9,← ah] using cs
      have hfr':(if isOr then j4 M z ws else j3 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
       . exact Ki cf
       . exact Kq cf
      have da:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ay p hp).2.1 (by rw [h0,Nat.and_zero])
      have ca:(if isOr then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
        else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc)))=pz0:=by
       have h1:=Ob da aa ap bm.1 ba (fun l hl=>(bm.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bn:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr b0;simp only [hpor',ca,bn,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have au:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post)) (if d then zs1 else zs0) =
        d6 d nw|||b4 d r:=by
       rw [af,g9,Nat.or_comm];cases d <;> rfl
      have be:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        Nat.xor (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)) (Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b),
        Nat.xor (Nat.shiftRight gd 5) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))⟩:E)=nw:=by
       have dg:gd>>>5=l7 lanes.length:=Lf lanes.length
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah ⊢ <;> simp [nw,ah,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,dg,i1,g9,p8]
      have d2:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [ah]
      have c2:Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
        (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c3:Nat.xor (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))
        (Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bx:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d6 d nw|||b4 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,i1,g9,p8] using au
      rw [be,d2,bx,af,c3,c2];simp only [hfr',Bool.not_true,Bool.false_eq_true,↓reduceIte,List.mem_append]
      cases hka:e <;> cases hkb:ag <;> simp only [hka,hkb] at ae a2
      . subst ae;subst a2
        left;left;left;have ab:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at f;omega)
        have u:Nat.beq (d6 d nw|||b4 d r) m60=true:=by simpa [Nat.beq_eq,l8] using co
        have df:(!(d&&Nat.beq ws.length (k+3))||(Nat.beq (Nat.lor (b4 d r) nw.s0) m60||Nat.beq (Nat.lor (b4 d r) nw.a0) m60))=true:=by
         cases hcd:d&&Nat.beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,ch⟩:=Bool.and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp ch;exact Ls hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,u,df,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc n al (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        left;right;have ab:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (d6 d nw|||b4 d r) (d6 d b)) m60=true:=by
         rw [Nat.beq_eq,g9,← co,l8,l8];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d6 d nw).testBit i <;> cases (b4 d r).testBit i <;> cases (d6 d b).testBit i <;> rfl
        have ck:(!(d&&Nat.beq (Nat.succ ws.length) (k+3))||u0 m60 (b4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&Nat.beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b2⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b2;exact Y1 hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,ar,u,ck,Bool.or_true,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        left;left;right;have ab:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (d6 d nw|||b4 d r) (d6 d a)) m60=true:=by
         rw [Nat.beq_eq,g9,← co,l8,l8];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d6 d nw).testBit i <;> cases (b4 d r).testBit i <;> cases (d6 d a).testBit i <;> rfl
        have ck:(!(d&&Nat.beq (Nat.succ ws.length) (k+3))||u0 m60 (b4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&Nat.beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b2⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b2;exact Y1 hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,ar,u,ck,Bool.or_true,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        right;have ab:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [ab,ar,Bool.and_self,↓reduceIte]
        exact aj nu_out rest htl_tr_out (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have bw:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have cl:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ks l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dh:g3 (l0.reverse++[]) l1.reverse post=r:=by simp [g3,r]
       rw [dh]
       cases isOr
       . exact Or.inl cz
       . exact Or.inr cz
      rwa [← bj] at cl
     exact ⟨⟨z,cpz,cws⟩,bw,zs',hle',hnc,n,hstep_inv',al ▸ ak⟩
    have az:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bd with h0 | hm | dd
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr dd))
    by_cases aw:(!nb||Nat.beq ws.length (k+4))=true
    . have bi:b4 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp aw with cn | bc
       . cases nb with
         | false=>exact N3 hp ce htr
         | true=>simp at cn
       . exact x8 hp cj ce htr bk (Nat.beq_eq.mp bc)
      have t:l5 (d8 M) (f3 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp aw with cn | bc
       . cases nb with
         | false=>simpa using y
         | true=>simp at cn
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bc
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup cj,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d3:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bp];omega
         exact Kl y d3
      have av:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c4 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b4 false cws=m60:=fun cws _ n al =>
       N3 hp n (al ▸ m0 t)
      obtain ⟨l0,l1,post,bj | bj⟩:=Ab bu bt cy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bj hs hz az t av
        exact ⟨c,false,by simp [aw,bi,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bj (by rw [hs,Finset.pair_comm]) (Z8 M wa.tt wb.tt ▸ hz) (by tauto) t av
        exact ⟨c,false,by simp [aw,bi,hc,m60,gd],rest_ex⟩
    . have dk:nb=true:=by
       cases nb with
       | false=>simp at aw
       | true=>rfl
      subst dk;have bh:Nat.beq ws.length (k+4)=false:=by
       cases hb:Nat.beq ws.length (k+4)
       . rfl
       . exfalso;exact aw (by simp [hb])
      obtain ⟨l0,l1,post,bj | bj⟩:=Ab bu bt cy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bj hs hz az y (fun _ _ n al=>z9 hp n (al ▸ htl_tr))
        exact ⟨c,true,by simp [bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bj (by rw [hs,Finset.pair_comm]) (Z8 M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n al=>z9 hp n (al ▸ htl_tr))
        exact ⟨c,true,by simp [bh,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at dj
    | true =>
     have t:l5 (d8 M) (f3 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m0 t;have bp:z ∉ rest:=fun hm=>b1 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m1 htl_tr0;rw [Finset.card_insert_of_notMem bp] at htr_card
     have bf:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ci,rfl⟩:=List.mem_map.mp bf;have hz_props:=Finset.mem_filter.mp hz;have bl:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have cp:ws.length ≤ k+3:=by
      rw [← List.length_map E.tt,← List.toFinset_card_of_nodup cj,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have cf:q4 M z ws=true :=
      Y5 hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cr:x2 ls a.tt z=true:=Px ls a.tt z (by
      rcases bd with h0 | hm | dd
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dd))
     obtain ⟨l0,post,bj⟩:=List.append_of_mem ci
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bj];exact List.perm_middle
     have bv:((a::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp cj;have ax:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp bv).1;have aq:(r.map E.tt).Nodup:=(List.nodup_cons.mp bv).2;have cq:ws.length=r.length+1:=by simpa using q.length_eq
     have aa:c4 M pairs lanes a:=ce a ci;have ao:∀ w ∈ r,c4 M pairs lanes w:=fun w hw=>ce w (q.mem_iff.mpr (by simp [hw]))
     let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ad:c4 M pairs lanes nw:=by
      subst bl;exact Qq (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ay p h).1) aa
     have ai:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have br:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp [(q.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← br,← hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have db:v≠a.tt:=fun h=>ax (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 db
        . exact ⟨hr,db⟩
      . rintro ⟨hv,db⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 db
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     have hli:=Kj (nw:=nw) (fun p h=>(ay p h).1) aa bl rfl hz q bm ba e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have an:z ∉ r.map E.tt:=fun hm=>bp (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map E.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨an,aq⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ax,aq⟩⟩
     have n:∀ w ∈ cws,c4 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ad;exact ao w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;exact ao w hw
     have al:(cws.map E.tt).toFinset=insert z rest:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
        constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
        constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have f:cws.length ≤ k+3:=by
      rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,al,Finset.card_insert_of_notMem bp];omega
     have o:cpz&&&gd=gd:=D3 ay m n hstep_inv (al ▸ htl_tr0) hle';have b0:(pz - a.c)&&&gd=gd:=by
      rw [v7 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(v7 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=n9 aa
        have hsa:=k4 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=ba j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bq:b4 false cws=m60:=N3 hp n (al ▸ htl_tr0);have af:Nat.lor (Nat.lor 0 (b4 false l0)) (b4 false post)=b4 false r:=by
      simp [r,w3]
     have dl:⟨z,cpz,cws⟩ ∈ A5 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b4 false l0)) r post:=by
      unfold A5;have hpor':x2 ls a.tt (Nat.xor M a.tt)=true:=by simpa [p8,← bl] using cr
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr b0;have hfr':q4 M (Nat.xor M a.tt) ws=true:=by simpa [p8,← bl] using cf
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append];have be:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp [nw,bl,p8]
      have au:Nat.lor (Nat.lor (Nat.lor 0 (b4 false l0)) (b4 false post)) a.a0 =
        d6 false nw|||b4 false r:=by
       rw [af,g9,Nat.or_comm];rfl
      rw [be,au,show Nat.xor M a.tt=z from bl.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at m n al f o bq ⊢
      . left
        have ab:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr cp;have u:Nat.beq (d6 false nw|||b4 false r) m60=true:=by simpa [Nat.beq_eq,l8] using bq
        simp [ab,u]
      . right
        have ab:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (d6 false nw|||b4 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g9,← bq,l8,l8];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((d6 false nw).testBit i||(b4 false r).testBit i||(d6 false a).testBit i) =
             ((d6 false nw).testBit i||((d6 false a).testBit i||(b4 false r).testBit i))
         cases (d6 false nw).testBit i <;> cases (b4 false r).testBit i <;> cases (d6 false a).testBit i <;> rfl
        simp only [ab,ar,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cd:⟨z,cpz,cws⟩ ∈ r4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have cl:⟨z,cpz,cws⟩ ∈ r4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Lx l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dl
      rwa [← bj] at cl
     have cc:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cc,cd,m60,gd],zs',hle',m,n,hstep_inv,al ▸ t⟩
theorem X8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d8 p.1) (f3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c4 M pairs lanes w) ->
   o7 avM_fn lanes k nb.toNat pz ws ->
   l5 (d8 M) (f3 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   i5 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have a2:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst a2;obtain ⟨x,rfl,hx⟩:=G8 h e
  cases nb <;> simp [i5,r8,x3,Z6,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold i5 r8;simp only [x3,Bool.false_eq_true,↓reduceIte];exact N4 h (m0 e) f
   . unfold i5 r8;simp only [x3,↓reduceIte];exact N4 h (m0 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h s _ e f
    cases nb
    . unfold i5 r8;simp only [x3,Bool.false_eq_true,↓reduceIte];exact X4 h (fun w hw=>(s w hw).sub) z y (m0 e) f
    . unfold i5 r8;simp only [x3,↓reduceIte];exact X4 h (fun w hw=>(s w hw).sub) z y (m0 e) f
   | succ k =>
    intro nb ls pz zs ws h s v e f;have m:ws.length ≤ k+4:=by
     have hc:=m1 (m0 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    apply Lz (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h s m
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [Z6,hg]
    . right
      obtain ⟨c,nb',l,zs',hle',hnc,q,j,i⟩:=Oe hp t h s v e f hg;unfold j5;simp only [t0]
      by_cases o:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [o,↓reduceIte] at l ⊢
        obtain ⟨n,rfl,u⟩:=l;have r:Nat.beq (b4 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr n;simp only [r,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,u,ih false c.ls c.pz zs' c.ws hnc q j i hle'⟩
      . simp only [o,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at l ⊢
        rcases l with ⟨rfl,u⟩ | ⟨rfl,aa⟩
        . left;exact ⟨c,u,ih true c.ls c.pz zs' c.ws hnc q j i hle'⟩
        . right;exact ⟨c,aa,ih false c.ls c.pz zs' c.ws hnc q j i hle'⟩
def u5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*u5 tt rest
def u6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*u6 tt rest
lemma Ky (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E4 (u5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [u5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold u5;have e:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m5];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*u5 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,i1] using he
    | succ l =>
     rw [m4];have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*u5 tt rest)/64 =
       u5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Kz (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E4 (u6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [u6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold u6;have e:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m5];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*u6 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,i1] using he
    | succ l =>
     rw [m4];have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*u6 tt rest)/64 =
       u6 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (j:∀ w ∈ ws,c4 M pairs lanes w) (f:ws.length ≤ 63) :
  f2 ws < 64^lanes.length /\
  ∀ l < lanes.length,b3 (f2 ws) l=g2 ws l/\g2 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f2,g2,I3],by simp [g2]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,c4 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [List.length_cons] at f;omega)
  have hc_bl:=n9 hwf_w;have hadd:=M7 lanes.length w.c (f2 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [List.length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change b3 (w.c+f2 rest) l=b3 w.c l+g2 rest l /\
   b3 w.c l+g2 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i2:ℕ:=36
def a5:ℕ:=68719476735
def g0:ℕ:=5340740645
lemma Pp:a5=2^i2 - 1:=by decide +kernel
lemma w4 (r:ℕ):a5.testBit r=decide (r < i2):=by
 rw [Pp,Nat.testBit_two_pow_sub_one]
def Ac:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Sn (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v2:List (List Bool):=Ac.map Sn
def Y:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def T6 (M:ℕ):Finset ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c0 (M k:ℕ):Prop:=¬ j0 (d8 M) (f3 M) (g0&&&M) k 1 (T6 M)
def B2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (p4 pairs w.tt)&&Nat.beq w.hi (p3 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a0 (Nat.xor w.s1 w.s0) &&
 Nat.beq w.a (u5 w.tt lanes)&&Nat.beq w.b (u6 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)&&Nat.beq w.nc (Nat.xor (l7 lanes.length) w.c)
def C8 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=p4 pairs w
 let hi:=p3 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a0:=Nat.xor s1 s0
 let a:=u5 w lanes
 let b:=u6 w lanes
 let c:=Nat.lor a b
 let nc:=Nat.xor (l7 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then q8 xs acc else q8 xs (x::acc)
lemma I2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:B2 M pairs lanes w=true):c4 M pairs lanes w:=by
 unfold B2 at h;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,i1,g9,p8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Ky w.tt lanes
 . rw [hb];exact Kz w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f6 (E:List (List Bool)) (i:ℕ):ℕ:=t4 (E.map fun w=>w.getD i false)
theorem Mi (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem r7 (E:List (List Bool)) (i r:ℕ) :
  (f6 E i).testBit r=(E.getD r []).getD i false:=by
 rw [f6,P1,Mi]
theorem P5 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem P4 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Mk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Mj {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Z4 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem P7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f6 (E.map (fun w=>step w g)) i=f6 E i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [r7,r7,Z4]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Mk (by rw [hl _ (P5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [P4 (Nat.le_of_not_lt h)]
theorem Og {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):f6 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [r7,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (P5 h)];exact hi)
 . rw [P4 (Nat.le_of_not_lt h)];rfl
theorem Qd {E:List (List Bool)} (hN:E.length=i2) (i r:ℕ) (hr:i2 ≤ r) :
  (f6 E i).testBit r=false:=by
 rw [r7,P4 (by omega)];rfl
lemma Z9 {x:ℕ} (hx:∀ r,i2 ≤ r->x.testBit r=false):x&&&a5=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,w4]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Ad {x:ℕ} (hx:∀ r,i2 ≤ r->x.testBit r=false):x|||a5=a5:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,w4]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def P8 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem u8 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (i2 ≤ r->z.testBit r=false)) :
  f6 (E.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [r7,Z4]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Mj (w:=E.getD r []) (g:=g)
   rw [hl _ (P5 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Af:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def r9 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Af g.op).length
lemma Ka (C:Circuit):r9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold r9 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Oi {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i2) (av:Finset ℕ) (e:∀ i,i7 a5 av (f6 E i))
  (g:Gate) (hg:P8 g) :
  ∃ z,(i7 a5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d8 a5 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f3 a5 a)) /\
   f6 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Qd hN;have l:∀ r,i2 ≤ r->a5.testBit r=false:=fun r hr=>by rw [w4];simp;omega
 have hmk':∀ r,r < i2->a5.testBit r=true:=fun r hr=>by rw [w4];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨a5,Or.inl (Or.inr (Or.inl rfl)),u8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),u8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a5,Or.inl (Or.inr (Or.inl rfl)),u8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f6 E i,Or.inl (e i),u8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [r7,GateOp.eval],hi i r⟩
  . refine ⟨f6 E i,Or.inl (e i),u8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [r7,GateOp.eval],hi i r⟩
  . refine ⟨a5^^^f6 E i,?_,u8 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a5^^^f6 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a5^^^f6 E i=a5
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f6 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f6 E i&&&f6 E j,?_,u8 hl hN _ _ ?_⟩
    . by_cases k:f6 E i&&&f6 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f6 E i&&&f6 E j=a5
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Z9 (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Z9 (hi i)];exact e i
            . by_cases he:f6 E i=f6 E j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r7,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f6 E i|||f6 E j,?_,u8 hl hN _ _ ?_⟩
    . by_cases k:f6 E i|||f6 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f6 E i|||f6 E j=a5
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Ad (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Ad (hi i)] at f;exact absurd rfl f
            . by_cases he:f6 E i=f6 E j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r7,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a5^^^f6 E i,?_,u8 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a5^^^f6 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a5^^^f6 E i=a5
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f6 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def E5 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Pi (gs:List Gate) :
  ∀ E,E5 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [E5]
 | cons g gs ih=>intro E;show E5 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Pj (gs:List Gate) (hg:∀ g ∈ gs,P8 g)
  (p:g0≠0) (n:g0≠a5) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=i2 ->
   (∀ i,i7 a5 av (f6 E i))->∀ o,f6 (E5 gs E) o=g0 ->
   j0 (d8 a5) (f3 a5) g0 gs.length (r9 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L E av hl hN e o ho;obtain ⟨z,hz,h⟩:=Oi hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 m]
  have hN':(E.map (fun w=>step w g)).length=i2:=by simp [hN]
  have f:r9 gs ≤ r9 (g::gs):=by
   unfold r9;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i7 a5 av (f6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [P7 hl g hi];exact e i
    exact Or.inl (x9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i7 a5 (insert z av) (f6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [P7 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     x9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i7 a5 (insert z av) (f6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [P7 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:r9 (g::gs)=r9 gs+1:=by
     unfold r9;rw [List.filter_cons,if_pos (by simp [Af,k])];simp
    have j:r9 (g::gs) - 1=r9 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Rk:v2.length=i2:=by decide +kernel
lemma Ae:∀ w ∈ v2,w.length=12:=by decide +kernel
lemma D2:g0≠0/\g0≠a5/\g0&&&a5=g0:=by decide +kernel
lemma Qh:(List.range 12).all (fun i =>
 let x:=f6 v2 i
 Nat.beq x 0||Nat.beq x a5||(Y.map (fun u=>Nat.land u a5)).contains x)=true:=by decide +kernel
lemma Qg:t4 (Ac.map (fun p=>(5340740645:ℕ).testBit (6*p.1.val+p.2.val)))=g0:=by decide +kernel
def H7 (i j w:Nat):Nat :=
 G5 (Nat.pow 2 i) fun pi=>G5 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (Nat.xor w (Nat.lor pi pj)) w (Bool.beq (Nat.beq (Nat.land w pi) 0) (Nat.beq (Nat.land w pj) 0))
lemma lT (i j w:Nat):H7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold H7;rw [x3,x3,J5,J5];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Lj (i j w k:Nat) :
  (H7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [lT]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k6:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>H7 i j (k6 xs w)
def O3:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (O3 xs)
theorem D1 (xs:List (Nat×Nat)) (w k:Nat) :
  (k6 xs w).testBit k=w.testBit (O3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Lj i j _ k).trans (ih _)
theorem Lh (xs:List (Nat×Nat)):Function.Injective (k6 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(O3 xs).surjective k;simpa only [D1] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Lg (xs:List (Nat×Nat)) (a b:Nat) :
  k6 xs (a&&&b)=k6 xs a&&&k6 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D1,Nat.testBit_land]
theorem Lp (xs:List (Nat×Nat)) (a b:Nat) :
  k6 xs (a|||b)=k6 xs a|||k6 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D1,Nat.testBit_lor]
theorem Li (xs:List (Nat×Nat)) (a b:Nat) :
  k6 xs (a^^^b)=k6 xs a^^^k6 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D1,Nat.testBit_xor]
theorem La (xs:List (Nat×Nat)):k6 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [D1]
theorem Km (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j0 (d8 m) (f3 m) g k nu s ->
  j0 (d8 (k6 xs m)) (f3 (k6 xs m))
   (k6 xs g) k nu (s.image (k6 xs)):=by
 let f:=k6 xs
 have fi:Function.Injective f:=Lh xs;have z0:f 0=0:=La xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨j,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Lg xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Lp xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Li xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j6 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j0 (d8 M) (f3 M) (g0&&&M) k 1 (j6 M A)
def x0:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x0 xs (am/2) else x0 xs (am/2)
def B (am:ℕ):List ℕ:=x0 Y am
theorem Lc {M k:ℕ} (h:c0 M k):N M Y k:=h
theorem X5 {M k:ℕ} (h:N M Y k):c0 M k:=h
theorem Pm {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j6 M A ⊆ j6 M A':=by
 intro x hx;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem W3 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (A3 hb (Pm h))
theorem Kt {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 W3 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem H6 (L:List ℕ):∀ (am a:ℕ),a ∈ x0 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x0] at ha
 | cons x xs ih =>
  intro am a ha;simp only [x0] at ha;split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Kc (am:ℕ) {M k:ℕ} (h:c0 M k):N M (B am) k :=
 W3 (fun a ha=>H6 Y am a ha) h
def X (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ j6 M A->(∀ r ∈ e,r&&&M ∈ S) ->
  ¬ l5 (d8 M) (f3 M) (g0&&&M) 1 0 zs S
theorem M3 {M K:ℕ} {A:List ℕ} (h:X M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Lo hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Ly (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def E6 (M:ℕ) (e:List ℕ) (l:List E):Bool :=
 e.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def j1 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=r0 M target (List.range i2)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (q8 raw []).map (C8 pairs lanes)
def u4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ):Bool :=
 let pairs:=r0 M target (List.range i2)
 Nat.beq (Nat.land M a5) M &&
 Nat.beq target (Nat.land g0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (j9 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land g0 p.1) 0&&!Nat.beq (Nat.land g0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (e.map E.tt).Nodup &&
 e.all (B2 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map E.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a1 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r0 M target (List.range i2)
 Nat.beq (Nat.land M a5) M &&
 Nat.beq target (Nat.land g0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (j9 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land g0 p.1) 0&&!Nat.beq (Nat.land g0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Lu (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ) :
  u4 M target ngoal m60 guard binit K lanes e A =
   (a1 M target ngoal m60 guard binit K lanes &&
   decide (e.map E.tt).Nodup &&
   e.all (B2 M (r0 M target (List.range i2)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Y9:∀ (xs e:List ℕ) (y:ℕ),y ∈ q8 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [q8]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [q8,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [q8,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Lv:∀ (xs e:List ℕ),e.Nodup->(q8 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [q8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [q8,if_pos hc];exact ih e h
  . rw [q8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Sm (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C8 pairs lanes w).tt=w:=rfl
theorem Pg (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (C8 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Sm]
theorem Z7 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (j1 M target lanes A).map E.tt =
   q8 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Pg _ _ _
theorem Oh {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  B2 M pairs lanes (C8 pairs lanes y)=true:=by
 unfold B2 C8;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Z5 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ j1 M target lanes A) :
  ∃ x ∈ A,w=C8 (r0 M target (List.range i2)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [j1,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Y9 _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem O1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target ngoal m60 guard binit K lanes=true) :
  u4 M target ngoal m60 guard binit K lanes (j1 M target lanes A) A=true:=by
 rw [Lu,h,Bool.true_and];simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Z7];exact Lv _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Z5 hw;exact Oh (by rw [i1,i1,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((j1 M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [Z7]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Y9 _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Z5 hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Pn ha hl
theorem Lb {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:X M A K req'):X M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Jw {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  X M A K req:=by
 intro zs S f hS _ e;exact h (A3 (H8 (W1 (m0 e)) f (le_refl 1)) hS)
theorem Y8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (ah:u4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (an:∀ l ∈ inpw.sublists.filter (fun l=>E6 M req l&&t9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ l5 (d8 M) (f3 M) target 1 0 zs (l.map E.tt).toFinset) :
  X M A K req:=by
 unfold u4 at ah;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ah
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ah
 have bf:target≠0:=fun he=>by simp [he] at ht0_b
 have be:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i2)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O6 M target (List.range i2)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d8 p.1) (f3 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a2,ax⟩,htp1⟩,av⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=g0&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a2]
  refine ⟨a2,?_,?_,av,?_⟩
  . rw [t];intro he;simp [he] at ax
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j am ay y;rw [← i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map E.tt).Nodup:=by
  have ar:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact hnd_inpw.sublist ar
 have f:∀ w ∈ l,c4 M pairs lanes w:=fun w hw =>
  I2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have ag:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bc⟩,rfl⟩;exact bc
  . intro b1
    have hx_av:=am b1;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,ba,b2⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 ba
    . exact absurd h1 b2
    . obtain ⟨w,ap,af⟩:=List.mem_map.mp o
      exact ⟨w,⟨ap,af.symm ▸ b1⟩,af⟩
 have hpor':l5 (d8 M) (f3 M) target 1 0 zs (l.map E.tt).toFinset:=ag ▸ y;have htr':=m0 hpor';have ae:l.length ≤ K+1:=by
  have:=m1 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=H1 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=E0 f (by omega)
 have hsub_bi:=k4 lanes.length (j9 K lanes) (f2 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have al:o7 (fun M'=>j6 M' A) lanes K 1 (binit - f2 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ac:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,aq⟩:=List.mem_map.mp (hsub_inpw w ac);have bb:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← aq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [bb]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have au:(binit - f2 l)&&&guard=guard:=by
  rw [hguard];exact D3 (avM_fn:=fun M'=>j6 M' A) s v f al htr' j
 have bm:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=z9 k f htr';rw [hl,w9] at h1;have aj:0 < pairs.length:=by
     have az:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply bf;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,Nat.testBit_land,aw,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,w4] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,ab,Bool.and_false]
     have b0:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply be;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i2
      . by_cases ab:M.testBit b=true
        . have bd:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [bd,ab]
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,Nat.testBit_land,aw,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,w4] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,ab,Bool.and_false]
     obtain ⟨p,av,bk,bj⟩:=az;obtain ⟨q,bi,bh,bg⟩:=b0;have o:(p,q) ∈ pairs:=by
      simp only [pairs,N6,D9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨av,bk,bj⟩,q,⟨bi,bh,bg⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt aj) (by decide)
    omega
  . rfl
 have bl:t9 m60 guard binit K l=true:=by
  unfold t9;simp only [bm,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,i1];refine ⟨⟨⟨ae,au⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact z9 k f htr'
    . simp only [Bool.not_true];exact x8 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact M8 k v f htr' j h
    . rfl
 have ai:E6 M req l=true:=by
  simp only [E6,List.all_eq_true,i1,List.contains_iff_mem];intro r hr;have hrS:=ay r hr;rw [← ag] at hrS;exact List.mem_toFinset.mp hrS
 have ad:l ∈ inpw.sublists.filter (fun l=>E6 M req l&&t9 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨ak,by simp [ai,bl]⟩
 exact an l ad zs j hpor'
theorem Kn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (af:u4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ad:t9 m60 guard binit K inpw=true ->
   !i5 M target ngoal m60 guard K true 0 (Nat.sub binit (f2 inpw)) inpw=true) :
  X M A K A:=by
 unfold u4 at af;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at af
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=af
 have ax:target≠0:=fun he=>by simp [he] at ht0_b
 have aw:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i2)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O6 M target (List.range i2)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d8 p.1) (f3 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ap⟩,htp1⟩,an⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=g0&&&p.1:=by
   rw [k,Nat.and_assoc,Nat.and_comm M p.1,z]
  refine ⟨z,?_,?_,an,?_⟩
  . rw [t];intro he;simp [he] at ap
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have o:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S m ah aq v;rw [← k] at v
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have al:l=inpw:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have hru:=aq u s;rw [y] at hru;exact decide_eq_true hru
 have f:∀ w ∈ inpw,c4 M pairs lanes w:=fun w hw=>I2 (hwf_inpw w hw);have ak:(inpw.map E.tt).toFinset=S:=by
  rw [← al]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b1⟩,rfl⟩;exact b1
  . intro av
    have hx_av:=ah av;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,az,ay⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 az
    . exact absurd h1 ay
    . obtain ⟨w,aj,ae⟩:=List.mem_map.mp r
      exact ⟨w,⟨aj,ae.symm ▸ av⟩,ae⟩
 have hpor':l5 (d8 M) (f3 M) target 1 0 zs (inpw.map E.tt).toFinset:=ak ▸ v;have htr':=m0 hpor';have ac:inpw.length ≤ K+1:=by
  have:=m1 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=H1 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=E0 f (by omega)
 have hsub_bi:=k4 lanes.length (j9 K lanes) (f2 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a2:o7 (fun M'=>j6 M' A) lanes K 1 (binit - f2 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have b0:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [b0]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have am:(binit - f2 inpw)&&&guard=guard:=by
  rw [hguard];exact D3 (avM_fn:=fun M'=>j6 M' A) j hnd_inpw f a2 htr' m
 have bg:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=z9 i f htr';rw [hl,w9] at h1;have ag:0 < pairs.length:=by
     have ar:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ax;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,Nat.testBit_land,ao,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,w4] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,ab,Bool.and_false]
     have au:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i2
      . by_cases ab:M.testBit b=true
        . have b2:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [b2,ab]
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,Nat.testBit_land,ao,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,w4] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,ab,Bool.and_false]
     obtain ⟨p,an,be,bd⟩:=ar;obtain ⟨q,bc,bb,ba⟩:=au;have r:(p,q) ∈ pairs:=by
      simp only [pairs,N6,D9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨an,be,bd⟩,q,⟨bc,bb,ba⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ag) (by decide)
    omega
  . rfl
 have bf:t9 m60 guard binit K inpw=true:=by
  unfold t9;simp only [bg,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,i1];refine ⟨⟨⟨ac,am⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact z9 i f htr'
    . simp only [Bool.not_true];exact x8 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact M8 i hnd_inpw f htr' m h
    . rfl
 have h1:=X8 (avM_fn:=fun M'=>j6 M' A) ax aw i j K true 0
  (binit - f2 inpw) zs inpw hnd_inpw f a2 hpor' m
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=ad bf;change !i5 M target ngoal m60 guard K true 0 (binit - f2 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Kg {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:([⟨0,Nat.sub binit (f2 (j1 M target lanes A)),j1 M target lanes A⟩]:List i3).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K A :=
 Kn (O1 f) hL (fun _=>by simpa using e)
theorem Kp {K m:ℕ}
  (f:Y.all (fun x=>(Nat.land x a5==x)&&(x != 0)&&(x != a5))=true)
  (h:X a5 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ l5 (d8 a5) (f3 a5) g0 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&a5=x/\x≠0/\x≠a5:=by
  have hp:=List.all_eq_true.mp f x (H6 Y m x hx);simpa [Bool.and_eq_true,i1,and_assoc] using hp
 have ht:g0&&&a5=g0:=D2.2.2;rw [← ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem a8 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Kt h h'
theorem b6 (am:ℕ) {M k:ℕ} (h:c0 M k):N M (B am) k:=Kc am h
theorem b7 {M k:ℕ} (h:c0 M k):N M Y k:=h
theorem e6 {M k:ℕ} (h:N M Y k):c0 M k:=h
theorem e4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=Ly w hA h1 h2
theorem e3 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:X M A K req'):X M A K req:=Lb e h
theorem q5 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):X M A K req:=Jw req h
theorem n7 {M K:ℕ} {A:List ℕ} (h:X M A K []):N M A K:=M3 h
theorem i6 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem n8 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=i6 (i6 (i6 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=n8 (i6 (i6 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=n8 (i6 h)
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=n8 h
def I9 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma V9 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ I9 M A<->x ∈ j6 M A:=by
 simp only [I9,j6,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,i1]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (k6 xs M) M' &&
 Nat.beq (k6 xs (Nat.land g0 M)) (Nat.land g0 M') &&
 (I9 M A).all (fun x=>(I9 M' A').contains (k6 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at e;simp only [Bool.and_eq_true,Nat.beq_eq,i1,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Km xs M (g0&&&M) k 1 (j6 M A) hb;rw [hM,hT] at hb';apply h;apply A3 hb';intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact V9.mp (h12 x (V9.mpr hx))
lemma N9:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(x0 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold x0;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (H6 xs (m/2) x f),N9 xs (m/2) e.2⟩
  . exact N9 xs (m/2) e.2
def e5 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a5) M_sub &&
 !Nat.beq (Nat.land g0 M_sub) 0 &&
 !Nat.beq (Nat.land g0 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>f1 M_sub u)).length+K_sub)
theorem e8 {M_sub K_sub K m:ℕ}
  (r:Y.all (fun x=>(Nat.land x a5==x)&&(x != 0)&&(x != a5))=true)
  (aa:Y.Nodup)
  (e:e5 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  X a5 (B m) K (B m):=by
 unfold e5 at e;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a2:g0&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:g0&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:g0&&&a5=g0:=D2.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&a5=x/\x≠0/\x≠a5:=by
  have hp:=List.all_eq_true.mp r x (H6 Y m x hx);simpa [Bool.and_eq_true,i1,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=m0 o;have k:∀ t ∈ (B m).toFinset,i7 M_sub (j6 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,ab⟩:=W0 n a2 z zs 1 (B m).toFinset (j6 M_sub (B m)) htr k;have s:(B m).Nodup:=N9 Y m aa;have i:((B m).toFinset.filter (fun w=>f1 M_sub w=true)) =
   ((B m).filter (fun w=>f1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f1 M_sub w=true)).card =
   ((B m).filter (fun w=>f1 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc ≤ K_sub:=by omega
 exact hL (H8 ab f (le_refl 1))
def A4 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List i3
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List i3) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List i3) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (o9 f l) (Nat.beq len K))
       (Nat.beq (b4 false l) f)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List i3) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List i3)
       (Bool.rec (motive:=fun _=>List i3) []
        (A4 f e K h M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) f))
       []
       (h.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List i3) []
       (G5 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List i3) []
         (G5 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List i3) []
           (A4 f e K h M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) f))
         (Nat.beq (Nat.land pz' e) e))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def l4 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List E):List i3 :=
 A4 j f K i M e (B4 true e) 0 h 0 []
lemma Of (l1 l2:List E):f2 (l1++l2)=f2 l1+f2 l2:=by
 induction l1 with
 | nil=>simp [f2]
 | cons w ws ih=>change w.c+f2 (ws++l2)=(w.c+f2 ws)+f2 l2;omega
lemma Pk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c4 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,o3,o2];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma M5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (e:∀ w ∈ ws,c4 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b4 d ws).testBit r=false:=by
 rw [k5];simp only [List.any_eq_false];intro w hw;have h1:=Pk (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma W2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:∀ w ∈ ws,c4 M pairs lanes w) (h:b4 false ws=2^pairs.length - 1) :
  b4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k5,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k5,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at e
   exact e.2
 . have i:pairs.length ≤ r:=by omega
   rw [M5 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma V7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,c4 M pairs lanes w) (f:∀ w ∈ ws,c4 M pairs lanes w)
  (e:b4 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b4 true l1) (b4 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((b4 true l1)|||(b4 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,w3,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [k5,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(b4 true ws).testBit r=true:=by
      rw [k5,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length ≤ r:=by omega
   rw [M5 h r j,M5 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Kx {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List E} (h:∀ w ∈ p,c4 M pairs lanes w) (j:∀ w ∈ q,c4 M pairs lanes w)
  (l:(p++q).length ≤ K+1)
  (hg:(j9 K lanes - f2 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (j9 K lanes - f2 p)&&&g1 lanes.length=g1 lanes.length:=by
 have hbi:=H1 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,c4 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=E0 i (by omega)
 have hsc_p:=E0 h (by simp at l;omega)
 have hsub_pq:=k4 lanes.length (j9 K lanes) (f2 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=k4 lanes.length (j9 K lanes) (f2 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [v7 lanes.length _ hsub_pq.1] at hg;rw [v7 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g2 p idx ≤ g2 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g2]
  | cons w ws ih=>simp only [List.cons_append,g2];exact Nat.add_le_add_left ih _
 omega
lemma V8 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ap:List ℕ}
  (ar:K ≤ 15) (ah:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c4 M pairs lanes w) ->
   E6 M ap (acc.reverse++l2)=true ->
   t9 (2^pairs.length - 1) (g1 lanes.length) (j9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j9 K lanes - f2 (acc.reverse++l2),acc.reverse++l2⟩:i3) ∈
    A4 (2^pairs.length - 1) (g1 lanes.length) K ap M ws (B4 true ws)
     acc.length (j9 K lanes - f2 acc.reverse) (b4 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold t9 at z;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i1] at z;obtain ⟨⟨⟨⟨av,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at av
   | cons _ _=>rfl
  have ao:b4 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact W2 n hnc
  unfold A4;have ag:(!acc.isEmpty&&Nat.beq (b4 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,ao]
  have af:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (o9 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (b4 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c9,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c9,↓reduceIte]
       have aq:acc.length=K:=Nat.beq_eq.mp h2;simp [aq] at hdj;exact hdj
   . simp only [c9,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [ag];change (⟨0,j9 K lanes - f2 acc.reverse,acc.reverse⟩:i3) ∈
   Bool.rec (motive:=fun _=>List i3) [] [⟨0,j9 K lanes - f2 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (o9 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (b4 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [af];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a2 n aa z;have f:∀ x ∈ acc.reverse,c4 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have aj:c4 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self))
  have i:∀ x ∈ ws,c4 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have ak:∀ x ∈ acc.reverse++l2,c4 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold t9 at hok_u;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i1] at hok_u;have h:b4 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact W2 ak hnc
  rw [Od true (w::ws)];unfold A4;simp only [List.mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ap.any (fun r=>Nat.beq (Nat.land r M) w.tt)=false:=by
    cases hr_any:ap.any (fun r=>Nat.beq (Nat.land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,al,am⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp aa r al;rw [List.contains_iff_mem] at hreq_all;have ab:Nat.land r M=w.tt:=Nat.beq_eq.mp am;rw [ab] at hreq_all
      rw [List.map_append,List.nodup_append] at a2;obtain ⟨hnd1,ai,an⟩:=a2;rw [List.map_cons,List.nodup_cons] at ai;rw [List.map_append,List.mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact an w.tt u w.tt (List.mem_cons_self) rfl
      . exact ai.1 ((List.Sublist.map E.tt hsub').subset y)
   have j:Nat.lor (b4 true acc.reverse) (b4 true ws)=2^pairs.length - 1 :=
    V7 hsub' f i h
   simp only [q,j,Nat.beq_refl,c9,Bool.false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a2.sublist (o.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c4 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | au
    . exact f x ha
    . exact i x au
   exact ih acc l2 hsub' hnd' hwf' aa z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:Nat.ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ad:f2 (w::acc).reverse=f2 acc.reverse+w.c:=by
    rw [List.reverse_cons,Of];change f2 acc.reverse+(w.c+0)=_;omega
   have ae:Nat.sub (j9 K lanes - f2 acc.reverse) w.c =
     j9 K lanes - f2 (w::acc).reverse:=by
    rw [ad];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,c4 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact aj
   have hwf_l2':∀ x ∈ l2',c4 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j9 K lanes - f2 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Kx ar ah k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:Nat.lor (b4 true acc.reverse) w.s1=b4 true (w::acc).reverse:=by
    rw [List.reverse_cons,w3];change (b4 true acc.reverse)|||w.s1=(b4 true acc.reverse)|||(w.s1|||0);simp
   have j:Nat.lor (b4 true (w::acc).reverse) (b4 true ws)=2^pairs.length - 1:=by
    apply V7 hsub' k i;rw [l];exact h
   simp only [m,c9,↓reduceIte,x3,ae,i1,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a2
   have hwf':∀ x ∈ (w::acc).reverse++ws,c4 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact aa) (by rw [l];exact z)
   simpa [l] using hres
theorem Lq {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (t:u4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ac:(l4 m60 guard binit K req M inpw).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K req:=by
 have hchk0:=t;unfold u4 at t;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,af⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have al:target≠0:=fun he=>by simp [he] at ht0_b
 have ak:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i2)
 have aa:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O6 M target (List.range i2)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d8 p.1) (f3 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ah⟩,htp1⟩,am⟩,_⟩:=k p hp;have j:target&&&p.1=g0&&&p.1:=by
   rw [af,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,am,?_⟩
  . rw [j];intro he;simp [he] at ah
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,c4 M pairs lanes w:=fun w hw=>I2 (hwf_inpw w hw);apply Y8 hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a2,ag⟩:=Bool.and_eq_true _ _ ▸ v;have q:(⟨0,binit - f2 l,l⟩:i3) ∈ l4 m60 guard binit K req M inpw:=by
  unfold l4;rw [hm60,hguard,hbinit];have h1:=V8 hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a2) (by simpa [hm60,hguard,hbinit] using ag)
  simpa [f2,b4] using h1
 have x:∀ w ∈ l,c4 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map E.tt).Nodup:=hnd_inpw.sublist (h.map E.tt);have htr':=m0 hpor';have hcard_l:l.length ≤ K+1:=by
  have:=m1 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=H1 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=E0 x (by omega)
 have hsub_bi:=k4 lanes.length (j9 K lanes) (f2 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ab:o7 (fun M'=>j6 M' A) lanes K 1 (binit - f2 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ad,ae⟩:=List.mem_map.mp (hsub_inpw w (h.subset hw));have ai:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← ae,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ai]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,ad,rfl⟩),h0,h1⟩))
 have h1:=X8 (avM_fn:=fun M'=>j6 M' A) al ak aa i K true 0
  (binit - f2 l) zs l y x ab hpor' z
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=List.all_eq_true.mp ac ⟨0,binit - f2 l,l⟩ q;change !i5 M target ngoal m60 guard K true 0 (binit - f2 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem e0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(l4 m60 guard binit K req M (j1 M target lanes A)).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K req :=
 Lq (O1 f) hL e
theorem b9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(l4 m60 guard binit K [] M (j1 M target lanes A)).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 M3 (e0 f hL e)
theorem q0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,c0 p.1 (p.2 - 1))
  (e:(l4 m60 guard binit K [] M (j1 M target lanes Y)).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  c0 M K :=
 X5 (b9 f (fun p hp=>Lc (hL p hp)) e)
theorem Kb {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List E}
  (hI:e=j1 M target lanes A)
  (h:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (f:([⟨0,Nat.sub binit (f2 e),e⟩]:List i3).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K A:=by
 subst hI;exact Kg h hL f
theorem N0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {f:List E}
  (hI:f=j1 M target lanes A)
  (h:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(l4 m60 guard binit K req M f).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K req:=by
 subst hI;exact e0 h hL e
theorem H3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List E}
  (hI:f=j1 M target lanes A)
  (h:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(l4 m60 guard binit K [] M f).all
   (fun s=>!i5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K:=by
 subst hI;exact b9 h hL e
noncomputable abbrev v3 (cell target ngoal m60 guard k:ℕ) (s:i3):Bool :=
 !i5 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev t8 (cell target ngoal m60 guard k:ℕ) (q:Bool×i3):Bool :=
 !i5 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (l4 M60 GD BI K req M (j1 M T L A)).all (v3 M T NG M60 GD K)
theorem Ms {K m60 ngoal:ℕ} {n:List ℕ}
  (v:a1 a5 g0 ngoal m60 0 0 K []=true)
  (q:Y.all (fun x=>(Nat.land x a5==x)&&(x != 0)&&(x != a5))=true)
  (u:(l4 m60 0 0 K [] a5 (j1 a5 g0 [] Y)).all
   (fun s=>n.any (fun m=>s.ws.map E.tt==B m))=true)
  (t:∀ m ∈ n,X a5 (B m) K (B m)) :
  c0 a5 K:=by
 have hchkA:=O1 (A:=Y) v;have hchk0:=hchkA;unfold u4 at hchkA;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=r0 a5 g0 (List.range i2)
 have j:∀ w ∈ j1 a5 g0 [] Y,c4 a5 pairs [] w :=
  fun w hw=>I2 (hwf_inpw w hw)
 apply X5;apply M3;apply Y8 hchk0 a4;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (j1 a5 g0 [] Y):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=Bool.and_eq_true _ _ ▸ k;have i:(⟨0,0 - f2 l,l⟩:i3) ∈
   l4 m60 0 0 K [] a5 (j1 a5 g0 [] Y):=by
  unfold l4;have h1:=V8 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (j1 a5 g0 [] Y) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,g1,j9] using r)
  rw [hm60];simpa [f2,b4,g1,j9] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - f2 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Kp q (t m hm) zs hz hp
abbrev Jl:=187245
abbrev Ml:=87381
abbrev Nl:=218157901
abbrev Ol:=755161965
abbrev Rl:=48318569325
abbrev Sl:=7633633735
abbrev Tl:=6124992
abbrev Ul:=654313959
abbrev Vl:=38654707968
abbrev Wl:=40349206885
abbrev Xl:=50331651
abbrev Yl:=41439725990
abbrev Zl:=29127
abbrev em:=38168166435
abbrev fm:=42530245095
abbrev gm:=4932503589
abbrev im:=37597741506
abbrev jm:=34905131040
abbrev km:=1056964608
abbrev lm:=4363141380
abbrev mm:=133152
abbrev nm:=67645734912
abbrev pm:=2181570690
abbrev qm:=1090785345
abbrev rm:=49073359725
abbrev tm:=91542
abbrev um:=688036416
abbrev vm:=100687878
abbrev wm:=369190294
abbrev xm:=10117158
abbrev ym:=10383399
abbrev zm:=49073544045
abbrev Am:=5033170981
abbrev Bm:=44040373064
abbrev Cm:=142971416741920
abbrev Dm:=258048
abbrev Em:=545392672
abbrev Gm:=158118
abbrev Hm:=224694
abbrev Im:=14377014
abbrev Jm:=13634816
abbrev Mm:=12582960
abbrev Nm:=9439488
abbrev Om:=1597440
abbrev Rm:=9439524
abbrev Tm:=13312050
abbrev Um:=10119552
abbrev Vm:=10119590
abbrev Wm:=203889
abbrev Xm:=212211
abbrev Ym:=13847860
abbrev Zm:=14380470
abbrev dn:=5319716
abbrev en:=9060754
abbrev fn:=17452565520
abbrev gn:=13581555
abbrev jn:=14114165
abbrev kn:=14646775
abbrev ln:=66521915261
abbrev nn:=8726282760
abbrev pn:=68719476735
abbrev qn:=5340740645
abbrev rn:=63378736090
abbrev sn:=117469639
abbrev tn:=385971671
abbrev vn:=369177605
abbrev wn:=16794066
abbrev xn:=654473703
abbrev yn:=352408917
abbrev zn:=922975735
abbrev An:=906050597
abbrev Bn:=16925138
abbrev Cn:=869219571
abbrev Dn:=956538489
abbrev En:=1005567739
abbrev Fn:=1057226751
abbrev Gn:=56908537205
abbrev Hn:=59056029175
abbrev rl:=0x7ffffffff
abbrev sl:=0xfffff
abbrev ul:=0xffffffffffffffff
abbrev vl:=0xfffffffff
abbrev wl:=0x50a4c83811011413410814015c11c1441
abbrev xl:=0x7ffffffffffffffffffffffff
abbrev yl:=0x2ca207144404444342381
abbrev zl:=0x58a4473875c72074c7142
abbrev Al:=0x58c0801402c02804003405c01803800402001004401c0500
abbrev Bl:=0x7fffffffffffffff
abbrev Cl:=0xfffffffffffffffffffffffffffffffffffffff
abbrev Dl:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev El:=0x75c6992ca207144404444342381300
abbrev Gl:=0x3052854441840813413811c12014002c0
abbrev Hl:=0xffffffffffffffffffffffff
abbrev Il:=0x7fffffffffffffffffffffffffffffffffff
abbrev Ok:=B 4095
abbrev Qk:=B 3583
abbrev Sk:=B 3551
abbrev Tk:=B 3581
abbrev Uk:=B 4093
abbrev Vk:=B 3071
abbrev Wk:=B 4031
abbrev Xk:=B 3967
abbrev Yk:=B 4063
abbrev Zk:=B 4094
abbrev el:=B 2047
abbrev fl:=B 3839
abbrev gl:=B 4079
abbrev il:=B 3579
abbrev jl:=B 3582
abbrev kl:=B 4029
abbrev ll:=B 3567
abbrev ml:=B 4087
abbrev nl:=B 4091
abbrev ol:=B 3965
abbrev pl:=B 3837
abbrev ql:=B 3069
abbrev Nk:=[(755161965,9),(49073359725,9),(49073541165,9),(48318566445,7),(47244643116,5),(218103821,5),(687865897,5),(183084,4)]
abbrev Jk:List (ℕ×ℕ):=[]
abbrev aF (x:ℕ):=O (U x)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa:(((((((a1 45771 12289 33482 0x3ffff 0 0 3 Jk)&&(aF 0x3c32430803404401802000401403003801c02c0 183084 45771 Ok Ok))&&(a1 Jl 6181 181064 rl 32 34 6 [(183084,4)]))&&(Qk.all (fun a=>Ok.contains a)))&&((((a1 Ml 70661 16720 sl 0 0 5 Jk)&&(a1 120669 70661 50008 rl 32 32 6 [(Ml,6)]))&&(aF 0x68a40a6ca3c8604183302 Nl 120669 Ok Ok))&&(a1 Ol 738203685 16958280 ul 2080 2145 8 [(Jl,7),(Nl,7)])))&&((((aF 0x8493c97864462068063062c68c6386140080 48318566445 Jl Qk Qk)&&(a1 Rl 4294973477 44023595848 0xfffffffffffffff 32 33 8 [(48318566445,7)]))&&(Sk.all (fun a=>Qk.contains a)))&&(aF 0x80b30b8493c97884488c6386140080 Rl Rl Tk Sk)))&&((((aF 0x2466064418010811411c13c17c13817812010c12c0640300680 Sl Jl Uk Qk)&&(a1 Tl 5583872 541120 rl 0 0 5 Jk))&&(aF 0x7566124d26525126921c62063400803000403801404002c0280 Ul Tl Ok Ok))&&(a1 1105 1025 80 0xf 0 0 3 Jk)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ja:(((((((aF 0x2001002c02808c0180800 Vl 1105 Uk Vk)&&(aF 0x8d17ce78c3cc80c6020c26421c0200180240740140680 42530245056 Jl Wk Qk))&&(aF 0x75250b80b34b2063866062800804006803001405808c04c07801c0 Wl Tl Ok Ok))&&(aF 0x181601101280640 Xl 1105 Wk Vk))&&((((aF 0x8d178c38c7cc3cc80c2472060c1080 41875933671 Jl Xk Qk)&&(aF 0x69050b80b34b3021424827425828c24c27c21c2202382642282181 Yl Tl Ok Ok))&&(aF 0x64a606101 Xl 1105 Xk Vk))&&(a1 112347 78849 33498 rl 0 0 5 Jk)))&&((((aF 0x64a2043c47c41c42446041810c1081301681401801341781 Sl 112347 Ok Ok)&&(a1 Zl 12293 16834 sl 0 0 4 Jk))&&(aF 0x1423027821c26423818c11816013407c0200740 em Zl Ok Ok))&&(aF 0x2001808002808c01002c0 Vl 1105 Yk Vk)))&&((((a1 Ul 637536293 16777666 rl 0 0 7 Jk)&&(aF 0x1427426822c06408c06002000407801801c0800 Wl Ul Zk el))&&(aF 0x75a8082c88c87c7786142 42530242599 Ul fl el))&&(aF 0x8d864b6852017c0180800 Yl Ul gl el)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ob:(((((((aF 0x1c6206340640080300600040380680 117440967 Zl Ok Ok)&&(aF 0x8ce1403007c02000401802c0340800080 40802191782 Zl Ok Ok))&&(aF 0x8ce6011811c17413017812012c0340800080680 40349206848 Zl Ok Ok))&&(a1 fm gm im ul 8521760 9320675 8 [(117440967,5),(40802191782,5),(em,5),(40349206848,5)]))&&((((a1 fm gm im ul 32 32 8 [(Ul,8)])&&(Ok.all (fun a=>a==jm||el.contains a)))&&(a1 fm gm im ul 32 32 8 [(Yl,8)]))&&(Ok.all (fun a=>a==km||gl.contains a))))&&((((a1 fm gm im ul 32 32 8 [(42530242599,8)])&&(Ok.all (fun a=>a==lm||fl.contains a)))&&(a1 fm gm im ul 32 32 8 [(Wl,8)]))&&(Ok.all (fun a=>a==63||Zk.contains a))))&&((((a1 fm gm im ul mm 149730 8 [(Sl,6),(em,5),(Vl,4)])&&(Yk.all (fun a=>Ok.contains a)))&&(Ok.all (fun a=>a==nm||Yk.contains a)))&&(a1 fm gm im ul mm 149665 8 [(41875933671,7),(Yl,6),(Xl,4)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:(((((((Xk.all (fun a=>Ok.contains a))&&(Ok.all (fun a=>a==pm||Xk.contains a)))&&(a1 fm gm im ul mm 149665 8 [(42530245056,7),(Wl,6),(Xl,4)]))&&(Wk.all (fun a=>Ok.contains a)))&&((((Ok.all (fun a=>a==qm||Wk.contains a))&&(a1 fm gm im ul mm 149665 8 [(Sl,7),(Ul,6),(Vl,4)]))&&(Uk.all (fun a=>Ok.contains a)))&&(Ok.all (fun a=>a==4032||Uk.contains a))))&&((((aF 0x85f6d92470c1 rm fm Ok Ok)&&(a1 tm 74756 16786 sl 0 0 5 Jk))&&(aF 0x75060d38d6cd2c42844442421c23021812013c1 um tm Ok Ok))&&(aF 0x75a44e8498082c88c8786142 49073541165 Ol Qk Qk)))&&((((aF 0x1836031034433838432437434038c33c32036c3283783142302 44711448617 120669 Ok Ok)&&(aF 0x6c83488082887886874078476043843010813c1 14176800768 tm Ok Ok))&&(a1 um 671094784 16941632 sl 0 0 6 Jk))&&(a1 Ol 738203685 16958280 ul mm 153762 9 [(Jl,7),(um,7),(183084,4)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:(((((((il.all (fun a=>Ok.contains a))&&(il.all (fun a=>Qk.contains a)))&&(a1 Zl 12293 16834 sl 0 0 5 Jk))&&(aF 0x44e2c83483c82471423020c1181 170601 Zl jl kl))&&((((aF 0x6ca606103 150994953 1105 Qk Vk)&&(a1 Ol 738203685 16958280 ul 2080 2403 9 [(170601,6),(150994953,4)]))&&(jl.all (fun a=>Qk.contains a)))&&(a1 688036457 671094817 16941640 vl 32 34 8 [(um,6)])))&&((((ll.all (fun a=>Ok.contains a))&&(a1 tm 74756 16786 sl 0 0 6 Jk))&&(a1 3185 3105 80 0xff 0 0 4 Jk))&&(aF 0x3452856452c5685040180380100080 vm 3185 fl Zk)))&&((((a1 wm 369173508 16786 rl 2080 2208 7 [(tm,7),(vm,5)])&&(aF 0x2ca2061c6144704744404444680340300080640600380040 620910949 wm Wk fl))&&(aF wl xm tm Ok Ok))&&(a1 ym 1323045 9060354 rl 32 32 6 [(xm,6)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cc:(((((((aF 0x2823025021422c23424024821803805c00402004404c0580 14114112 ym Ok Ok)&&(a1 14646720 5585920 9060800 0xffffffffffffff 32 32 7 [(14114112,7)]))&&(aF 0x5858053452800804006001802003804405c08c04c07404806803002c05007801c0 40349358437 14646720 Ok Ok))&&(a1 128991 78853 50138 0x3fffffffffffff 32 32 7 [(120669,7)]))&&((((aF 0x80d3c81833026011016814018411c16c1281781 14176801613 128991 Ok Ok)&&(aF 0x8ce0c01802401c02c0340840200040140300800080 47244643116 Zl Ok Ok))&&(aF 0x68a2ca6ca6061420c2102 218103821 3185 Qk Vk))&&(aF 0x74b6ca606103 687865897 3185 Qk Vk)))&&((((a1 zm Am Bm xl Cm 169708746578017 10 Nk)&&(a1 zm Am Bm xl 32 34 10 [(14176801613,8)]))&&((B 1535).all (fun a=>Ok.contains a)))&&(Qk.all (fun a=>a==jm||(B 1535).contains a))))&&((((a1 zm Am Bm xl 32 34 10 [(40349358437,8)])&&((B 3327).all (fun a=>Ok.contains a)))&&(Qk.all (fun a=>a==lm||(B 3327).contains a)))&&(a1 zm Am Bm xl 32 34 10 [(620910949,8)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kd:((((((((B 3519).all (fun a=>Wk.contains a))&&(Qk.all (fun a=>a==qm||(B 3519).contains a)))&&(a1 zm Am Bm xl 32 33 10 [(688036457,9)]))&&(Qk.all (fun a=>a==km||ll.contains a)))&&((((a1 zm Am Bm xl 32 32 10 [(Ol,10)])&&(Qk.all (fun a=>a==63||jl.contains a)))&&(Qk.all (fun a=>a==Dm||il.contains a)))&&(a1 zm Am Bm xl Em 613292129 10 [(Rl,9),(rm,9),(49073541165,9),(44711448617,7),(14176800768,6)])))&&((((Sk.all (fun a=>Ok.contains a))&&(Qk.all (fun a=>a==nm||Sk.contains a)))&&(a1 zm Am Bm xl Em 613292129 10 [(Ol,9),(Rl,9),(rm,9),(Nl,7),(um,6)]))&&(Tk.all (fun a=>Ok.contains a))))&&((((Tk.all (fun a=>Qk.contains a))&&(Qk.all (fun a=>a==4032||Tk.contains a)))&&(aF yl Gm tm Ok Ok))&&(aF 0x40a3882c6306446140 216372 Ml Ok Ok)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ud:(((((((a1 Hm 76836 147858 vl mm 137313 7 [(tm,6),(Gm,6),(216372,6)])&&(aF 0x44e58a5082c85c84c7142 Im Hm Ok Ok))&&(a1 95703 78853 16850 vl 32 32 6 [(tm,6)]))&&(aF 0x30a58a34a2014c11c11814411013815c11400802c0 13315250 95703 Ok Ok))&&((((aF 0x2ca5852001805c0100500 Jm 3185 ml Zk)&&(aF 0x4052c55853841844c4340280500 5857280 3185 ml Zk))&&(aF 0x1845842845c4140 Mm 1105 ml Vk))&&(aF 0x2001805002805c01002c0 Nm 1105 ml Vk)))&&((((aF 0x50a3841844c4340 Om 1105 ml Vk)&&(aF 0x2040801402c02805c0180500 Rm 3185 fl Zk))&&(aF 0x184204080280 1300 1105 fl Vk))&&(aF 0x5062865c62001002c0 Nm 1105 fl Vk)))&&((((aF 0x50a4c6384340 Om 1105 fl Vk)&&(aF 0x4461c01003402801404002c0 208000 3185 Uk Zk))&&(aF 0x5c62001005002801405802c0 Jm 3185 Uk Zk))&&(aF 0x184204080 1300 1105 Uk Vk)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Td:(((((((aF 0x1c01002c0280440180340 141440 1105 Uk Vk)&&(aF 0x2001002c02805c0180500 Nm 1105 Uk Vk))&&(aF zl Tm tm el fl))&&(aF 0x2041845042845c40802c0 Rm 3185 el Zk))&&((((aF 0x2c42844441c0180340 141440 1105 el Vk)&&(aF 0x1402805c0100180580 Mm 1105 el Vk))&&(aF yl Gm tm Xk fl))&&(aF wl xm tm Xk fl)))&&((((a1 Um 1058816 9060736 0x3ffff 0 0 5 Jk)&&(a1 Vm 1058852 9060738 rl mm 141409 8 [(Gm,7),(xm,7),(Um,6)]))&&(a1 Ml 70661 16720 sl 0 0 6 Jk))&&(aF 0x2ca207144404444381341081300 145635 Ml el Vk)))&&((((aF 0x1841c43844441422823023420402002c0400 208050 Ml el Vk)&&(a1 Wm 72737 131152 0x3ffff 0 0 5 Jk))&&(a1 Xm 80929 131282 rl mm 141409 8 [(145635,7),(208050,7),(Wm,6)]))&&(el.all (fun a=>Ok.contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ue:(((((((aF Al Ym Xm Zk el)&&(aF 0x2822c23421011414014413812011c1 Gm tm nl fl))&&(aF 0x1011412815013410814015c11c14412014c1 xm tm nl fl))&&(aF 0x4d150b387 Um Um nl Xk))&&((((aF 0x58a40a4462065063065c6386140080 13844532 Ml Ok Ok)&&(a1 Ym 5311524 8536336 rl 32 33 7 [(13844532,6)]))&&(nl.all (fun a=>Ok.contains a)))&&(aF 0x58c3840402004c0180340280500 5857302 Ml nl Vk)))&&((((aF zl Tm tm Ok Ok)&&(aF 0x2ca4051c0180440100340 208000 3185 nl Zk))&&(aF 0x2071813813412812c1081300400440100140 145635 Ml nl Vk))&&(aF 0x30a34a1c63844441420402002c0 208050 Ml nl Vk)))&&((((aF 0x2ca404144444300 203840 3185 nl Zk)&&(a1 Xm 80929 131282 rl mm 145505 8 [(145635,7),(208050,7),(203840,5)]))&&(aF Al Ym Xm Vk nl))&&(a1 237177 72737 164440 vl 32 32 6 [(Wm,6)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:(((((((aF 0x5d15904cc3cc50c1c62462060400c0080 14159286 237177 Ok Ok)&&(aF 0x5d159050c206080 13634868 Wm Ok Ok))&&(aF 0x3425023024c21822821000401c0200380580 5768598 Zl Ok Ok))&&(aF 0x5ce1403004c02000401802c0340500080 9963942 Zl Ok Ok))&&((((a1 Zm dn en ul 585610922974906400 658807820489992289 9 [(Hm,8),(Im,8),(14159286,7),(tm,6),(13634868,6),(xm,6),(Tm,6),(13844532,6),(5768598,5),(9963942,5)])&&(a1 Zm dn en ul 32 32 9 [(Ym,9)]))&&(Ok.all (fun a=>a==fn||Vk.contains a)))&&(a1 Zm dn en ul jm 39250958432 9 [(Vm,9),(Hm,8),(Ym,8),(5857302,7),(Tm,6),(208000,5)])))&&((((Ok.all (fun a=>a==Dm||nl.contains a))&&(a1 Zm dn en ul 32 32 9 [(Vm,9)]))&&(a1 Zm dn en ul jm 40358787233 9 [(Hm,8),(Tm,7),(216372,6),(Rm,5),(141440,4),(Mm,4)]))&&(a1 Zm dn en ul 2233928386592 2582979430625 9 [(Hm,8),(tm,6),(208000,5),(Jm,5),(1300,4),(141440,4),(Nm,4)])))&&((((a1 Zm dn en ul Cm 165310683297953 9 [(Im,8),(tm,7),(Gm,6),(216372,6),(Rm,5),(1300,4),(Nm,4),(Om,4)])&&(fl.all (fun a=>Ok.contains a)))&&(a1 Zm dn en ul 2233928386592 2582979430561 9 [(Im,8),(13315250,7),(Jm,5),(5857280,5),(Mm,4),(Nm,4),(Om,4)]))&&(ml.all (fun a=>Ok.contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rf:(((((((Ok.all (fun a=>a==16515072||ml.contains a))&&(aF 0x5d15904cf48c2470c1 13372659 237177 Ok Ok))&&(aF 0x5945d3345102382402441300 13578291 ym Ok Ok))&&(aF 0x48a34a3004005c00401803804c01c02004401002c0080140 9320675 95703 Ok Ok))&&((((a1 gn 4537377 9044178 Bl Em 579213409 8 [(13372659,7),(13578291,7),(9320675,7),(13315250,7),(Wm,6)])&&(a1 6123543 5582853 540690 0xffffffff 0 0 6 Jk))&&(aF 0x5945d3384402141341441300 14110773 6123543 Ok Ok))&&(aF 0x58c3841814c1281341201500 5592405 6123543 Ok Ok)))&&((((aF 0x5ce4c82c8348305482181 9853285 ym Ok Ok)&&(aF 0x5d159048c 12848241 Wm Ok Ok))&&(a1 jn 5577765 8536400 0xfffffffffffffff jm 37086435425 8 [(14110773,7),(14114112,7),(5592405,7),(9853285,7),(Wm,6),(12848241,6)]))&&(a1 14643255 5582885 9060370 0x3fffffffffffff Em 562436192 8 [(Im,8),(6123543,7),(ym,7),(13578291,7),(14110773,7)])))&&((((a1 6030807 5506053 524754 vl 0 0 5 Jk)&&(a1 4981971 4457473 524498 sl 0 0 5 Jk))&&(aF 0x4c6344284384200040300580500 1864128 4981971 ml Wk))&&(aF 0x48a2c21811013014015c12014413814c11c1 9320640 tm Ok Ok)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:(((((((aF 0x50d2c21811013012814814015c13811c1441201 9853248 tm Ok Ok)&&(aF 0x58b485184 4457553 3185 Wk Zk))&&(aF 0x184280 1105 1105 Wk Vk))&&(aF 0x3042844441842c0 137280 1105 Wk Vk))&&((((aF 0x4842845c41842c0 8652864 1105 Wk Vk)&&(a1 gn 4537377 9044178 Bl 8521760 9853284 9 [(4457553,5),(1105,4),(137280,4),(8652864,4)]))&&(a1 kn 5585957 9060818 xl 32 32 10 [(Zm,10)]))&&(a1 kn 5585957 9060818 xl 32 32 10 [(gn,10)])))&&((((a1 kn 5585957 9060818 xl 585610922974906400 658812288329193568 10 [(Zm,10),(gn,9),(jn,9),(14643255,9),(5592405,7),(6030807,6),(12848241,6),(1864128,6),(9320640,6),(9853248,6)])&&(aF 0x7522800804001405808800406001802003804405c08c04c07801c06803002c0500800340700 57797729653 kn Ok Ok))&&(a1 ln 5301672997 61220242264 Cl 32 32 11 [(57797729653,11)]))&&(a1 ln 5301672997 61220242264 Cl 32 32 11 [(zm,11)])))&&((((Ok.all (fun a=>a==nn||Qk.contains a))&&(a1 pn qn rn Dl 32 33 13 [(ln,12)]))&&((B 2015).all (fun a=>Ok.contains a)))&&(aF 0x34a2ca38a44a68a40a64a3021421c22422023c26021021810c1 sn 237177 Ok Ok)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rg:(((((((aF 0x68a606384300 83906560 1105 fl Vk)&&(a1 tn vn wn Bl jm 40358783137 9 [(wm,8),(sn,7),(tm,7),(vm,5),(1300,4),(83906560,4)]))&&(aF El xn tn Xk fl))&&(aF 0x1c64c66464866064443841422c02000405c0700300280340580680 tn gn gl Wk))&&((((aF 0x4053855c57453052c53451010815816814816011811c12802004c0640 xn gn gl Wk)&&(aF 0x2ca2061c6144704744404444642302601381680340 xn tn Wk fl))&&(a1 sn 100675589 16794050 vl 0 0 8 Jk))&&(aF 0x699207342381300 sn sn ol pl)))&&((((aF 0x2061c6642302601381680340 sn sn kl pl)&&(aF 0x34a68a1402001c03801800400802c0600100440700400300 yn Xm Vk nl))&&(aF 0x7166946124d265234c1c6 385971648 Tl Ok Ok))&&(aF 0x71064d60c38c68c206080 385877463 95703 Ok Ok)))&&((((aF 0x4483085086083865c67062864065866862c6080140 yn Ym Uk nl)&&(aF 0x34c1c6682600040640 117469632 Zl Ok Ok))&&(a1 tn vn wn Bl 8521760 9848993 9 [(yn,8),(sn,7),(117469632,5),(1300,4)]))&&(a1 tn vn wn Bl 32 34 9 [(95703,7)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:((((((((B 4077).all (fun a=>Ok.contains a))&&(Uk.all (fun a=>a==km||(B 4077).contains a)))&&(a1 tn vn wn Bl 32 34 9 [(385877463,7)]))&&((B 4089).all (fun a=>Ok.contains a)))&&((((Uk.all (fun a=>a==Dm||(B 4089).contains a))&&(a1 tn vn wn Bl 32 35 9 [(385971648,6)]))&&((B 4092).all (fun a=>Ok.contains a)))&&(Uk.all (fun a=>a==63||(B 4092).contains a))))&&((((a1 tn vn wn Bl 32 32 9 [(yn,9)])&&(ql.all (fun a=>Vk.contains a)))&&(Uk.all (fun a=>a==fn||ql.contains a)))&&(a1 tn vn wn Bl 32 32 9 [(sn,9)])))&&((((Uk.all (fun a=>a==lm||pl.contains a))&&(Uk.all (fun a=>a==qm||kl.contains a)))&&(Uk.all (fun a=>a==pm||ol.contains a)))&&(aF El xn tn Uk Uk)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eh:(((((((aF Gl 220533 Xm Zk nl)&&(aF Gl 220533 Xm Vk el))&&(aF 0x1400802c02001c04c06405806802803404806001004403801800405c0700400300 tn gn Ok Ok))&&(aF 0x6965ce74e40e34b4c8648288305482602102181 xn gn Ok Ok))&&((((aF 0x6546125d27525927122853051844442011c13813410812c0400 855850227 jn Ok Ok)&&(aF 0x7166946125d275230b40a388446140 889412981 jn Ok Ok))&&(aF 0x71060d38d64d206080 318768339 tm Ok Ok))&&(aF 0x74b30b70a40a606446140 822284337 Wm Ok Ok)))&&((((aF 0x75068d1812011c14411013010812c1281601381 620910912 tm Ok Ok)&&(a1 zn An Bn Hl Cm 160842809481313 10 [(tn,9),(xn,9),(855850227,9),(889412981,9),(Hm,8),(318768339,6),(822284337,6),(620910912,6)]))&&(a1 zn An Bn Hl 32 33 10 [(Xm,9)]))&&(a1 zn An Bn Hl 32 33 10 [(220533,9)])))&&((((a1 zn An Bn Hl 2080 2080 10 [(tn,10),(xn,10)])&&(a1 zn An Bn Hl 32 32 10 [(xn,10)]))&&(a1 zn An Bn Hl 32 32 10 [(tn,10)]))&&(aF 0x75058e68e5ce34b64a4c8305604482181 Cn zn Ok Ok)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ch:(((((((aF 0x58e68e74e40e5ce64a6ca2c83485482476041423024820c1181 971247225 tn ml fl)&&(aF 0x2473844446040c12012c16416c12813413c1181080140680740700400300 Dn tn Qk Uk))&&(a1 En 977615905 27951834 Cl 32 32 11 [(Cn,11)]))&&(a1 En 977615905 27951834 Cl 32 33 11 [(Dn,10)]))&&((((a1 En 977615905 27951834 Cl 2080 2144 11 [(Cn,11),(971247225,10)])&&(a1 pn qn rn Dl 32 33 13 [(En,12)]))&&((B 2031).all (fun a=>Ok.contains a)))&&((B 2039).all (fun a=>Ok.contains a))))&&(((((B 2043).all (fun a=>Ok.contains a))&&((B 2045).all (fun a=>Ok.contains a)))&&((B 2046).all (fun a=>Ok.contains a)))&&((B 3039).all (fun a=>Ok.contains a))))&&(((((B 3055).all (fun a=>Ok.contains a))&&((B 3063).all (fun a=>Ok.contains a)))&&((B 3067).all (fun a=>Ok.contains a)))&&(ql.all (fun a=>Ok.contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ti:((((((((B 3070).all (fun a=>Ok.contains a))&&(Vk.all (fun a=>Ok.contains a)))&&((B 3575).all (fun a=>Ok.contains a)))&&(a1 Fn 1040268325 16958426 Il 32 32 11 [(zn,11)]))&&((((a1 Fn 1040268325 16958426 Il 32 33 11 [(Dn,10)])&&(a1 pn qn rn Dl 32 33 13 [(Fn,12)]))&&(jl.all (fun a=>Ok.contains a)))&&(aF 0x50b80b34b30b2063864465c68c64c67861c6280080400140580880040 Gn Zm Ok Ok)))&&((((aF 0x2810814011417c11c12013814415c18c14c18013412c1501881 57982283136 Vm Yk Xk)&&(aF 0x8d78147d3 40802347430 Vm Xk Xk))&&(a1 Hn 4295048229 54760980946 xl 32 32 10 [(Gn,10)]))&&(a1 Hn 4295048229 54760980946 xl 32 33 10 [(40802347430,9)])))&&((((a1 Hn 4295048229 54760980946 xl 2080 2144 10 [(Gn,10),(57982283136,9)])&&(a1 pn qn rn Dl 32 34 13 [(Hn,11)]))&&((B 3807).all (fun a=>Ok.contains a)))&&(a1 pn qn rn Dl 32 34 13 [(zn,11)])))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mj:((((((((B 3823).all (fun a=>Ok.contains a))&&(a1 pn qn rn Dl 32 34 13 [(kn,11)]))&&((B 3831).all (fun a=>Ok.contains a)))&&((B 3835).all (fun a=>Ok.contains a)))&&((((pl.all (fun a=>Ok.contains a))&&((B 3838).all (fun a=>Ok.contains a)))&&((B 3935).all (fun a=>Ok.contains a)))&&((B 3951).all (fun a=>Ok.contains a))))&&(((((B 3959).all (fun a=>Ok.contains a))&&((B 3963).all (fun a=>Ok.contains a)))&&(ol.all (fun a=>Ok.contains a)))&&((B 3966).all (fun a=>Ok.contains a))))&&((((aF 0x50c4485c62854027814c18c11c1801341881580 56922430837 kn Ok Ok)&&(a1 pn qn rn Dl 32 34 13 [(56922430837,11)]))&&((B 3999).all (fun a=>Ok.contains a)))&&((B 4015).all (fun a=>Ok.contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:((((((((B 4023).all (fun a=>Ok.contains a))&&((B 4027).all (fun a=>Ok.contains a)))&&(kl.all (fun a=>Ok.contains a)))&&((B 4030).all (fun a=>Ok.contains a)))&&((((gl.all (fun a=>Ok.contains a))&&(a1 pn qn rn Dl 32 34 13 [(Cn,11)]))&&(Zk.all (fun a=>Ok.contains a)))&&(true)))&&((((true)&&(true))&&(true))&&(true)))&&((((true)&&(true))&&(true))&&(true)))=true:=by decide +kernel
lemma ea:N 45771 Ok 3:=b9 (G (G fa)) a4 (by decide +kernel)
lemma ia:N 183084 Ok 3:=V (I (G fa)) ea
lemma ja:N Jl Qk 6:=b9 (H (G fa)) (F (a8 (J (G fa)) ia) a4) (by decide +kernel)
lemma la:N Ml Ok 5:=b9 (G (I fa)) a4 (by decide +kernel)
lemma oa:N 120669 Ok 6:=b9 (I (I fa)) (F la a4) (by decide +kernel)
lemma qa:N Nl Ok 6:=V (H (I fa)) oa
lemma ra:N Ol Qk 8:=b9 (J (I fa)) (F ja (F (a8 (J (G fa)) qa) a4)) (by decide +kernel)
lemma ua:N 48318566445 Qk 6:=V (G (H fa)) ja
lemma va:N Rl Sk 8:=b9 (I (H fa)) (F (a8 (H (H fa)) ua) a4) (by decide +kernel)
lemma Ba:N Rl Tk 8:=V (J (H fa)) va
lemma Ca:N Sl Uk 6:=V (G (J fa)) ja
lemma Da:N Tl Ok 5:=b9 (I (J fa)) a4 (by decide +kernel)
lemma Fa:N Ul Ok 5:=V (H (J fa)) Da
lemma Ga:N 1105 Vk 3:=b9 (J (J fa)) a4 (by decide +kernel)
lemma Ia:N Vl Uk 3:=V (G (G Ja)) Ga
lemma Na:N 42530245056 Wk 6:=V (I (G Ja)) ja
lemma Oa:N Wl Ok 5:=V (H (G Ja)) Da
lemma Pa:N Xl Wk 3:=V (J (G Ja)) Ga
lemma Ra:N 41875933671 Xk 6:=V (G (I Ja)) ja
lemma Sa:N Yl Ok 5:=V (I (I Ja)) Da
lemma Ta:N Xl Xk 3:=V (H (I Ja)) Ga
lemma Ua:N 112347 Ok 5:=b9 (J (I Ja)) a4 (by decide +kernel)
lemma Wa:N Sl Ok 5:=V (G (H Ja)) Ua
lemma Xa:N Zl Ok 4:=b9 (I (H Ja)) a4 (by decide +kernel)
lemma Za:N em Ok 4:=V (H (H Ja)) Xa
lemma eb:N Vl Yk 3:=V (J (H Ja)) Ga
set_option maxHeartbeats 0 in
lemma fb:N Ul el 7:=b9 (G (J Ja)) a4 (by decide +kernel)
lemma ib:N Wl Zk 7:=V (I (J Ja)) fb
lemma jb:N 42530242599 fl 7:=V (H (J Ja)) fb
lemma kb:N Yl gl 7:=V (J (J Ja)) fb
lemma mb:N 117440967 Ok 4:=V (G (G ob)) Xa
lemma pb:N 40802191782 Ok 4:=V (I (G ob)) Xa
lemma qb:N 40349206848 Ok 4:=V (H (G ob)) Xa
set_option maxHeartbeats 0 in
lemma rb:N fm Ok 8:=n7 (e4 4032 (J (I Eb)) (e0 (I (I Eb)) (F Ca (F (a8 (H (I Eb)) Fa) (F Ia a4))) (by decide +kernel)) (e4 qm (G (I Eb)) (e0 (H (G Eb)) (F Na (F (a8 (J (G Eb)) Oa) (F Pa a4))) (by decide +kernel)) (e4 pm (I (G Eb)) (e0 (J (J ob)) (F Ra (F (a8 (G (G Eb)) Sa) (F Ta a4))) (by decide +kernel)) (e4 nm (H (J ob)) (e0 (G (J ob)) (F (a8 (I (J ob)) Wa) (F (a8 (I (J ob)) Za) (F eb a4))) (by decide +kernel)) (e4 63 (J (H ob)) (e0 (H (H ob)) (F ib a4) (by decide +kernel)) (e4 lm (I (H ob)) (e0 (G (H ob)) (F jb a4) (by decide +kernel)) (e4 km (J (I ob)) (e0 (H (I ob)) (F kb a4) (by decide +kernel)) (e4 jm (I (I ob)) (e0 (G (I ob)) (F fb a4) (by decide +kernel)) (e0 (J (G ob)) (F mb (F pb (F Za (F qb a4)))) (by decide +kernel))))))))))
lemma Ib:N rm Ok 8:=V (G (H Eb)) rb
lemma Jb:N tm Ok 5:=b9 (I (H Eb)) a4 (by decide +kernel)
lemma Pb:N um Ok 5:=V (H (H Eb)) Jb
lemma Qb:N 49073541165 Qk 8:=V (J (H Eb)) ra
lemma Rb:N 44711448617 Ok 6:=V (G (J Eb)) oa
lemma Sb:N 14176800768 Ok 5:=V (I (J Eb)) Jb
lemma Tb:N um il 6:=b9 (H (J Eb)) a4 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Vb:N Ol il 9:=b9 (J (J Eb)) (F (a8 (I (G Wb)) ja) (F Tb (F (a8 (G (G Wb)) ia) a4))) (by decide +kernel)
lemma Yb:N Zl kl 5:=b9 (H (G Wb)) a4 (by decide +kernel)
lemma ec:N 170601 jl 5:=V (J (G Wb)) Yb
lemma fc:N 150994953 Qk 3:=V (G (I Wb)) Ga
set_option maxHeartbeats 0 in
lemma gc:N Ol jl 9:=b9 (I (I Wb)) (F ec (F (a8 (H (I Wb)) fc) a4)) (by decide +kernel)
lemma jc:N 688036457 ll 8:=b9 (J (I Wb)) (F (a8 (G (H Wb)) Pb) a4) (by decide +kernel)
lemma lc:N tm fl 6:=b9 (I (H Wb)) a4 (by decide +kernel)
lemma pc:N 3185 Zk 4:=b9 (H (H Wb)) a4 (by decide +kernel)
lemma rc:N vm fl 4:=V (J (H Wb)) pc
lemma sc:N wm fl 7:=b9 (G (J Wb)) (F lc (F rc a4)) (by decide +kernel)
lemma uc:N 620910949 Wk 7:=V (I (J Wb)) sc
lemma vc:N xm Ok 5:=V (H (J Wb)) Jb
lemma wc:N ym Ok 6:=b9 (J (J Wb)) (F vc a4) (by decide +kernel)
lemma Bc:N 14114112 Ok 6:=V (G (G Cc)) wc
lemma Dc:N 14646720 Ok 7:=b9 (I (G Cc)) (F Bc a4) (by decide +kernel)
lemma Fc:N 40349358437 Ok 7:=V (H (G Cc)) Dc
lemma Gc:N 128991 Ok 7:=b9 (J (G Cc)) (F oa a4) (by decide +kernel)
lemma Ic:N 14176801613 Ok 7:=V (G (I Cc)) Gc
lemma Jc:N 47244643116 Ok 4:=V (I (I Cc)) Xa
lemma Nc:N 3185 Vk 4:=b9 (H (H Wb)) a4 (by decide +kernel)
lemma Rc:N 218103821 Qk 4:=V (H (I Cc)) Nc
lemma Sc:N 687865897 Qk 4:=V (J (I Cc)) Nc
abbrev Vc:=l4 xl Cm 169708746578017 10 [jm,lm,qm,km,63,Dm,nm,4032] zm (j1 zm Am Nk Qk)
abbrev Wc:=Vc.flatMap (fun s=>j5 zm xl Cm 9 (true,s))
noncomputable abbrev Yc:=t8 zm Am Bm xl Cm 9
set_option maxHeartbeats 0 in
lemma Xc:((Wc.take 32)).all (Yc)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zc:((Wc.drop 32)).all (Yc)=true:=by decide +kernel
lemma ed:Wc.all (Yc)=true:=m3 Xc Zc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uc:Vc.all (v3 zm Am Bm xl Cm 10)=true:=v5 zm Am Bm xl Cm 7 Vc (by decide +kernel) ed
set_option maxHeartbeats 0 in
lemma Tc:N zm Qk 10:=n7 (e4 4032 (I (J kd)) (e0 (H (H kd)) (F (a8 (G (J kd)) ra) (F Ba (F (a8 (J (H kd)) Ib) (F (a8 (J (H kd)) qa) (F (a8 (J (H kd)) Pb) a4))))) (by decide +kernel)) (e4 nm (I (H kd)) (e0 (J (I kd)) (F va (F (a8 (G (H kd)) Ib) (F (a8 (H (H fa)) Qb) (F (a8 (G (H kd)) Rb) (F (a8 (G (H kd)) Sb) a4))))) (by decide +kernel)) (e4 Dm (H (I kd)) (e0 (G (I kd)) (F Vb a4) (by decide +kernel)) (e4 63 (I (I kd)) (e0 (G (I kd)) (F gc a4) (by decide +kernel)) (e4 km (J (G kd)) (e0 (H (G kd)) (F jc a4) (by decide +kernel)) (e4 qm (I (G kd)) (e0 (J (J Cc)) (F (a8 (G (G kd)) uc) a4) (by decide +kernel)) (e4 lm (H (J Cc)) (e0 (G (J Cc)) (F (a8 (I (J Cc)) Fc) a4) (by decide +kernel)) (e4 jm (J (H Cc)) (e0 (I (H Cc)) (F (a8 (H (H Cc)) Ic) a4) (by decide +kernel)) (e0 (G (H Cc)) (F ra (F (a8 (J (G fa)) Ib) (F Qb (F ua (F (a8 (J (G fa)) Jc) (F Rc (F Sc (F (a8 (J (G fa)) ia) a4)))))))) Uc)))))))))
lemma rd:N Gm Ok 5:=V (H (J kd)) Jb
lemma sd:N 216372 Ok 5:=V (J (J kd)) la
lemma td:N Hm Ok 7:=b9 (G (G ud)) (F Jb (F rd (F sd a4))) (by decide +kernel)
lemma wd:N Im Ok 7:=V (I (G ud)) td
lemma xd:N 95703 Ok 6:=b9 (H (G ud)) (F Jb a4) (by decide +kernel)
lemma zd:N 13315250 Ok 6:=V (J (G ud)) xd
lemma Bd:N Jm ml 4:=V (G (I ud)) pc
lemma Cd:N 5857280 ml 4:=V (I (I ud)) pc
lemma Dd:N Mm ml 3:=V (H (I ud)) Ga
lemma Ed:N Nm ml 3:=V (J (I ud)) Ga
lemma Fd:N Om ml 3:=V (G (H ud)) Ga
lemma Gd:N Rm fl 4:=V (I (H ud)) pc
lemma Hd:N 1300 fl 3:=V (H (H ud)) Ga
lemma Id:N Nm fl 3:=V (J (H ud)) Ga
lemma Jd:N Om fl 3:=V (G (J ud)) Ga
lemma Nd:N 208000 Uk 4:=V (I (J ud)) pc
lemma Pd:N Jm Uk 4:=V (H (J ud)) pc
lemma Rd:N 1300 Uk 3:=V (J (J ud)) Ga
lemma Sd:N 141440 Uk 3:=V (G (G Td)) Ga
lemma Ud:N Nm Uk 3:=V (I (G Td)) Ga
lemma Vd:N Tm el 6:=V (H (G Td)) lc
lemma Wd:N Rm el 4:=V (J (G Td)) pc
lemma Xd:N 141440 el 3:=V (G (I Td)) Ga
lemma Yd:N Mm el 3:=V (I (I Td)) Ga
lemma Zd:N Gm Xk 6:=V (H (I Td)) lc
lemma ee:N xm Xk 6:=V (J (I Td)) lc
lemma fe:N Um Xk 5:=b9 (G (H Td)) a4 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ie:N Vm Xk 8:=b9 (I (H Td)) (F Zd (F ee (F fe a4))) (by decide +kernel)
lemma ke:N Ml Vk 6:=b9 (H (H Td)) a4 (by decide +kernel)
lemma me:N 145635 el 6:=V (J (H Td)) ke
lemma oe:N 208050 el 6:=V (G (J Td)) ke
lemma pe:N Wm Ok 5:=b9 (I (J Td)) a4 (by decide +kernel)
lemma re:N Xm el 8:=b9 (H (J Td)) (F me (F oe (F (a8 (J (J Td)) pe) a4))) (by decide +kernel)
lemma te:N Ym Zk 8:=V (G (G ue)) re
lemma ve:N Gm nl 6:=V (I (G ue)) lc
lemma we:N xm nl 6:=V (H (G ue)) lc
lemma xe:N Um nl 5:=V (J (G ue)) fe
lemma ye:N Vm nl 8:=b9 (I (H Td)) (F ve (F we (F xe a4))) (by decide +kernel)
lemma Be:N 13844532 Ok 5:=V (G (I ue)) la
lemma Ce:N Ym nl 7:=b9 (I (I ue)) (F (a8 (H (I ue)) Be) a4) (by decide +kernel)
lemma Ee:N 5857302 nl 6:=V (J (I ue)) ke
lemma Fe:N Tm Ok 5:=V (G (H ue)) Jb
lemma Ge:N 208000 nl 4:=V (I (H ue)) pc
lemma He:N 145635 nl 6:=V (H (H ue)) ke
lemma Ie:N 208050 nl 6:=V (J (H ue)) ke
lemma Je:N 203840 nl 4:=V (G (J ue)) pc
set_option maxHeartbeats 0 in
lemma Pe:N Xm nl 8:=b9 (I (J ue)) (F He (F Ie (F Je a4))) (by decide +kernel)
lemma Se:N Ym Vk 8:=V (H (J ue)) Pe
lemma Te:N 237177 Ok 6:=b9 (J (J ue)) (F pe a4) (by decide +kernel)
lemma Ve:N 14159286 Ok 6:=V (G (G We)) Te
lemma Xe:N 13634868 Ok 5:=V (I (G We)) pe
lemma Ye:N 5768598 Ok 4:=V (H (G We)) Xa
lemma Ze:N 9963942 Ok 4:=V (J (G We)) Xa
set_option maxHeartbeats 0 in
lemma ef:N Zm Ok 9:=n7 (e4 16515072 (G (G rf)) (e0 (H (J We)) (F (a8 (J (J We)) wd) (F (a8 (J (J We)) zd) (F Bd (F Cd (F Dd (F Ed (F Fd a4))))))) (by decide +kernel)) (e4 lm (I (H ob)) (e0 (G (J We)) (F (a8 (I (J We)) wd) (F lc (F (a8 (I (J We)) rd) (F (a8 (I (J We)) sd) (F Gd (F Hd (F Id (F Jd a4)))))))) (by decide +kernel)) (e4 4032 (J (I Eb)) (e0 (J (H We)) (F (a8 (H (I Eb)) td) (F (a8 (H (I Eb)) Jb) (F Nd (F Pd (F Rd (F Sd (F Ud a4))))))) (by decide +kernel)) (e4 jm (I (I ob)) (e0 (H (H We)) (F (a8 (J (J Td)) td) (F Vd (F (a8 (J (J Td)) sd) (F Wd (F Xd (F Yd a4)))))) (by decide +kernel)) (e4 pm (I (G Eb)) (e0 (I (H We)) (F ie a4) (by decide +kernel)) (e4 63 (J (H ob)) (e0 (I (I We)) (F te a4) (by decide +kernel)) (e4 Dm (G (H We)) (e0 (J (I We)) (F ye (F (a8 (H (I ue)) td) (F Ce (F Ee (F (a8 (H (I ue)) Fe) (F Ge a4)))))) (by decide +kernel)) (e4 fn (H (I We)) (e0 (I (I We)) (F Se a4) (by decide +kernel)) (e0 (G (I We)) (F td (F wd (F Ve (F Jb (F Xe (F vc (F Fe (F Be (F Ye (F Ze a4)))))))))) (by decide +kernel))))))))))
lemma sf:N 13372659 Ok 6:=V (I (G rf)) Te
lemma tf:N 13578291 Ok 6:=V (H (G rf)) wc
lemma uf:N 9320675 Ok 6:=V (J (G rf)) xd
set_option maxHeartbeats 0 in
lemma vf:N gn Ok 8:=b9 (G (I rf)) (F sf (F tf (F uf (F zd (F pe a4))))) (by decide +kernel)
lemma xf:N 6123543 Ok 6:=b9 (I (I rf)) a4 (by decide +kernel)
lemma zf:N 14110773 Ok 6:=V (H (I rf)) xf
lemma Bf:N 5592405 Ok 6:=V (J (I rf)) xf
lemma Cf:N 9853285 Ok 6:=V (G (H rf)) wc
lemma Df:N 12848241 Ok 5:=V (I (H rf)) pe
set_option maxHeartbeats 0 in
lemma Ef:N jn Ok 8:=b9 (H (H rf)) (F zf (F Bc (F Bf (F Cf (F pe (F Df a4)))))) (by decide +kernel)
lemma Gf:N 14643255 Ok 8:=b9 (J (H rf)) (F wd (F xf (F wc (F tf (F zf a4))))) (by decide +kernel)
lemma If:N 6030807 Ok 5:=b9 (G (J rf)) a4 (by decide +kernel)
lemma Nf:N 4981971 Wk 5:=b9 (I (J rf)) a4 (by decide +kernel)
lemma Qf:N 1864128 ml 5:=V (H (J rf)) Nf
lemma Rf:N 9320640 Ok 5:=V (J (J rf)) Jb
lemma Sf:N 9853248 Ok 5:=V (G (G Tf)) Jb
lemma Uf:N 4457553 Wk 4:=V (I (G Tf)) pc
lemma Vf:N 1105 Wk 3:=V (H (G Tf)) Ga
lemma Wf:N 137280 Wk 3:=V (J (G Tf)) Ga
lemma Xf:N 8652864 Wk 3:=V (G (I Tf)) Ga
set_option maxHeartbeats 0 in
lemma Yf:N gn Wk 9:=b9 (I (I Tf)) (F Uf (F Vf (F Wf (F Xf a4)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma eg:N kn Ok 10:=n7 (e4 16515072 (G (G rf)) (e0 (G (H Tf)) (F (a8 (J (J We)) ef) (F (a8 (J (J We)) vf) (F (a8 (J (J We)) Ef) (F (a8 (J (J We)) Gf) (F (a8 (J (J We)) Bf) (F (a8 (J (J We)) If) (F (a8 (J (J We)) Df) (F Qf (F (a8 (J (J We)) Rf) (F (a8 (J (J We)) Sf) a4)))))))))) (by decide +kernel)) (e4 qm (G (I Eb)) (e0 (J (I Tf)) (F Yf a4) (by decide +kernel)) (e0 (H (I Tf)) (F ef a4) (by decide +kernel))))
lemma jg:N 57797729653 Ok 10:=V (I (H Tf)) eg
lemma kg:N ln Ok 11:=n7 (e4 nn (G (J Tf)) (e0 (J (H Tf)) (F Tc a4) (by decide +kernel)) (e0 (H (H Tf)) (F jg a4) (by decide +kernel)))
lemma ng:X pn (B 2015) 13 (B 2015):=e0 (I (J Tf)) (F (a8 (H (J Tf)) kg) a4) (by decide +kernel)
lemma pg:N sn Ok 6:=V (J (J Tf)) Te
lemma qg:N 83906560 fl 3:=V (G (G rg)) Ga
set_option maxHeartbeats 0 in
lemma sg:N tn fl 9:=b9 (I (G rg)) (F sc (F (a8 (I (J We)) pg) (F lc (F rc (F Hd (F qg a4)))))) (by decide +kernel)
lemma ug:N xn Xk 9:=V (H (G rg)) sg
lemma vg:N tn gl 9:=V (J (G rg)) Yf
lemma wg:N xn gl 9:=V (G (I rg)) Yf
lemma xg:N xn Wk 9:=V (I (I rg)) sg
set_option maxHeartbeats 0 in
lemma yg:N sn pl 8:=b9 (H (I rg)) a4 (by decide +kernel)
lemma Bg:N sn ol 8:=V (J (I rg)) yg
lemma Cg:N sn kl 8:=V (G (H rg)) yg
lemma Dg:N yn Vk 8:=V (I (H rg)) Pe
lemma Eg:N 385971648 Ok 5:=V (H (H rg)) Da
lemma Fg:N 385877463 Ok 6:=V (J (H rg)) xd
lemma Gg:N yn Uk 7:=V (G (J rg)) Ce
lemma Hg:N 117469632 Ok 4:=V (I (J rg)) Xa
set_option maxHeartbeats 0 in
lemma Ig:N tn Uk 9:=n7 (e4 pm (H (J Ng)) (e0 (J (H Ng)) (F Bg a4) (by decide +kernel)) (e4 qm (I (J Ng)) (e0 (J (H Ng)) (F Cg a4) (by decide +kernel)) (e4 lm (G (J Ng)) (e0 (J (H Ng)) (F yg a4) (by decide +kernel)) (e4 fn (H (H Ng)) (e0 (G (H Ng)) (F (a8 (I (H Ng)) Dg) a4) (by decide +kernel)) (e4 63 (J (I Ng)) (e0 (I (I Ng)) (F (a8 (H (I Ng)) Eg) a4) (by decide +kernel)) (e4 Dm (G (I Ng)) (e0 (H (G Ng)) (F (a8 (J (G Ng)) Fg) a4) (by decide +kernel)) (e4 km (I (G Ng)) (e0 (J (J rg)) (F (a8 (G (G Ng)) xd) a4) (by decide +kernel)) (e0 (H (J rg)) (F Gg (F (a8 (H (I Eb)) pg) (F (a8 (H (I Eb)) Hg) (F Rd a4)))) (by decide +kernel)))))))))
lemma Yg:N xn Uk 9:=V (J (J Ng)) Ig
lemma Zg:N 220533 Zk 8:=V (G (G eh)) Pe
lemma fh:N 220533 Vk 8:=V (I (G eh)) re
lemma gh:N tn Ok 8:=V (H (G eh)) vf
lemma jh:N xn Ok 8:=V (J (G eh)) vf
lemma kh:N 855850227 Ok 8:=V (G (I eh)) Ef
lemma lh:N 889412981 Ok 8:=V (I (I eh)) Ef
lemma mh:N 318768339 Ok 5:=V (H (I eh)) Jb
lemma nh:N 822284337 Ok 5:=V (J (I eh)) pe
lemma oh:N 620910912 Ok 5:=V (G (H eh)) Jb
set_option maxHeartbeats 0 in
lemma ph:N zn Ok 10:=n7 (e4 lm (I (H ob)) (e0 (H (J eh)) (F sg a4) (by decide +kernel)) (e4 pm (I (G Eb)) (e0 (I (J eh)) (F ug a4) (by decide +kernel)) (e4 km (J (I ob)) (e0 (G (J eh)) (F vg (F wg a4)) (by decide +kernel)) (e4 qm (G (I Eb)) (e0 (I (J eh)) (F xg a4) (by decide +kernel)) (e4 4032 (J (I Eb)) (e0 (G (J eh)) (F Ig (F Yg a4)) (by decide +kernel)) (e4 63 (J (H ob)) (e0 (J (H eh)) (F Zg a4) (by decide +kernel)) (e4 Dm (G (H We)) (e0 (H (H eh)) (F Pe a4) (by decide +kernel)) (e4 fn (H (I We)) (e0 (J (H eh)) (F fh a4) (by decide +kernel)) (e4 jm (I (I ob)) (e0 (H (H eh)) (F re a4) (by decide +kernel)) (e0 (I (H eh)) (F gh (F jh (F kh (F lh (F td (F mh (F nh (F oh a4)))))))) (by decide +kernel)))))))))))
lemma Ah:N Cn Ok 10:=V (J (J eh)) ph
lemma Bh:N 971247225 ml 9:=V (G (G Ch)) sg
lemma Dh:N Dn Qk 9:=V (I (G Ch)) Ig
lemma Eh:N En Ok 11:=n7 (e4 16515072 (G (G rf)) (e0 (G (I Ch)) (F (a8 (J (J We)) Ah) (F Bh a4)) (by decide +kernel)) (e4 nn (G (J Tf)) (e0 (J (G Ch)) (F Dh a4) (by decide +kernel)) (e0 (H (G Ch)) (F Ah a4) (by decide +kernel))))
lemma Ih:X pn (B 2031) 13 (B 2031):=e0 (I (I Ch)) (F (a8 (H (I Ch)) Eh) a4) (by decide +kernel)
lemma Nh:X pn (B 2039) 13 (B 2039):=e0 (I (I Ch)) (F (a8 (J (I Ch)) Eh) a4) (by decide +kernel)
lemma Th:X pn (B 2043) 13 (B 2043):=e0 (I (I Ch)) (F (a8 (G (H Ch)) Eh) a4) (by decide +kernel)
lemma Vh:X pn (B 2045) 13 (B 2045):=e0 (I (I Ch)) (F (a8 (I (H Ch)) Eh) a4) (by decide +kernel)
lemma Xh:X pn (B 2046) 13 (B 2046):=e0 (I (I Ch)) (F (a8 (H (H Ch)) Eh) a4) (by decide +kernel)
lemma Zh:X pn el 13 el:=e0 (I (I Ch)) (F (a8 (J (J Td)) Eh) a4) (by decide +kernel)
lemma ei:X pn (B 3039) 13 (B 3039):=e0 (I (J Tf)) (F (a8 (J (H Ch)) kg) a4) (by decide +kernel)
lemma ii:X pn (B 3055) 13 (B 3055):=e0 (I (I Ch)) (F (a8 (G (J Ch)) Eh) a4) (by decide +kernel)
lemma li:X pn (B 3063) 13 (B 3063):=e0 (I (I Ch)) (F (a8 (I (J Ch)) Eh) a4) (by decide +kernel)
lemma ni:X pn (B 3067) 13 (B 3067):=e0 (I (I Ch)) (F (a8 (H (J Ch)) Eh) a4) (by decide +kernel)
lemma qi:X pn ql 13 ql:=e0 (I (I Ch)) (F (a8 (J (J Ch)) Eh) a4) (by decide +kernel)
lemma si:X pn (B 3070) 13 (B 3070):=e0 (I (I Ch)) (F (a8 (G (G ti)) Eh) a4) (by decide +kernel)
lemma vi:X pn Vk 13 Vk:=e0 (I (I Ch)) (F (a8 (I (G ti)) Eh) a4) (by decide +kernel)
lemma xi:X pn Sk 13 Sk:=e0 (I (J Tf)) (F (a8 (G (H kd)) kg) a4) (by decide +kernel)
lemma zi:X pn ll 13 ll:=e0 (I (I Ch)) (F (a8 (G (H Wb)) Eh) a4) (by decide +kernel)
lemma Bi:X pn (B 3575) 13 (B 3575):=e0 (I (I Ch)) (F (a8 (H (G ti)) Eh) a4) (by decide +kernel)
lemma Di:N Fn Ok 11:=n7 (e4 nn (G (J Tf)) (e0 (G (I ti)) (F Dh a4) (by decide +kernel)) (e0 (J (G ti)) (F ph a4) (by decide +kernel)))
lemma Gi:X pn il 13 il:=e0 (I (I ti)) (F (a8 (G (G Wb)) Di) a4) (by decide +kernel)
lemma Ii:X pn Tk 13 Tk:=e0 (I (I ti)) (F (a8 (J (H kd)) Di) a4) (by decide +kernel)
lemma Ni:X pn jl 13 jl:=e0 (I (I ti)) (F (a8 (H (I ti)) Di) a4) (by decide +kernel)
lemma Ui:X pn Qk 13 Qk:=e0 (I (I ti)) (F (a8 (J (G fa)) Di) a4) (by decide +kernel)
lemma Wi:N Gn Ok 9:=V (J (I ti)) ef
lemma Xi:N 57982283136 Yk 8:=V (G (H ti)) ie
lemma Yi:N 40802347430 Xk 8:=V (I (H ti)) ie
lemma Zi:N Hn Ok 10:=n7 (e4 nm (H (J ob)) (e0 (G (J ti)) (F (a8 (I (J ob)) Wi) (F Xi a4)) (by decide +kernel)) (e4 pm (I (G Eb)) (e0 (J (H ti)) (F Yi a4) (by decide +kernel)) (e0 (H (H ti)) (F Wi a4) (by decide +kernel))))
lemma ij:X pn (B 3807) 13 (B 3807):=e0 (I (J ti)) (F (a8 (H (J ti)) Zi) a4) (by decide +kernel)
lemma lj:X pn (B 3823) 13 (B 3823):=e0 (J (J ti)) (F (a8 (G (G mj)) ph) a4) (by decide +kernel)
lemma oj:X pn (B 3831) 13 (B 3831):=e0 (I (G mj)) (F (a8 (H (G mj)) eg) a4) (by decide +kernel)
lemma rj:X pn (B 3835) 13 (B 3835):=e0 (I (G mj)) (F (a8 (J (G mj)) eg) a4) (by decide +kernel)
lemma tj:X pn pl 13 pl:=e0 (I (G mj)) (F (a8 (G (I mj)) eg) a4) (by decide +kernel)
lemma vj:X pn (B 3838) 13 (B 3838):=e0 (I (G mj)) (F (a8 (I (I mj)) eg) a4) (by decide +kernel)
lemma xj:X pn fl 13 fl:=e0 (I (G mj)) (F (a8 (I (J We)) eg) a4) (by decide +kernel)
lemma zj:X pn (B 3935) 13 (B 3935):=e0 (I (J ti)) (F (a8 (H (I mj)) Zi) a4) (by decide +kernel)
lemma Bj:X pn (B 3951) 13 (B 3951):=e0 (J (J ti)) (F (a8 (J (I mj)) ph) a4) (by decide +kernel)
lemma Dj:X pn (B 3959) 13 (B 3959):=e0 (I (G mj)) (F (a8 (G (H mj)) eg) a4) (by decide +kernel)
lemma Fj:X pn (B 3963) 13 (B 3963):=e0 (I (G mj)) (F (a8 (I (H mj)) eg) a4) (by decide +kernel)
lemma Hj:X pn ol 13 ol:=e0 (I (G mj)) (F (a8 (H (H mj)) eg) a4) (by decide +kernel)
lemma Jj:X pn (B 3966) 13 (B 3966):=e0 (I (G mj)) (F (a8 (J (H mj)) eg) a4) (by decide +kernel)
lemma Oj:X pn Xk 13 Xk:=e0 (I (G mj)) (F (a8 (G (G Eb)) eg) a4) (by decide +kernel)
lemma Tj:N 56922430837 Ok 10:=V (G (J mj)) eg
lemma Uj:X pn (B 3999) 13 (B 3999):=e0 (I (J mj)) (F (a8 (H (J mj)) Tj) a4) (by decide +kernel)
lemma Wj:X pn (B 4015) 13 (B 4015):=e0 (J (J ti)) (F (a8 (J (J mj)) ph) a4) (by decide +kernel)
lemma Yj:X pn (B 4023) 13 (B 4023):=e0 (I (G mj)) (F (a8 (G (G Zj)) eg) a4) (by decide +kernel)
lemma fk:X pn (B 4027) 13 (B 4027):=e0 (I (G mj)) (F (a8 (I (G Zj)) eg) a4) (by decide +kernel)
lemma ik:X pn kl 13 kl:=e0 (I (G mj)) (F (a8 (H (G Zj)) eg) a4) (by decide +kernel)
lemma kk:X pn (B 4030) 13 (B 4030):=e0 (I (G mj)) (F (a8 (J (G Zj)) eg) a4) (by decide +kernel)
lemma mk:X pn Wk 13 Wk:=e0 (I (G mj)) (F (a8 (J (G Eb)) eg) a4) (by decide +kernel)
lemma qk:X pn Yk 13 Yk:=e0 (I (J mj)) (F (a8 (I (J ob)) Tj) a4) (by decide +kernel)
lemma sk:X pn gl 13 gl:=e0 (J (J ti)) (F (a8 (G (I Zj)) ph) a4) (by decide +kernel)
lemma uk:X pn ml 13 ml:=e0 (I (I Zj)) (F (a8 (J (J We)) Ah) a4) (by decide +kernel)
lemma wk:X pn nl 13 nl:=e0 (J (J ti)) (F (a8 (H (I ue)) ph) a4) (by decide +kernel)
lemma yk:X pn Uk 13 Uk:=e0 (J (J ti)) (F (a8 (H (I Eb)) ph) a4) (by decide +kernel)
lemma Ak:X pn Zk 13 Zk:=e0 (J (J ti)) (F (a8 (H (I Zj)) ph) a4) (by decide +kernel)
lemma Ck:X pn Ok 13 Ok:=e0 (J (J ti)) (F ph a4) (by decide +kernel)
lemma Ek:Y.all (fun x=>(Nat.land x a5==x)&&(x != 0)&&(x != a5))=true:=by decide +kernel
abbrev Gk:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:a1 a5 g0 rn Dl 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ik:(l4 Dl 0 0 13 [] a5 (j1 a5 g0 [] Y)).all (fun s=>Gk.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:c0 a5 13:=Ms Hk Ek Ik (F ng (F Ih (F Nh (F Th (F Vh (F Xh (F Zh (F ei (F ii (F li (F ni (F qi (F si (F vi (F xi (F zi (F Bi (F Gi (F Ii (F Ni (F Ui (F ij (F lj (F oj (F rj (F tj (F vj (F xj (F zj (F Bj (F Dj (F Fj (F Hj (F Jj (F Oj (F Uj (F Wj (F Yj (F fk (F ik (F kk (F mk (F qk (F sk (F uk (F wk (F yk (F Ak (F Ck a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,P8 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5340740645:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i7 a5 (T6 a5) (f6 v2 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Qh i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f6 v2 i=0
      . exact Or.inl hx0
      . by_cases hx1:f6 v2 i=a5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Og Ae (Nat.le_of_not_lt h))
 have hfin:f6 (E5 C.gates v2) C.output=g0:=by
  rw [← Qg,f6,Pi,List.map_map]
  congr 1;unfold v2;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H8 (nu2:=1) (Pj C.gates hF D2.1 D2.2.1 12 v2 (T6 a5) Ae Rk hinv C.output hfin) hs (by rw [Ka];exact hN)
 rw [← D2.2.2] at hb
 exact Oc hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ti (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5340740645:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.L_meta_135992.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
end PEqualNP.Outside.L_meta_135992
theorem PEqualNP.Outside.L_meta_135992 : ((∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C →
  14 ≤ C.size)) :=
  fun C hb hrb hn hr => PEqualNP.Outside.L_meta_135992.Ti C hb hrb hn hr
