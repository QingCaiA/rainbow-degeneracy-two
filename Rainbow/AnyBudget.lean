import Rainbow.Counts
import Mathlib.Data.Nat.Choose.Basic

/-! Every valid distribution is realised by at least one symmetric colouring
if we impose no restriction on rainbow subgraphs. -/

namespace Rainbow
open Finset

private theorem allocate {V C : Type*} [DecidableEq V] [DecidableEq C]
    (d : C) (w : C → ℕ) (I : Finset C) (S : Finset V) (hs : (∑ i ∈ I, w i) = S.card) :
    ∃ f : V → C, ∀ i, (S.filter fun x => f x = i).card = if i ∈ I then w i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := card_eq_zero.mp (by simpa using hs.symm)
    exact ⟨fun _ => d, by simp [this]⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hs
    obtain ⟨T,sub,ht⟩ := exists_subset_card_eq (show w i ≤ S.card by omega)
    obtain ⟨f,hf⟩ := ih (S \ T) (by rw [card_sdiff sub]; omega)
    refine ⟨fun x => if x ∈ T then i else f x, ?_⟩
    intro j
    rw [← sdiff_union_of_subset sub,filter_union,
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sdiff_disjoint)]
    have hr : (S \ T).filter (fun x => (if x ∈ T then i else f x) = j) =
        (S \ T).filter (fun x => f x = j) := by
      apply filter_congr
      intro x hx
      rw [if_neg (mem_sdiff.mp hx).2]
    have hl : T.filter (fun x => (if x ∈ T then i else f x) = j) =
        T.filter (fun _ => i = j) := by
      apply filter_congr
      intro x hx
      rw [if_pos hx]
    rw [hr,hl,hf]
    by_cases h : i = j
    · subst j
      simp [hi,ht]
    · simp [h,Ne.symm h]

private theorem upper_half {V : Type*} [LinearOrder V] (P : Finset (V × V))
    (h : ∀ x y, (x,y) ∈ P → (y,x) ∈ P ∧ x ≠ y) :
    P.card = 2 * (P.filter (fun p => p.1 < p.2)).card := by
  let A := P.filter fun p => p.1 < p.2
  let B := P.filter fun p => p.2 < p.1
  have eq : A ∪ B = P := by
    ext ⟨x,y⟩
    simp only [A,B,mem_union,mem_filter]
    exact ⟨fun e => e.elim And.left And.left,fun e =>
      (lt_or_gt_of_ne (h x y e).2).imp (And.intro e) (And.intro e)⟩
  have dj : Disjoint A B := by
    apply disjoint_left.mpr
    exact fun _ a b => lt_asymm (mem_filter.mp a).2 (mem_filter.mp b).2
  have ab : A.card = B.card := by
    apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
    rintro ⟨x,y⟩
    simp only [A,B,mem_filter,Prod.swap_prod_mk]
    exact ⟨fun a => ⟨(h _ _ a.1).1,a.2⟩,fun a => ⟨(h _ _ a.1).1,a.2⟩⟩
  have hc := card_union_of_disjoint dj
  rw [eq,← ab,← two_mul] at hc
  exact hc


theorem any_budget {k n : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) := by
  let P := (univ : Finset (Fin n)).offDiag
  let U := P.filter fun p => p.1 < p.2
  have count : U.card = n.choose 2 := by
    have ht : P.card = 2*U.card := upper_half P (by
      intro x y he
      have hn := (mem_offDiag.mp he).2.2
      exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn.symm⟩,hn⟩)
    unfold P at ht
    rw [offDiag_card,card_univ,Fintype.card_fin] at ht
    rw [Nat.choose_two_right,Nat.mul_sub, mul_one, ht, Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨f,hf⟩ := allocate (V := Fin n × Fin n) ⟨0,hk⟩ w univ U (ws.trans count.symm)
  let c : Fin n → Fin n → Fin k := fun x y => f (min x y, max x y)
  have sym (x y : Fin n) : c x y = c y x := by unfold c; rw [min_comm,max_comm]
  refine ⟨c,sym,fun i => ?_⟩
  have h : ∀ x y, (x,y) ∈ pairs c univ {i} → (y,x) ∈ pairs c univ {i} ∧ x ≠ y := by
    intro x y he
    obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
    exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [sym]⟩,hn⟩
  have he : (pairs c univ {i}).filter (fun p => p.1 < p.2) = U.filter (fun p => f p = i) := by
    ext ⟨x,y⟩
    by_cases hxy : x < y
    · simp [U,P,c,hxy,min_eq_left hxy.le,max_eq_right hxy.le]
    · simp [U,P,hxy]
  rw [mass,upper_half _ h,he,hf,if_pos (mem_univ i)]

end Rainbow
