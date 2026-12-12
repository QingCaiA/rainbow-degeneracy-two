import Rainbow.UpperCuts
import Rainbow.Counts

/-! Assign an arbitrary list of multiplicities to a rectangle.
A row has at most two colours. Rows and columns have independent labels. -/

open Finset
namespace Rainbow.Rectangle
open Cuts

variable {k : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

noncomputable def live (w : Money k) : Finset (Fin k) := univ.filter fun i => 0 < w i

theorem mem_live {w : Money k} {i : Fin k} : i ∈ live w ↔ 0 < w i := by
  simp [live]

theorem total_live (w : Money k) : (∑ i ∈ live w, w i) = ∑ i, w i :=
  sum_subset (subset_univ _) (by
    intro i _ h
    exact Nat.eq_zero_of_not_pos (mt mem_live.mpr h))

/-- Consume one row of width q, keeping at most m active labels. -/
theorem debit {w : Money k} {m q : ℕ} (hq : 0 < q)
    (hw : (∑ i, w i) = (m+1)*q) (hn : (live w).card ≤ m+1) :
    ∃ (i j : Fin k) (d : ℕ) (v : Money k), d ≤ q ∧
      (∑ a, v a) = m*q ∧ (live v).card ≤ m ∧
      ∀ a, w a = v a + (if a = i then d else 0) + (if a = j then q-d else 0) := by
  have pay : ∃ j ∈ live w, q ≤ w j := by
    by_contra! bad
    have ht : (∑ i ∈ live w, w i) ≤ ∑ _i ∈ live w, (q-1) :=
      sum_le_sum fun i hi => by have := bad i hi; omega
    rw [total_live, hw, sum_const, smul_eq_mul] at ht
    have := ht.trans (Nat.mul_le_mul_right _ hn)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left
      (show q-1 < q by omega) (show 0 < m+1 by omega))) this
  obtain ⟨j,hj,large⟩ := pay
  by_cases small : ∃ i ∈ live w, w i < q
  · obtain ⟨i,hi,lt⟩ := small
    have ne : i ≠ j := by rintro rfl; omega
    let u := spend w i (w i)
    have ok : q-w i ≤ u j := by simp [u,spend,ne.symm]; omega
    let v := spend u j (q-w i)
    refine ⟨i,j,w i,v,lt.le,?_,?_,?_⟩
    · have hu : (∑ a, u a) + w i = ∑ a, w a := spent le_rfl
      have hv : (∑ a, v a) + (q-w i) = ∑ a, u a := spent ok
      rw [Nat.succ_mul] at hw
      omega
    · have sub : live v ⊆ (live w).erase i := by
        intro a ha
        have pos := mem_live.mp ha
        have up : 0 < u a := lt_of_lt_of_le pos (Nat.sub_le _ _)
        refine mem_erase.mpr ⟨?_,mem_live.mpr (up.trans_le (Nat.sub_le _ _))⟩
        rintro rfl
        simp [u,spend] at up
      have := card_le_card sub
      have := card_erase_add_one hi
      omega
    · intro a
      have hu : u a + (if a = i then w i else 0) = w a := refund le_rfl a
      have hv : v a + (if a = j then q-w i else 0) = u a := refund ok a
      omega
  · push_neg at small
    let v := spend w j q
    refine ⟨j,j,q,v,le_rfl,?_,?_,?_⟩
    · have hv : (∑ a, v a) + q = ∑ a, w a := spent large
      rw [Nat.succ_mul] at hw
      omega
    · have few : live v ⊆ live w :=
        fun _ h => mem_live.mpr ((mem_live.mp h).trans_le (Nat.sub_le _ _))
      by_contra! bad
      have eq : live v = live w :=
        eq_of_subset_of_card_le few (by omega)
      have more : (∑ _i ∈ live w, q) < ∑ i ∈ live w, w i := by
        apply sum_lt_sum small
        have hjv : j ∈ live v := eq.symm ▸ hj
        have pos := mem_live.mp hjv
        simp [v,spend] at pos
        exact ⟨j,hj,pos⟩
      have num : (live w).card = m+1 := by have := card_le_card few; omega
      rw [total_live,hw,sum_const,smul_eq_mul,num] at more
      exact lt_irrefl _ more
    · intro a
      simpa only [Nat.sub_self,ite_self,add_zero] using (refund large a).symm

def Rows (A : Finset V) (B : Finset W) (w : Money k) : Prop :=
  ∃ f : V → W → Fin k,
    (∀ i, (∑ x ∈ A, (B.filter fun y => f x y = i).card) = w i) ∧
    ∀ x ∈ A, ∃ i j, ∀ y ∈ B, f x y = i ∨ f x y = j

private theorem pieces (B : Finset W) (S : Finset W) (sub : S ⊆ B)
    (i j a : Fin k) :
    (B.filter fun y => (if y ∈ S then i else j) = a).card =
      (if a = i then S.card else 0) + (if a = j then B.card-S.card else 0) := by
  have eq : (B.filter fun y => (if y ∈ S then i else j) = a) =
      (S.filter fun _ => a = i) ∪ ((B \ S).filter fun _ => a = j) := by
    ext y
    simp only [mem_filter, mem_union, mem_sdiff]
    by_cases h : y ∈ S
    · simp [h,sub h,eq_comm]
    · simp [h,eq_comm]
  rw [eq,card_union_of_disjoint (Disjoint.mono (filter_subset _ _)
    (filter_subset _ _) disjoint_sdiff)]
  simp only [card_filter, sum_const, smul_eq_mul, card_sdiff sub]
  split_ifs <;> simp

/-- The number of positive quotas need only be at most the number of rows. -/
theorem fill (hk : 1 ≤ k) {A : Finset V} {B : Finset W} {w : Money k}
    (hb : 0 < B.card) (hw : (∑ i, w i) = A.card * B.card)
    (hn : (live w).card ≤ A.card) : Rows A B w := by
  induction A using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨fun _ _ => ⟨0,hk⟩,fun i => ?_, by simp⟩
    have le := single_le_sum (f := w) (fun a _ => Nat.zero_le _) (mem_univ i)
    rw [hw,card_empty,zero_mul] at le
    simpa only [sum_empty] using (Nat.eq_zero_of_le_zero le).symm
  | @insert x A fresh ih =>
    rw [card_insert_of_not_mem fresh] at hw hn
    obtain ⟨i,j,d,v,hd,hv,hnv,cost⟩ := debit hb hw hn
    obtain ⟨S,sub,hs⟩ := exists_subset_card_eq hd
    obtain ⟨f,hf,two⟩ := ih hv hnv
    let g := fun (z : V) (y : W) => if z = x then (if y ∈ S then i else j) else f z y
    refine ⟨g,?_,?_⟩
    · intro a
      have keep (z : V) (hz : z ∈ A) : g z = f z := by
        have ne : z ≠ x := by rintro rfl; exact fresh hz
        funext y
        simp [g,ne]
      have old : (∑ z ∈ A, (B.filter fun y => g z y = a).card) = v a := by
        refine Eq.trans ?_ (hf a)
        exact sum_congr rfl fun z hz => by rw [keep z hz]
      have now : g x = fun y => if y ∈ S then i else j := by funext y; simp [g]
      rw [sum_insert fresh, old, now, pieces B S sub i j a, hs, cost a]
      omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | old
      · refine ⟨i,j,fun y _ => ?_⟩
        by_cases h : y ∈ S <;> simp [g,h]
      · have ne : z ≠ x := by rintro rfl; exact fresh old
        simpa [g,ne] using two z old

end Rainbow.Rectangle
