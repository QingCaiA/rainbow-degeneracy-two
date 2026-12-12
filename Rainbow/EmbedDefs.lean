import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
A finite graph is specified by its vertex set and one ordered representative
of each undirected edge. A pseudoforest is built from disjoint cycles by
adding isolated vertices or attaching leaves, in any order. In this
presentation cycle edges point around their cycles, tree edges away from
the roots. Edge colours are taken in a symmetric host.
-/

namespace Rainbow
open Finset
variable {W V C : Type*}

noncomputable def ringEdges [DecidableEq W] (l : ℕ) (a : ℕ → W) : Finset (W × W) :=
  (range l).image (fun i => (a i, a (i + 1)))

/-- Disjoint union of simple cycles. -/
inductive Rings [DecidableEq W] : Finset W → Finset (W × W) → Prop
  | empty : Rings ∅ ∅
  | add {R D} (old : Rings R D) {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
      (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
      (fresh : ∀ i < l, a i ∉ R) :
      Rings (R ∪ (range l).image a) (D ∪ ringEdges l a)

/-- Adjoin rooted trees to a given graph and allow extra tree components. -/
inductive ForestOver [DecidableEq W] (R : Finset W) (D : Finset (W × W)) :
    Finset W → Finset (W × W) → Prop
  | start : ForestOver R D R D
  | isolated {X E} (old : ForestOver R D X E) {u : W} (fresh : u ∉ X) :
      ForestOver R D (insert u X) E
  | leaf {X E} (old : ForestOver R D X E) {x u : W} (parent : x ∈ X)
      (fresh : u ∉ X) : ForestOver R D (insert u X) (insert (x, u) E)

def Pseudoforest [DecidableEq W] (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ R D, Rings R D ∧ ForestOver R D X E

/-- The oriented presentation contains a simple cycle. -/
def Cyclic (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ l : ℕ, 3 ≤ l ∧ ∃ a : ℕ → W, a l = a 0 ∧ Set.InjOn a ↑(range l) ∧
    ∀ i < l, a i ∈ X ∧ (a i, a (i+1)) ∈ E

def Copy (c : V → V → C) (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧
    Set.InjOn (fun e : W × W => c (f e.1) (f e.2)) ↑E

variable [DecidableEq W] {X R : Finset W} {E D : Finset (W × W)}

/-- The range of the ring enumeration includes the successor of each vertex. -/
theorem ring_next {l : ℕ} {a : ℕ → W} (cl : a l = a 0) {i : ℕ} (hi : i < l) :
    a (i + 1) ∈ (range l).image a := by
  by_cases he : i + 1 = l
  · rw [he, cl]
    exact mem_image_of_mem a (mem_range.mpr (by omega))
  · exact mem_image_of_mem a (mem_range.mpr (by omega))

theorem Rings.info (r : Rings R D) :
    D.card ≤ R.card ∧ ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R := by
  induction r with
  | empty => simp
  | @add R D _ l _ a cl inj fresh ih =>
    have hd : Disjoint R ((range l).image a) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact fresh i (mem_range.mp hi) hx
    constructor
    · rw [card_union_of_disjoint hd, card_image_iff.mpr inj]
      exact (card_union_le _ _).trans (Nat.add_le_add ih.1 card_image_le)
    · intro e he
      rcases mem_union.mp he with ho | hn
      · exact ⟨mem_union_left _ (ih.2 e ho).1, mem_union_left _ (ih.2 e ho).2⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      exact ⟨mem_union_right _ (mem_image_of_mem a hi),
        mem_union_right _ (ring_next cl (mem_range.mp hi))⟩

theorem ForestOver.info (t : ForestOver R D X E) (r : Rings R D) :
    E.card ≤ X.card ∧ ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X := by
  induction t with
  | start => exact r.info
  | @isolated X E _ u fresh ih =>
    rw [card_insert_of_not_mem fresh]
    refine ⟨ih.1.trans (Nat.le_succ _), fun e he => ?_⟩
    exact ⟨mem_insert_of_mem (ih.2 e he).1, mem_insert_of_mem (ih.2 e he).2⟩
  | @leaf X E _ x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh]
    refine ⟨(card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1), fun e he => ?_⟩
    rcases mem_insert.mp he with rfl | ho
    · exact ⟨mem_insert_of_mem parent, mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih.2 e ho).1, mem_insert_of_mem (ih.2 e ho).2⟩

theorem ForestOver.mono (t : ForestOver R D X E) : R ⊆ X ∧ D ⊆ E := by
  induction t with
  | start => exact ⟨Subset.rfl, Subset.rfl⟩
  | isolated _ _ ih => exact ⟨ih.1.trans (subset_insert ..), ih.2⟩
  | leaf _ _ _ ih => exact ⟨ih.1.trans (subset_insert ..), ih.2.trans (subset_insert ..)⟩

/-- A single cycle is a cyclic pseudoforest, with arbitrary injective labels. -/
theorem one_ring {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W) (cl : a l = a 0)
    (inj : Set.InjOn a ↑(range l)) :
    Pseudoforest ((range l).image a) (ringEdges l a) ∧
    Cyclic ((range l).image a) (ringEdges l a) := by
  have r : Rings ((range l).image a) (ringEdges l a) := by
    simpa using Rings.add Rings.empty hl a cl inj (by simp)
  exact ⟨⟨_, _, r, .start⟩, l, hl, a, cl, inj, fun i hi =>
    ⟨mem_image_of_mem _ (mem_range.mpr hi), mem_image_of_mem _ (mem_range.mpr hi)⟩⟩

end Rainbow
