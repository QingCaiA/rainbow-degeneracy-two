import Rainbow.UpperPlan
import Rainbow.Counts
import Rainbow.Embed
import Mathlib.Data.Fintype.Card

/-!
Realise every binary monochromatic cut plan as an edge colouring. A closed
walk which crosses a cut must cross it at least twice. Thus a rainbow
simple cycle could only lie wholly in one of the two recursively coloured
parts. Exact budgets are counted in both orientations.
-/

namespace Rainbow
open Finset

namespace Realization

variable {V : Type*} [DecidableEq V] {k n : ℕ}
    {A B S : Finset V} {c d : V → V → Fin k} {i : Fin k}

noncomputable def glue (A : Finset V) (c d : V → V → Fin k) (i : Fin k) (x y : V) : Fin k :=
  if x ∈ A then (if y ∈ A then c x y else i)
  else (if y ∈ A then i else d x y)

theorem glue_sym (sc : ∀ x y, c x y = c y x) (sd : ∀ x y, d x y = d y x)
    (A : Finset V) (i : Fin k) (x y : V) : glue A c d i x y = glue A c d i y x := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [glue, hx, hy, sc x y, sd x y]

private noncomputable def weight (c : V → V → Fin k) (A B : Finset V) (j : Fin k) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ c x y = j then 1 else 0

private theorem weight_mass (c : V → V → Fin k) (A : Finset V) (j : Fin k) :
    mass c A {j} = weight c A A j := by
  simp only [mass, pairs, card_filter, sum_product, mem_singleton, weight]

private theorem weight_eq (eq : ∀ x ∈ A, ∀ y ∈ B, c x y = d x y) (j : Fin k) :
    weight c A B j = weight d A B j := by
  unfold weight
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [eq x hx y hy]

private theorem weight_const (dis : Disjoint A B)
    (eq : ∀ x ∈ A, ∀ y ∈ B, c x y = i) (j : Fin k) :
    weight c A B j = if j = i then A.card * B.card else 0 := by
  have h : weight c A B j = ∑ _ ∈ A, ∑ _ ∈ B, if j = i then 1 else 0 := by
    unfold weight
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
    simp only [eq x hx y hy, ne, ne_eq, not_false_eq_true, true_and, eq_comm (a := i)]
  rw [h]
  by_cases ji : j = i <;> simp [ji]

theorem glue_mass (dis : Disjoint A B) (c d : V → V → Fin k) (i j : Fin k) :
    mass (glue A c d i) (A ∪ B) {j} =
      mass c A {j} + mass d B {j} + 2 * (if j = i then A.card * B.card else 0) := by
  let f := glue A c d i
  have apart (y : V) (hy : y ∈ B) : y ∉ A := disjoint_left.mp dis.symm hy
  have split : mass f (A ∪ B) {j} =
      weight f A A j + weight f A B j + (weight f B A j + weight f B B j) := by
    simp only [weight_mass, weight, sum_union dis, sum_add_distrib]
  have aa : weight f A A j = weight c A A j :=
    weight_eq (fun x hx y hy => by simp [f, glue, hx, hy]) j
  have bb : weight f B B j = weight d B B j :=
    weight_eq (fun x hx y hy => by simp [f, glue, apart x hx, apart y hy]) j
  have ab := weight_const (c := f) (i := i) dis
    (fun x hx y hy => by simp [f, glue, hx, apart y hy]) j
  have ba := weight_const (c := f) (i := i) dis.symm
    (fun x hx y hy => by simp [f, glue, apart x hx, hy]) j
  rw [split, aa, bb, ab, ba, mul_comm B.card A.card, weight_mass, weight_mass]
  omega

/-- A closed binary sequence cannot change value at exactly one step. -/
private theorem same_side {l : ℕ} (P : ℕ → Prop) (cl : P l ↔ P 0)
    (once : ∀ a < l, ∀ b < l, ¬(P a ↔ P (a+1)) → ¬(P b ↔ P (b+1)) → a = b) :
    ∀ n ≤ l, P n ↔ P 0 := by
  have stable (a : ℕ) (ha : a < l) : P a ↔ P (a+1) := by
    by_contra change
    have before (m : ℕ) (hm : m ≤ a) : P m ↔ P 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have step : P m ↔ P (m+1) := by
          by_contra bad
          have := once a ha m (by omega) change bad
          omega
        exact step.symm.trans (ih (by omega))
    have after (m : ℕ) (lo : a+1 ≤ m) (hi : m ≤ l) : P (a+1) ↔ P m := by
      induction m, lo using Nat.le_induction with
      | base => rfl
      | succ m lo ih =>
        apply (ih (by omega)).trans
        by_contra bad
        have := once a ha m (by omega) change bad
        omega
    exact change ((before a le_rfl).trans (cl.symm.trans (after l ha le_rfl).symm))
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => exact (stable n hn).symm.trans (ih (by omega))

theorem glue_cycle (c d : V → V → Fin k) (i : Fin k) {l : ℕ}
    (cycle : RingIn (glue A c d i) (A ∪ B) ∅ l) :
    RingIn c A ∅ l ∨ RingIn d B ∅ l := by
  obtain ⟨a, cl, vi, ei, mem⟩ := cycle
  have cross (n : ℕ) (chg : ¬(a n ∈ A ↔ a (n+1) ∈ A)) :
      glue A c d i (a n) (a (n+1)) = i := by
    by_cases h : a n ∈ A <;> by_cases g : a (n+1) ∈ A <;> simp_all only
      [glue, h, g, if_true, if_false, iff_self, not_true_eq_false]
  have side : ∀ n ≤ l, a n ∈ A ↔ a 0 ∈ A := by
    refine same_side (fun t => a t ∈ A) (by simp only [cl]) ?_
    intro m hm n hn cm cn
    exact ei (mem_range.mpr hm) (mem_range.mpr hn) ((cross m cm).trans (cross n cn).symm)
  by_cases loc : a 0 ∈ A
  · left
    have inside (j : ℕ) (hj : j ≤ l) := (side j hj).mpr loc
    refine ⟨a, cl, vi, ei.congr ?_, fun j hj => ⟨inside j hj.le, by simp⟩⟩
    intro j hj
    have lt := mem_range.mp hj
    simp only [glue, inside j lt.le, inside (j+1) lt, if_true]
  · right
    have outside (j : ℕ) (hj : j ≤ l) : a j ∉ A := mt (side j hj).mp loc
    refine ⟨a, cl, vi, ei.congr ?_, fun j hj => ⟨?_, by simp⟩⟩
    · intro j hj
      have lt := mem_range.mp hj
      simp only [glue, outside j lt.le, outside (j+1) lt, if_false]
    · exact (mem_union.mp (mem j hj).1).resolve_left (outside j hj.le)

theorem on_set (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) (S : Finset V)
    (hs : S.card = n) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c S {i} = 2*w i) ∧ ∀ l, 3 ≤ l → ¬ RingIn c S ∅ l := by
  induction p generalizing S with
  | @single n small =>
    have eq := card_le_one.mp (hs.le.trans small)
    let c : V → V → Fin k := fun _ _ => ⟨0, hk⟩
    refine ⟨c, fun _ _ => rfl, fun i => ?_, ?_⟩
    · have emp : pairs c S {i} = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        rintro ⟨x,y⟩ h
        obtain ⟨hx,hy,ne,_⟩ := mem_pairs.mp h
        exact ne (eq x hx y hy)
      simp [mass, emp]
    · rintro l hl ⟨a, _, vi, _, mem⟩
      have bad : 0 = (1:ℕ) := vi (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (eq _ (mem 0 (by omega)).1 _ (mem 1 (by omega)).1)
      omega
  | @join a b f g i _ _ left right =>
    obtain ⟨A, sub, ha⟩ := le_card_iff_exists_subset_card.mp (show a ≤ S.card by omega)
    let B := S \ A
    have hU : A ∪ B = S := union_sdiff_of_subset sub
    have hd : Disjoint A B := disjoint_sdiff
    have hb : B.card = b := by
      have := card_union_of_disjoint hd
      rw [hU] at this
      omega
    obtain ⟨c, sc, wc, nc⟩ := left A ha
    obtain ⟨d, sd, wd, nd⟩ := right B hb
    refine ⟨glue A c d i, glue_sym sc sd A i, ?_, ?_⟩
    · intro j
      have m := glue_mass hd c d i j
      rw [hU, wc, wd, ha, hb] at m
      dsimp only
      omega
    · intro l hl cyc
      rw [← hU] at cyc
      exact (glue_cycle c d i cyc).elim (nc l hl) (nd l hl)

end Realization

/-- Exact prescribed edge counts on the complete graph. The same colouring
avoids all rainbow cycles, of every length at least three. -/
theorem realize {k n : ℕ} (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) :
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ∀ l, 3 ≤ l → ¬ RingIn c univ ∅ l :=
  Realization.on_set hk p univ (by simp)

end Rainbow
