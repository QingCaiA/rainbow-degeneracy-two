import Rainbow.Trail
import Rainbow.Counts

/-! In the absence of a long enough monochromatic star, close a rainbow
path in three more edges. A double count handles the collision between
the last two colours. -/

set_option linter.unusedSectionVars false
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

variable {s t m : ℕ} {f : ℕ → V}

structure Sparse (c : V → V → C) (S : Finset V) (F : Finset C) (s t : ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  lim : ∀ x ∈ S, ∀ i ∉ F, (nbr c S {i} x).card ≤ s
  ban : ∀ x ∈ S, (nbr c S F x).card ≤ t

lemma Sparse.used (D : Sparse c S F s t) (P : Trail c S F f m) {x : V} (hx : x ∈ S) :
    (nbr c S (F ∪ links c f m) x).card ≤ t + m*s := by
  let g := fun i => nbr c S {i} x
  have h : nbr c S (F ∪ links c f m) x ⊆
      nbr c S F x ∪ (links c f m).biUnion g := by
    intro y hy
    obtain ⟨a,e,d⟩ := mem_nbr.mp hy
    rcases mem_union.mp d with u|u
    · exact mem_union_left _ (mem_nbr.mpr ⟨a,e,u⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,u,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (D.ban x hx)
    ((card_biUnion_le_card_mul _ g _ (fun i hi => D.lim x hx i
      (disjoint_left.mp P.clean hi))).trans (Nat.mul_le_mul_right _ (links_le _ _ _)))))

noncomputable def choices (c : V → V → C) (S : Finset V) (F : Finset C) (f : ℕ → V) (m : ℕ) :=
  S \ (verts f m ∪ nbr c S (F ∪ links c f m) (f m))

lemma Sparse.room (D : Sparse c S F s t) (P : Trail c S F f m) :
    S.card ≤ (choices c S F f m).card + (m+1 + (t+m*s)) := by
  unfold choices
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (verts_le f m) (D.used P (P.sub m le_rfl)))) _)

lemma fresh {i : ℕ} (hi : i ≤ m) {y : V} (hy : y ∈ S) (hv : y ∉ verts f m)
    (hu : y ∉ nbr c S (F ∪ links c f m) (f i)) :
    c (f i) y ∉ F ∧ c (f i) y ∉ links c f m := by
  have h : c (f i) y ∉ F ∪ links c f m := fun e =>
    hu (mem_nbr.mpr ⟨hy,fun z => hv (z ▸ mem_vert f hi),e⟩)
  simpa using h

lemma next_trail (P : Trail c S F f m) {x : V} (hx : x ∈ choices c S F f m) :
    Trail c S F (snoc f m x) (m+1) := by
  obtain ⟨a,e⟩ := mem_sdiff.mp hx
  have v := fun h => e (mem_union_left _ h)
  obtain ⟨u,d⟩ := fresh le_rfl a v (fun h => e (mem_union_right _ h))
  exact P.step a v u d

lemma Sparse.path (D : Sparse c S F s t) (hm : m+1+(t+m*s) < S.card) :
    ∃ f, Trail c S F f m := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨_,Trail.start c F hx⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨f,P⟩ := ih (by omega)
    have n := D.room P
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (choices c S F f m).card by omega)
    exact ⟨_,next_trail P hx⟩

/-- If no closing vertex works, its two incident colours have to coincide
except at vertices already excluded by the path. -/
lemma collision (D : Sparse c S F s t) (P : Trail c S F f m)
    (bad : ¬ RingIn c S F (m+2)) :
    S.card ≤ (S.filter (fun y => f m ≠ y ∧ c (f 0) y ∉ F ∧ c (f m) y = c (f 0) y)).card
      + (m+1 + 2*(t+m*s)) := by
  let Y := S.filter (fun y => f m ≠ y ∧ c (f 0) y ∉ F ∧ c (f m) y = c (f 0) y)
  let N := nbr c S (F ∪ links c f m) (f 0)
  have sub : choices c S F f m ⊆ Y ∪ N := by
    intro y hy
    by_cases n : y ∈ N
    · exact mem_union_right _ n
    have a := (mem_sdiff.mp hy).1
    have v : y ∉ verts f m := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
    obtain ⟨u,d⟩ := fresh (Nat.zero_le m) a v n
    refine mem_union_left _ (mem_filter.mpr ⟨a,fun e => v (e ▸ mem_vert f le_rfl),u,?_⟩)
    by_contra neq
    apply bad
    apply (next_trail P hy).close
    · rwa [snoc_last,snoc_old _ _ (Nat.zero_le m), D.sym]
    rw [snoc_last,snoc_old _ _ (Nat.zero_le m), D.sym,links_snoc,mem_insert]
    exact fun h => h.elim (fun e => neq e.symm) d
  have u := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (D.used P (P.sub 0 (Nat.zero_le m))) _))
  change S.card ≤ Y.card + _
  have r := D.room P
  omega

theorem Sparse.cycle (D : Sparse c S F s t)
    (size : (2*m+4)*s + 2*t + 2*m+2 < S.card) : RingIn c S F (m+3) := by
  obtain ⟨f,P⟩ := D.path (m := m) (by nlinarith)
  by_contra bad
  let X := choices c S F f m
  let Q := fun x y => x ≠ y ∧ c (f 0) y ∉ F ∧ c x y = c (f 0) y
  have half : S.card < 2*X.card := by
    have r := D.room P
    unfold X
    nlinarith
  have lower : X.card*(2*s+1) ≤ ∑ x ∈ X, (S.filter (Q x)).card := by
    rw [← sum_const_nat (s := X) (f := fun _ => 2*s+1) (fun _ _ => rfl)]
    apply sum_le_sum
    intro x hx
    have q := collision D (next_trail P hx) bad
    rw [snoc_last,snoc_old _ _ (Nat.zero_le m)] at q
    unfold Q
    nlinarith
  have eq : (∑ x ∈ X, (S.filter (Q x)).card) =
      ∑ y ∈ S, (X.filter (fun x => Q x y)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [eq] at lower
  have upper : (∑ y ∈ S, (X.filter (fun x => Q x y)).card) ≤ S.card*s := by
    rw [← sum_const_nat (s := S) (f := fun _ => s) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    by_cases u : c (f 0) y ∈ F
    · simp [Q,u]
    apply le_trans _ (D.lim y hy _ u)
    apply card_le_card
    intro x hx
    obtain ⟨a,e,_,z⟩ := mem_filter.mp hx
    exact mem_nbr.mpr ⟨(mem_sdiff.mp a).1,e.symm,mem_singleton.mpr ((D.sym y x).trans z)⟩
  nlinarith [Nat.mul_le_mul_right s half.le]

lemma big_star {l : ℕ} (sym : ∀ x y, c x y = c y x) (bad : ¬ RingIn c S F l)
    (hl : 3 ≤ l) (hT : T ⊆ S) (ht : ∀ x ∈ T, (nbr c T F x).card ≤ t)
    (size : (2*(l-3)+4)*s + 2*t + 2*(l-3)+2 < T.card) :
    ∃ v ∈ S, ∃ r ∉ F, s < (nbr c S {r} v).card := by
  by_contra! no
  have D : Sparse c T F s t := ⟨sym,fun x hx i hi =>
    le_trans (card_le_card (filter_subset_filter _ hT)) (no x (hT hx) i hi),ht⟩
  have e := (D.cycle size).mono hT
  rw [Nat.sub_add_cancel hl] at e
  exact bad e

end Rainbow
