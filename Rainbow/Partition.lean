import Rainbow.Rectangle
import Rainbow.Realize

/-! A complete graph with two internally cycle-free rainbow palettes
and at most two colours per row across the partition. -/
namespace Rainbow.Rectangle
open Finset Cuts
variable {k : ℕ} {V : Type*} [DecidableEq V] {A B : Finset V}

private theorem half_reserve {P : Pool k} {C n : ℕ}
    (hp : ready P C) (hc : k*k ≤ 2*C + k) :
    ready (add n P) (edges n + C) := by
  induction n with
  | zero =>
    intro e he
    exact base (by decide) (hp e (by simpa [edges] using he))
  | succ n ih =>
    intro e he
    rw [stepEdges] at he
    by_cases hz : n = 0
    · subst n
      exact base (by decide) (hp e (by simpa [edges] using he))
    have hsq : 2*k*n ≤ k*k + n*n := by
      have h : (2:ℤ)*k*n ≤ (k:ℤ)*k + (n:ℤ)*n := by
        nlinarith [sq_nonneg ((k:ℤ)-n)]
      exact_mod_cast h
    have hn : k*(n-1) < ∑ i, e i := by
      rw [Nat.mul_sub_left_distrib,mul_one]
      nlinarith only [Nat.sub_add_cancel (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hz)),
        twice n, he, hc, hsq, Nat.pos_of_ne_zero hz, Nat.zero_le k]
    obtain ⟨i,hi⟩ := afford hn
    have ok : n ≤ e i := by omega
    apply star ok
    apply ih
    have := spent ok
    omega

private noncomputable def paste (A : Finset V) (c d f : V → V → Fin k) (x y : V) : Fin k :=
  if x ∈ A then (if y ∈ A then c x y else f x y)
  else (if y ∈ A then f y x else d x y)

private noncomputable def block (c : V → V → Fin k) (A B : Finset V) (j : Fin k) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ c x y = j then 1 else 0

private theorem diagonal (c : V → V → Fin k) (A : Finset V) (j : Fin k) :
    mass c A {j} = block c A A j := by
  simp only [mass, pairs, card_filter, sum_product, mem_singleton, block]

private theorem paste_mass (dis : Disjoint A B)
    (c d f : V → V → Fin k) (j : Fin k) :
    mass (paste A c d f) (A ∪ B) {j} =
    mass c A {j} + mass d B {j} + 2 * (∑ x ∈ A, (B.filter fun y => f x y = j).card) := by
  let g := paste A c d f
  have out (y : V) (hy : y ∈ B) : y ∉ A := disjoint_left.mp dis.symm hy
  have diff (x y : V) (hx : x ∈ A) (hy : y ∈ B) : x ≠ y := by
    rintro rfl
    exact out _ hy hx
  have split : mass g (A ∪ B) {j} =
      block g A A j + block g A B j + (block g B A j + block g B B j) := by
    simp only [diagonal, block, sum_union dis, sum_add_distrib]
  have aa : block g A A j = block c A A j :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [g,paste,hx,hy]
  have bb : block g B B j = block d B B j :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [g,paste,out x hx,out y hy]
  have ab : block g A B j = ∑ x ∈ A, (B.filter fun y => f x y = j).card := by
    simp only [card_filter,block]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      by simp [g,paste,hx,out y hy,diff x y hx hy]
  have ba : block g B A j = block g A B j := by
    unfold block
    rw [sum_comm]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      by simp [g,paste,hx,out y hy,ne_comm (a := y)]
  rw [split, aa, bb, ba, ab, diagonal, diagonal]
  omega

def Shape (A B : Finset V) (c : V → V → Fin k) : Prop :=
  (∀ l, 3 ≤ l → ¬ RingIn c A ∅ l) ∧
  (∀ l, 3 ≤ l → ¬ RingIn c B ∅ l) ∧
  ∀ x ∈ A, ∃ i j, ∀ y ∈ B, c x y = i ∨ c x y = j

omit [DecidableEq V] in
private theorem transfer {c d : V → V → Fin k}
    (eq : ∀ x ∈ A, ∀ y ∈ A, c x y = d x y) {l : ℕ}
    (p : RingIn c A ∅ l) : RingIn d A ∅ l := by
  obtain ⟨a,cl,inj,col,mem⟩ := p
  refine ⟨a,cl,inj,col.congr ?_,fun i hi => ⟨(mem i hi).1,by simp⟩⟩
  intro i hi
  have lt := mem_range.mp hi
  apply eq _ (mem i lt).1
  by_cases last : i+1=l
  · rw [last,cl]
    exact (mem 0 (by omega)).1
  exact (mem _ (by omega)).1

/-- The set of rows has size k. The internal star cuts leave the
whole rectangle to absorb the remaining quotas. -/
theorem realize_shape (hk : 1 ≤ k) (dis : Disjoint A B) (ha : A.card = k)
    (hn : 2*k*k ≤ (k+B.card)*(k+B.card))
    (w : Money k) (hw : (∑ i, w i) = edges (k+B.card)) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c (A ∪ B) {i} = 2*w i) ∧ Shape A B c := by
  have hb : 0 < B.card := by
    by_contra! bad
    have h := Nat.eq_zero_of_le_zero bad
    rw [h,add_zero] at hn
    nlinarith
  have rect : ready (Rows (k := k) A B) (k * B.card) := by
    intro e he
    apply fill hk hb (by rwa [ha])
    rw [ha]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have right : ready (add B.card (Rows (k := k) A B)) (edges B.card + k*B.card) :=
    stars rect (Or.inr le_rfl)
  have enough : k*k ≤ 2*(edges B.card + k*B.card) + k := by
    by_cases small : B.card ≤ k
    · nlinarith only [small, hn, twice B.card]
    · nlinarith [Nat.mul_le_mul_left k (not_le.mp small).le]
  rw [cross,add_assoc] at hw
  obtain ⟨u,_,pu,⟨v,_,pv,⟨f,cost,two⟩,total⟩,all⟩ :=
    half_reserve (n := k) right enough w hw
  obtain ⟨c,sc,wc,fc⟩ := Realization.on_set hk pu A ha
  obtain ⟨d,sd,wd,fd⟩ := Realization.on_set hk pv B rfl
  have out (y : V) (hy : y ∈ B) : y ∉ A := disjoint_left.mp dis.symm hy
  refine ⟨paste A c d f,?_,?_,?_,?_,?_⟩
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp [paste,hx,hy,sc x y,sd x y]
  · intro i
    rw [paste_mass dis,wc,wd,cost,all,total]
    omega
  · exact fun l hl p => fc l hl (transfer (fun x hx y hy => by simp [paste,hx,hy]) p)
  · exact fun l hl p => fd l hl (transfer (fun x hx y hy => by simp [paste,out x hx,out y hy]) p)
  · intro x hx
    obtain ⟨i,j,t⟩ := two x hx
    exact ⟨i,j,fun y hy => by simpa [paste,hx,out y hy] using t y hy⟩

end Rainbow.Rectangle
