import Rainbow.Nine
import Rainbow.Partition
import Rainbow.LinearLower
import Rainbow.Simultaneous

/-! A criterion for linear order. It has no degree or connectivity
hypothesis. The same witness works for all targets failing Split. -/

namespace Rainbow.Graph
open Finset Filter Rectangle
variable {W V : Type*} [DecidableEq W] {X T : Finset W} {G : W → W → Prop}
  {k : ℕ} {c : V → V → Fin k} {f : W → V}

def DistinctEdges (c : V → V → Fin k) (X : Finset W) (G : W → W → Prop) (f : W → V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
    c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

private theorem forest_side {A : Finset V}
    (inj : Set.InjOn f ↑X) (rain : DistinctEdges c X G f)
    (sub : T ⊆ X) (inside : ∀ x ∈ T, f x ∈ A)
    (free : ∀ l, 3 ≤ l → ¬ RingIn c A ∅ l) : ¬ HasCycle G T := by
  rintro ⟨l,a,p⟩
  have loc := p.sub
  obtain ⟨hl,cl,vi,arcs⟩ := p
  have ori := oriented (one_ring hl a cl vi).1
  have next (i : ℕ) (hi : i < l) : a (i+1) ∈ T := loc (ring_next cl hi)
  refine free l hl ⟨fun i => f (a i),congrArg f cl,?_,?_,fun i hi =>
    ⟨inside _ (arcs i hi).1,by simp⟩⟩
  · intro i hi j hj eq
    exact vi hi hj (inj (sub (arcs _ (mem_range.mp hi)).1) (sub (arcs _ (mem_range.mp hj)).1) eq)
  · intro i hi j hj eq
    have ti := mem_range.mp hi
    have tj := mem_range.mp hj
    rcases rain _ (sub (arcs i ti).1) _ (sub (next i ti)) (arcs i ti).2
      _ (sub (arcs j tj).1) _ (sub (next j tj)) (arcs j tj).2 eq with e|e
    · exact vi hi hj e.1
    · have back : (a (i+1),a i) ∈ ringEdges l a :=
        mem_image.mpr ⟨j,hj,Prod.ext e.2.symm e.1.symm⟩
      exact (ori _ _ (mem_image.mpr ⟨i,hi,rfl⟩) back).elim

/-- Pull both sides back along an arbitrary rainbow embedding. -/
theorem split_of_copy [DecidableEq V] {A B : Finset V}
    (cover : ∀ v, v ∈ A ∪ B) (shape : Shape A B c) (p : Copy c X G) : Split X G := by
  obtain ⟨f,inj,rain⟩ := p
  let L := X.filter fun x => f x ∈ A
  have sub : L ⊆ X := filter_subset _ _
  have left (x) (hx : x ∈ L) := (mem_filter.mp hx).2
  have right (x) (hx : x ∈ X \ L) : f x ∈ B := by
    obtain ⟨mx,h⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (cover (f x))).resolve_left fun e => h (mem_filter.mpr ⟨mx,e⟩)
  refine ⟨L, sub, forest_side inj rain sub left shape.1,
    forest_side inj rain sdiff_subset right shape.2.1, ?_⟩
  intro x hx a ha b hb d hd xa xb xd
  obtain ⟨i,j,two⟩ := shape.2.2 _ (left x hx)
  have eq (u v) (hu : u ∈ X \ L) (hv : v ∈ X \ L) (xu : G x u) (xv : G x v)
      (same : c (f x) (f u) = c (f x) (f v)) : u = v := by
    rcases rain x (sub hx) u (mem_sdiff.mp hu).1 xu x (sub hx) v (mem_sdiff.mp hv).1 xv same with h|h
    · exact h.2
    exact h.2.trans h.1
  have colors : c (f x) (f a) = c (f x) (f b) ∨
      c (f x) (f a) = c (f x) (f d) ∨ c (f x) (f b) = c (f x) (f d) := by
    rcases two _ (right a ha) with h|h <;> rcases two _ (right b hb) with e|e <;>
      rcases two _ (right d hd) with z|z <;> simp [h,e,z]
  exact colors.imp (eq a b ha hb xa xb)
    (Or.imp (eq a d ha hd xa xd) (eq b d hb hd xb xd))

/-- A single colouring for each distribution works for all targets. -/
theorem simultaneous_linear {n : ℕ} (hk : 1 ≤ k) (hn : 2*k*k ≤ n*n)
    (w : Fin k → ℕ) (hw : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (U : Type*) [DecidableEq U] (Y : Finset U) (H : U → U → Prop),
        Copy c Y H → Split Y H := by
  have kn : k ≤ n := by
    by_contra! lt
    nlinarith [Nat.mul_self_lt_mul_self lt]
  obtain ⟨A,sub,ha⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := k) (by simpa)
  let B := univ \ A
  have sum : k+B.card = n := by
    dsimp only [B]
    rw [card_sdiff sub,ha,card_univ,Fintype.card_fin]
    omega
  have cover : A ∪ B = univ := union_sdiff_of_subset sub
  obtain ⟨c,sym,cost,sh⟩ := realize_shape hk (show Disjoint A B from disjoint_sdiff)
    ha (by rwa [sum]) w (by rw [sum]; exact hw)
  rw [cover] at cost
  exact ⟨c,⟨sym,cost⟩,fun _ _ _ _ => split_of_copy (fun v => by rw [cover]; exact mem_univ v) sh⟩

/-- Integer ceiling of the sufficient order. -/
noncomputable def cutoff (k : ℕ) := ⌈Real.sqrt 2 * (k : ℝ)⌉₊

theorem nonsplit_upper (bad : ¬ Split X G) (hk : 1 ≤ k) :
    Universal X G k (cutoff k) := by
  intro n hn w hw
  have h : Real.sqrt 2 * (k : ℝ) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have le : 2*k*k ≤ n*n := by
    have s := mul_self_le_mul_self (by positivity) h
    have r : 2*(k:ℝ)*k ≤ (n:ℝ)*n := by
      rw [← sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at s
      linarith only [s]
    exact_mod_cast r
  obtain ⟨c,hc,p⟩ := simultaneous_linear hk le w hw
  exact ⟨c,hc.1,hc.2,fun cp => bad (p W X G cp)⟩

theorem nonsplit_threshold (loop : ∀ x, ¬ G x x) (bad : ¬ Split X G) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ k ≤ D*N ∧ N ≤ cutoff k := by
  classical
  obtain ⟨D,pos,lower⟩ := linear_lower X G loop
  refine ⟨D,pos,?_⟩
  filter_upwards [lower,eventually_ge_atTop 1] with k lo hk
  have top := nonsplit_upper bad hk
  have ex : ∃ n, Universal X G k n := ⟨_,top⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,lo _ (Nat.find_spec ex),Nat.find_min' ex top⟩

theorem nine_threshold :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal univ Nine k n} N ∧ k ≤ D*N ∧ N ≤ cutoff k :=
  nonsplit_threshold nine_loop nine_obstruction

end Rainbow.Graph
