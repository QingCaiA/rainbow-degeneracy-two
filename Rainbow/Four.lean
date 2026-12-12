import Rainbow.Graph

/-! The literal undirected four-cycle, and an independent check of the
degeneracy hypothesis in Wu and Yan, Theorem 1.9. -/
open Filter Finset
namespace Rainbow.Graph

def C4 (x y : Fin 4) : Prop :=
  (x.val+1)%4 = y.val ∨ (y.val+1)%4 = x.val

noncomputable def tour (i : ℕ) : Fin 4 := ⟨i%4, by omega⟩

theorem four_cycle :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Universal univ C4 k n} N ∧
      scale k / 10000 < N ∧ (N:ℝ) ≤ 801*scale k := by
  have cov : Covers C4 univ (ringEdges 4 tour) := by
    unfold Covers
    unfold C4
    decide
  have ori : Oriented (ringEdges 4 tour) := by
    unfold Oriented
    decide
  have vi : Set.InjOn tour ↑(range 4) := by
    intro i hi j hj e
    have u := congrArg Fin.val e
    simp only [mem_coe,mem_range] at hi hj
    change i%4 = j%4 at u
    omega
  have full : (range 4).image tour = univ := by decide
  have z := square_threshold tour rfl vi
  rw [full] at z
  simp_rw [universal_iff cov ori]
  exact z

/-- Every induced subgraph has a vertex of degree at most two when
nonempty, and some nonempty induced subgraph has minimum degree at least two. -/
def DegeneracyTwo {W : Type*} (G : W → W → Prop) [DecidableRel G] (X : Finset W) :=
  (∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, (T.filter (G x)).card ≤ 2) ∧
  ∃ T ⊆ X, T.Nonempty ∧ ∀ x ∈ T, 2 ≤ (T.filter (G x)).card

theorem degeneracy {W : Type*} {G : W → W → Prop} [DecidableRel G] {X : Finset W}
    (sym : ∀ x y, G x y → G y x) (small : Sparse G X) (cy : HasCycle G X) :
    DegeneracyTwo G X := by
  classical
  constructor
  · intro T sub ne
    by_contra! bad
    have e := sum_lt_sum_of_nonempty ne bad
    exact not_lt_of_ge (small _ sub) (by simpa [mul_comm] using e)
  obtain ⟨l,a,p⟩ := cy
  let R := (range l).image a
  have inner : Circuit G R a l := ⟨p.1,p.2.1,p.2.2.1,fun i hi =>
    ⟨mem_image_of_mem a (mem_range.mpr hi),(p.2.2.2 i hi).2⟩⟩
  refine ⟨R,p.sub,⟨a 0,(inner.2.2.2 0 (by have := p.1; omega)).1⟩,?_⟩
  intro x hx
  obtain ⟨u,v,ne,_,_,sub⟩ := inner.neighbors sym hx
  exact (card_pair ne).symm.le.trans (card_le_card sub)

end Rainbow.Graph
