import Rainbow.Graph

/-!
# Formulation via uniqueness of cycles inside connected components

Compare two circuits only by their undirected edges, so different choices
of starting vertex and direction do not count as different cycles.
-/

namespace Rainbow.Graph
open Finset Filter
variable {W : Type*} {G : W → W → Prop} {X T : Finset W}

/-- In any connected induced subgraph, for each ordered pair of circuits,
every edge of the first occurs in one direction or the other in the second. -/
def OnePerComponent (G : W → W → Prop) (X : Finset W) : Prop :=
  ∀ T ⊆ X, Connected G T → ∀ (l m : ℕ) (a b : ℕ → W),
    Circuit G T a l → Circuit G T b m →
      ∀ i < l, ∃ j < m, (a i = b j ∧ a (i+1) = b (j+1)) ∨
        (a i = b (j+1) ∧ a (i+1) = b j)

private def drop (G : W → W → Prop) (x y u v : W) : Prop :=
  G u v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)

private theorem drop_loss [DecidableRel G] [DecidableEq W] (x y : W)
    [DecidableRel (drop G x y)] (X : Finset W) :
    twiceEdges G X ≤ twiceEdges (drop G x y) X + 2 := by
  have row (u : W) : (X.filter (G u)).card ≤ (X.filter (drop G x y u)).card +
      (if u = x then 1 else 0) + (if u = y then 1 else 0) := by
    let P := ({y} : Finset W).filter fun _ => u = x
    let Q := ({x} : Finset W).filter fun _ => u = y
    have sub : X.filter (G u) ⊆ X.filter (drop G x y u) ∪ P ∪ Q := by
      intro v hv
      obtain ⟨mem,e⟩ := mem_filter.mp hv
      by_cases xy : u = x ∧ v = y
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_singleton.mpr xy.2,xy.1⟩))
      by_cases yx : u = y ∧ v = x
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr yx.2,yx.1⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,e,xy,yx⟩))
    have cp : P.card = if u = x then 1 else 0 := by by_cases h : u = x <;> simp [P,h]
    have cq : Q.card = if u = y then 1 else 0 := by by_cases h : u = y <;> simp [Q,h]
    rw [← cp,← cq]
    exact (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have total := sum_le_sum (s := X) (fun u _ => row u)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq'] at total
  unfold twiceEdges
  split at total <;> split at total <;> omega

theorem edges_even [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (T : Finset W) : Even (twiceEdges G T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [twiceEdges]
  | @insert x T fresh ih =>
    rw [edge_insert sym loop fresh]
    obtain ⟨z,hz⟩ := ih
    exact ⟨z + (T.filter (G x)).card, by omega⟩

/-- More edges than vertices leave a cycle even after one edge of a
chosen cycle is deleted. Both cycles then lie in the original component. -/
theorem connected_bound [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (unique : OnePerComponent G X)
    (sub : T ⊆ X) (conn : Connected G T) : twiceEdges G T ≤ 2*T.card := by
  classical
  by_contra! bad
  obtain ⟨l,a,p⟩ := dense_cycle sym loop conn.1 bad.le
  let H := drop G (a 0) (a 1)
  have sh : ∀ x y, H x y → H y x := by
    rintro x y ⟨adj,avoid,other⟩
    exact ⟨sym _ _ adj,fun e => other e.symm,fun e => avoid e.symm⟩
  have lh : ∀ x, ¬ H x x := fun x adj => loop x adj.1
  have heavy : 2*T.card ≤ twiceEdges H T := by
    have loss := drop_loss (G := G) (a 0) (a 1) T
    obtain ⟨z,hz⟩ := edges_even sym loop T
    unfold H
    omega
  obtain ⟨m,b,q⟩ := dense_cycle sh lh conn.1 heavy
  have other : Circuit G T b m :=
    ⟨q.1,q.2.1,q.2.2.1,fun i hi => ⟨(q.2.2.2 i hi).1,(q.2.2.2 i hi).2.1⟩⟩
  obtain ⟨j,hj,eq⟩ := unique _ sub conn l m a b p other 0 (by have := p.1; omega)
  have e := (q.2.2.2 j hj).2
  rcases eq with xy|yx
  · exact e.2.1 ⟨xy.1.symm,xy.2.symm⟩
  · exact e.2.2 ⟨yx.2.symm,yx.1.symm⟩

theorem component_sparse [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (unique : OnePerComponent G X) : Sparse G X := by
  classical
  intro T sub
  change twiceEdges G T ≤ _
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|non
    · simp [twiceEdges]
    by_cases conn : Connected G T
    · exact connected_bound sym loop unique sub conn
    have cut : ¬ (∀ U ⊂ T, U.Nonempty → ∃ x ∈ T, x ∉ U ∧ ∃ y ∈ U, G x y) :=
      fun h => conn ⟨non,h⟩
    push_neg at cut
    obtain ⟨U,ss,ne,sep⟩ := cut
    have sd : T \ U ⊂ T := sdiff_ssubset ss.1 ne
    have hU := ih U ss (ss.1.trans sub)
    have hD := ih _ sd (sd.1.trans sub)
    have eq : twiceEdges G T = twiceEdges G U + twiceEdges G (T \ U) := by
      unfold twiceEdges
      conv_lhs => arg 1; rw [← union_sdiff_of_subset ss.1]
      rw [sum_union disjoint_sdiff]
      congr 1
      · apply sum_congr rfl
        intro x hx
        congr 1
        ext y
        simp only [mem_filter]
        exact ⟨fun h => ⟨Classical.byContradiction (fun out => sep y h.1 out x hx (sym _ _ h.2)),h.2⟩,
          fun h => ⟨ss.1 h.1,h.2⟩⟩
      · apply sum_congr rfl
        intro x hx
        obtain ⟨mx,out⟩ := mem_sdiff.mp hx
        congr 1
        ext y
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1,fun my => sep x mx out y my h.2⟩,h.2⟩,
          fun h => ⟨h.1.1,h.2⟩⟩
    have sizes : T.card = U.card + (T \ U).card :=
      (congrArg Finset.card (union_sdiff_of_subset ss.1)).symm.trans
        (card_union_of_disjoint disjoint_sdiff)
    omega

/-- The threshold under the cycle-uniqueness definition of pseudoforest. -/
theorem component_threshold [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (unique : OnePerComponent G X) (cy : HasCycle G X) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ d*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k :=
  threshold sym loop (component_sparse sym loop unique) cy

end Rainbow.Graph
