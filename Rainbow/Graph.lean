import Rainbow.EmbedGraph
import Rainbow.Threshold

/-!
# Undirected form of the threshold

No ordering of edges, decomposition into components, or rooting of trees
is part of the input. A graph is given by adjacency on a finite set.
The copy condition compares edges up to exchanging their endpoints.
-/

namespace Rainbow.Graph
open Filter Finset
variable {W V C : Type*} {X : Finset W} {G : W → W → Prop} {E : Finset (W × W)}
    {c : V → V → C}

def Copy (c : V → V → C) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

def Universal (X : Finset W) (G : W → W → Prop) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ¬ Copy c X G

theorem copy_iff (cov : Covers G X E) (ori : Oriented E) (sc : ∀ x y, c x y = c y x) :
    Copy c X G ↔ Rainbow.Copy c X E := by
  constructor
  · rintro ⟨f,inj,prop⟩
    refine ⟨f,inj,?_⟩
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv eq
    obtain ⟨hx,hy,adj⟩ := (cov x y).mp (Or.inl hxy)
    obtain ⟨hu,hv,edge⟩ := (cov u v).mp (Or.inl huv)
    rcases prop x hx y hy adj u hu v hv edge eq with h | ⟨rfl,rfl⟩
    · exact Prod.ext h.1 h.2
    · exact (ori x y hxy huv).elim
  · rintro ⟨f,inj,prop⟩
    refine ⟨f,inj,?_⟩
    intro x hx y hy adj u hu v hv edge eq
    rcases (cov x y).mpr ⟨hx,hy,adj⟩ with h | h <;>
      rcases (cov u v).mpr ⟨hu,hv,edge⟩ with k | k
    · exact Or.inl (Prod.mk.inj (prop h k eq))
    · exact Or.inr (Prod.mk.inj (prop h k (eq.trans (sc _ _))))
    · have a := Prod.mk.inj (prop h k ((sc _ _).trans eq))
      exact Or.inr ⟨a.2,a.1⟩
    · have a := Prod.mk.inj (prop h k ((sc _ _).trans (eq.trans (sc _ _))))
      exact Or.inl ⟨a.2,a.1⟩

theorem universal_iff (cov : Covers G X E) (ori : Oriented E) (k N : ℕ) :
    Universal X G k N ↔ Rainbow.Universal X E k N := by
  constructor
  · intro h n hn w hw
    obtain ⟨a,sa,ha,free⟩ := h n hn w hw
    exact ⟨a,sa,ha,mt (copy_iff cov ori sa).mpr free⟩
  · intro h n hn w hw
    obtain ⟨a,sa,ha,free⟩ := h n hn w hw
    exact ⟨a,sa,ha,mt (copy_iff cov ori sa).mp free⟩

variable [DecidableRel G]

/-- All fixed cyclic pseudoforests, given by their adjacency relations. -/
theorem threshold (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (small : Sparse G X) (cy : HasCycle G X) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ d*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  obtain ⟨E,p,cov,hcy⟩ := orient sym loop small
  simp_rw [universal_iff cov (oriented p)]
  exact pseudoforest_threshold p (hcy cy)

/-- Every nontrivial cut has a crossing edge. -/
def Connected (G : W → W → Prop) (X : Finset W) : Prop :=
  X.Nonempty ∧ ∀ T ⊂ X, T.Nonempty → ∃ x ∈ X, x ∉ T ∧ ∃ y ∈ T, G x y

noncomputable def twiceEdges (G : W → W → Prop) [DecidableRel G] (X : Finset W) : ℕ :=
  ∑ x ∈ X, (X.filter (G x)).card

theorem edge_insert [DecidableEq W] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) {x : W} (fresh : x ∉ X) :
    twiceEdges G (insert x X) = twiceEdges G X + 2*(X.filter (G x)).card := by
  have each (y : W) : ((insert x X).filter (G y)).card =
      (X.filter (G y)).card + if G x y then 1 else 0 := by
    rw [filter_insert]
    by_cases e : G x y
    · rw [if_pos e,if_pos (sym _ _ e),card_insert_of_not_mem]
      exact fun h => fresh (mem_filter.mp h).1
    · rw [if_neg e,if_neg (mt (sym y x) e),add_zero]
  unfold twiceEdges
  rw [sum_insert fresh,filter_insert,if_neg (loop x)]
  simp_rw [each]
  rw [sum_add_distrib,← card_filter (G x)]
  change (X.filter (G x)).card + (twiceEdges G X + (X.filter (G x)).card) =
    twiceEdges G X + 2*(X.filter (G x)).card
  omega

/-- In a connected graph, a nonempty proper subset can be grown by one
vertex while adding at least one edge. -/
theorem connected_sparse (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (conn : Connected G X) (equal : twiceEdges G X = 2*X.card) : Sparse G X := by
  classical
  intro T sub
  have go : ∀ n : ℕ, ∀ U ⊆ X, X.card ≤ U.card + n → twiceEdges G U ≤ 2*U.card := by
    intro n
    induction n with
    | zero =>
      intro U hu hsize
      rw [eq_of_subset_of_card_le hu (by omega),equal]
    | succ n ih =>
      intro U hu hsize
      rcases U.eq_empty_or_nonempty with rfl | ne
      · simp [twiceEdges]
      by_cases eq : U = X
      · rw [eq,equal]
      obtain ⟨x,hx,fresh,y,hy,edge⟩ := conn.2 U (Finset.ssubset_iff_subset_ne.mpr ⟨hu,eq⟩) ne
      have big := ih (insert x U) (insert_subset hx hu)
        (by rw [card_insert_of_not_mem fresh]; omega)
      rw [edge_insert sym loop fresh,card_insert_of_not_mem fresh] at big
      have pos : 0 < (U.filter (G x)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,edge⟩⟩
      omega
  exact go X.card T sub (by omega)

/-- Deleting a vertex of degree at most one preserves average degree at
least two. The process must reach a nonempty minimum-degree-two subgraph. -/
theorem dense_cycle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ne : X.Nonempty) (dense : 2*X.card ≤ twiceEdges G X) : HasCycle G X := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases many : ∀ x ∈ X, 2 ≤ (X.filter (G x)).card
    · exact find_cycle loop ne many
    push_neg at many
    obtain ⟨x,hx,small⟩ := many
    let T := X.erase x
    have fresh : x ∉ T := not_mem_erase x X
    have e : insert x T = X := insert_erase hx
    have few : (T.filter (G x)).card < 2 := by
      apply lt_of_le_of_lt _ small
      exact card_le_card (filter_subset_filter _ (erase_subset x X))
    rw [← e,edge_insert sym loop fresh,card_insert_of_not_mem fresh] at dense
    have nt : T.Nonempty := by
      rcases T.eq_empty_or_nonempty with emp|non
      · simp [emp,twiceEdges] at dense
      · exact non
    obtain ⟨l,a,p⟩ := ih T (erase_ssubset hx) nt (by omega)
    exact ⟨l,a,p.1,p.2.1,p.2.2.1,fun i hi =>
      ⟨(mem_erase.mp (p.2.2.2 _ hi).1).2,(p.2.2.2 _ hi).2⟩⟩

/-- Every fixed connected simple graph with equally many vertices and
edges (a unicyclic graph), without specifying its cycle or attached trees. -/
theorem unicyclic_threshold (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (conn : Connected G X) (equal : twiceEdges G X = 2*X.card) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ d*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k :=
  threshold sym loop (connected_sparse sym loop conn equal) (dense_cycle sym loop conn.1 equal.ge)

end Rainbow.Graph
