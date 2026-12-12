import Rainbow.Four

/-!
# A connected nine-vertex obstruction

The central triangle is 0, 1, 2. For each cyclically directed edge
i → j we put p = 3+i on the edge ij and r = 6+i on the edge ip.
The order 0 through 8 witnesses the upper bound on degeneracy.
-/
namespace Rainbow.Graph
open Finset

/-- Two induced forests, with at most two edges across the cut at
each vertex of the first forest. -/
def Split {W : Type*} [DecidableEq W] (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : Finset W, L ⊆ X ∧ ¬ HasCycle G L ∧ ¬ HasCycle G (X \ L) ∧
    ∀ x ∈ L, ∀ a ∈ X \ L, ∀ b ∈ X \ L, ∀ d ∈ X \ L,
      G x a → G x b → G x d → a = b ∨ a = d ∨ b = d

noncomputable def nineParents (x : Fin 9) : Finset (Fin 9) :=
  if x.val = 0 then ∅ else
  if x.val = 1 then {0} else
  if x.val = 2 then {0,1} else
  if x.val = 3 then {0,1} else
  if x.val = 4 then {1,2} else
  if x.val = 5 then {2,0} else
  if x.val = 6 then {0,3} else
  if x.val = 7 then {1,4} else
  {2,5}


def Nine (x y : Fin 9) : Prop := x ∈ nineParents y ∨ y ∈ nineParents x

noncomputable instance nineDec : DecidableRel Nine := fun x y => by unfold Nine; infer_instance

theorem nine_sym (x y : Fin 9) (h : Nine x y) : Nine y x := h.symm

theorem nine_loop : ∀ x, ¬ Nine x x := by decide

theorem nine_connected : Connected Nine univ := by
  have down : ∀ x : Fin 9, x ≠ 0 → ∃ y : Fin 9, y < x ∧ Nine y x := by decide
  refine ⟨⟨0,mem_univ _⟩,?_⟩
  intro T sub ne
  by_cases h : 0 ∈ T
  · let R := univ \ T
    have hr : R.Nonempty := by
      by_contra emp
      exact sub.2 fun x hx => Classical.byContradiction fun out => emp ⟨x,mem_sdiff.mpr ⟨hx,out⟩⟩
    let x := R.min' hr
    have nx : x ∉ T := (mem_sdiff.mp (R.min'_mem hr)).2
    obtain ⟨y,lt,adj⟩ := down x (fun e => nx (e.symm ▸ h))
    have hy : y ∈ T := Classical.byContradiction fun out =>
      not_lt_of_ge (R.min'_le y (mem_sdiff.mpr ⟨mem_univ _,out⟩)) lt
    exact ⟨x,mem_univ _,nx,y,hy,nine_sym _ _ adj⟩
  · let x := T.min' ne
    have hx : x ∈ T := T.min'_mem ne
    obtain ⟨y,lt,adj⟩ := down x (fun e => h (e ▸ hx))
    exact ⟨y,mem_univ _,fun hy => not_lt_of_ge (T.min'_le _ hy) lt,x,hx,adj⟩

theorem nine_degeneracy : DegeneracyTwo Nine univ := by
  constructor
  · intro T _ ne
    let x := T.max' ne
    have below : ∀ i, ∀ j ∈ nineParents i, j < i := by decide
    have two : ∀ i, (nineParents i).card ≤ 2 := by decide
    refine ⟨x,T.max'_mem ne,le_trans (card_le_card ?_) (two x)⟩
    intro y hy
    obtain ⟨ht,h⟩ := mem_filter.mp hy
    exact h.resolve_left (fun e => not_lt_of_ge (T.le_max' _ ht) (below _ _ e))
  · refine ⟨{0,1,2},subset_univ _,⟨0,by decide⟩,?_⟩
    decide

private theorem noTriangle {L : Finset (Fin 9)} (free : ¬ HasCycle Nine L)
    {x y z : Fin 9} (tri : Nine x y ∧ Nine y z ∧ Nine z x)
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) : False := by
  have xy : x ≠ y := fun e => nine_loop _ (e ▸ tri.1)
  have yz : y ≠ z := fun e => nine_loop _ (e ▸ tri.2.1)
  have zx : z ≠ x := fun e => nine_loop _ (e ▸ tri.2.2)
  let f := fun i : ℕ => if i = 1 then y else if i = 2 then z else x
  refine free ⟨3,f,le_rfl,rfl,?_,?_⟩
  · intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
      simp [f,xy,xy.symm,yz,yz.symm,zx,zx.symm] at eq ⊢
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact ⟨hx,tri.1⟩
    · exact ⟨hy,tri.2.1⟩
    · exact ⟨hz,tri.2.2⟩

theorem nine_obstruction : ¬ Split univ Nine := by
  rintro ⟨L,_,fl,fr,cross⟩
  have right (x) (hx : x ∉ L) : x ∈ univ \ L := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  -- Two neighbours on the right force the entire auxiliary triangle on the left.
  have blocked (x a b p r : Fin 9) (hx : x ∈ L) (ha : a ∉ L) (hb : b ∉ L)
      (facts : Nine x a ∧ Nine x b ∧ a ≠ b ∧ Nine x p ∧ Nine p r ∧ Nine r x ∧
        a ≠ p ∧ b ≠ p ∧ a ≠ r ∧ b ≠ r) : False := by
    obtain ⟨xa,xb,ab,xp,pr,rx,ap,bp,ar,br⟩ := facts
    have left (u : Fin 9) (xu : Nine x u) (au : a ≠ u) (bu : b ≠ u) : u ∈ L := by
      by_contra out
      exact bu (((cross x hx a (right _ ha) b (right _ hb) u (right _ out) xa xb xu).resolve_left
        ab).resolve_left au)
    exact noTriangle fl ⟨xp,pr,rx⟩ hx (left p xp ap bp) (left r (nine_sym _ _ rx) ar br)
  -- For two left vertices use the head of their cyclically directed edge.
  by_cases h0 : 0 ∈ L <;> by_cases h1 : 1 ∈ L <;> by_cases h2 : 2 ∈ L
  · exact noTriangle fl (by decide) h0 h1 h2
  · have h3 : 3 ∉ L := noTriangle fl (by decide) h0 h1
    exact blocked 1 2 3 4 7 h1 h2 h3 (by decide)
  · have h5 : 5 ∉ L := noTriangle fl (by decide) h2 h0
    exact blocked 0 1 5 3 6 h0 h1 h5 (by decide)
  · exact blocked 0 1 2 3 6 h0 h1 h2 (by decide)
  · have h4 : 4 ∉ L := noTriangle fl (by decide) h1 h2
    exact blocked 2 0 4 5 8 h2 h0 h4 (by decide)
  · exact blocked 1 0 2 4 7 h1 h0 h2 (by decide)
  · exact blocked 2 0 1 5 8 h2 h0 h1 (by decide)
  · exact noTriangle fr (by decide) (right _ h0) (right _ h1) (right _ h2)

end Rainbow.Graph
