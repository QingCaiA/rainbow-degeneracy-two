import Rainbow.Embed
import Rainbow.Trail
import Mathlib.Data.Finset.Max

/-!
Bridge to undirected simple graphs. We work with a symmetric irreflexive
adjacency relation on a finite set. The sparsity test asks that every
induced subgraph have at most as many edges as vertices. We construct
the oriented presentation and retain the cycle hypothesis.
-/

namespace Rainbow.Graph
open Finset
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} [DecidableRel G]
    {X T : Finset W} {E : Finset (W × W)} {l : ℕ} {a : ℕ → W}

def Sparse (G : W → W → Prop) [DecidableRel G] (X : Finset W) : Prop :=
  ∀ T ⊆ X, (∑ x ∈ T, (T.filter (G x)).card) ≤ 2*T.card

def Circuit (G : W → W → Prop) (X : Finset W) (a : ℕ → W) (l : ℕ) : Prop :=
  3 ≤ l ∧ a l = a 0 ∧ Set.InjOn a ↑(range l) ∧
    ∀ i < l, a i ∈ X ∧ G (a i) (a (i+1))

def HasCycle (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ l a, Circuit G X a l

def Covers (G : W → W → Prop) (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∀ x y, (x,y) ∈ E ∨ (y,x) ∈ E ↔ x ∈ X ∧ y ∈ X ∧ G x y

omit [DecidableEq W] in
theorem degree_two (small : Sparse G X) (deg : ∀ x ∈ X, 2 ≤ (X.filter (G x)).card) :
    ∀ x ∈ X, (X.filter (G x)).card = 2 := by
  intro x hx
  apply le_antisymm _ (deg x hx)
  by_contra! bad
  have big := sum_lt_sum deg ⟨x,hx,bad⟩
  exact (not_lt_of_ge (small X Subset.rfl)) (by simpa [mul_comm] using big)

private def Path (G : W → W → Prop) (X : Finset W) (a : ℕ → W) (m : ℕ) : Prop :=
  Set.InjOn a ↑(range (m+1)) ∧ (∀ i ≤ m, a i ∈ X) ∧ ∀ i < m, G (a i) (a (i+1))

omit [DecidableRel G] in
private theorem Path.bound {m : ℕ} (p : Path G X a m) : m < X.card := by
  have sub : (range (m+1)).image a ⊆ X := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact p.2.1 i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hh := card_le_card sub
  rwa [card_image_iff.mpr p.1,card_range] at hh

omit [DecidableRel G] in
private theorem Path.longer {m : ℕ} (p : Path G X a m) {x : W} (hx : x ∈ X)
    (arc : G (a m) x) (fresh : x ∉ (range (m+1)).image a) :
    Path G X (snoc a m x) (m+1) := by
  refine ⟨add_inj p.1 (fun j hj => snoc_old _ _ (by omega)) ?_, ?_, ?_⟩
  · intro j hj eq
    rw [snoc_last] at eq
    exact fresh (mem_image.mpr ⟨j,mem_range.mpr hj,eq⟩)
  · intro j hj
    rcases hj.eq_or_lt with rfl | lt
    · rwa [snoc_last]
    · rw [snoc_old _ _ (by omega)]
      exact p.2.1 _ (by omega)
  · intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
    · rwa [snoc_last,snoc_old _ _ le_rfl]
    · rw [snoc_old _ _ lt.le,snoc_old _ _ (show j+1 ≤ m from lt)]
      exact p.2.2 _ lt

/-- Close a suffix of a longest simple path. -/
theorem find_cycle (loop : ∀ x, ¬ G x x) (ne : X.Nonempty)
    (many : ∀ x ∈ X, 2 ≤ (X.filter (G x)).card) : HasCycle G X := by
  classical
  let M := (range X.card).filter fun m => ∃ a, Path G X a m
  have hm : M.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (card_pos.mpr ⟨x,hx⟩),
      fun _ => x, by simp, fun _ _ => hx, by simp⟩⟩
  obtain ⟨m,mem,maximal⟩ := exists_max_image M id hm
  obtain ⟨a,p⟩ := (mem_filter.mp mem).2
  obtain ⟨y,hy,diff⟩ := exists_mem_ne (many _ (p.2.1 m le_rfl)) (a (m-1))
  obtain ⟨inside,arc⟩ := mem_filter.mp hy
  have seen : y ∈ (range (m+1)).image a := by
    by_contra fresh
    have longer := p.longer inside arc fresh
    exact Nat.not_succ_le_self m (maximal (m+1) (mem_filter.mpr
      ⟨mem_range.mpr longer.bound,_,longer⟩))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp seen
  have far : j+2 ≤ m := by
    have nj : j ≠ m := fun e => loop _ (e ▸ arc)
    have np : j ≠ m-1 := fun e => diff (congrArg a e)
    have := mem_range.mp hj
    omega
  let f : ℕ → W := fun i => if i < m+1-j then a (j+i) else a j
  have at_i (i : ℕ) (hi : i < m+1-j) : f i = a (j+i) := if_pos hi
  have close : f (m+1-j) = a j := if_neg (lt_irrefl _)
  refine ⟨m+1-j, f, by omega, by rw [close,at_i _ (by omega),add_zero], ?_, ?_⟩
  · intro i hi k hk eq
    have h1 := mem_range.mp hi
    have h2 := mem_range.mp hk
    rw [at_i i h1,at_i k h2] at eq
    exact Nat.add_left_cancel (p.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq)
  · intro i hi
    rw [at_i i hi]
    refine ⟨p.2.1 _ (by omega), ?_⟩
    by_cases last : i+1 = m+1-j
    · rwa [last,close,show j+i=m by omega]
    · rw [at_i _ (by omega),← add_assoc]
      exact p.2.2 _ (by omega)

omit [DecidableRel G] in
theorem Circuit.sub (p : Circuit G X a l) : (range l).image a ⊆ X := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (p.2.2.2 _ (mem_range.mp hi)).1

omit [DecidableRel G] in
theorem Circuit.arc (p : Circuit G X a l) {x y : W} (arc : (x,y) ∈ ringEdges l a) :
    x ∈ (range l).image a ∧ y ∈ (range l).image a ∧ G x y := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp arc
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨mem_image_of_mem _ hi,ring_next p.2.1 (mem_range.mp hi),
    (p.2.2.2 _ (mem_range.mp hi)).2⟩

omit [DecidableRel G] in
theorem Circuit.two (p : Circuit G X a l) {x : W} (hx : x ∈ (range l).image a) :
    ∃ u v : W, u ≠ v ∧ (u,x) ∈ ringEdges l a ∧ (x,v) ∈ ringEdges l a := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have il := mem_range.mp hi
  have hl := p.1
  let prev := if i = 0 then l-1 else i-1
  have hp : prev < l := by unfold prev; split <;> omega
  have eq : a (prev+1) = a i := by
    unfold prev
    split
    · rename_i h
      rw [h,show l-1+1 = l by omega,p.2.1]
    · rw [show i-1+1 = i by omega]
  refine ⟨a prev,a (i+1),?_,mem_image.mpr ⟨prev,mem_range.mpr hp,by rw [eq]⟩,
    mem_image.mpr ⟨i,hi,rfl⟩⟩
  intro bad
  by_cases last : i+1 = l
  · rw [last,p.2.1] at bad
    have e := p.2.2.1 (mem_range.mpr hp) (mem_range.mpr (by omega)) bad
    unfold prev at e
    split at e <;> omega
  · have e := p.2.2.1 (mem_range.mpr hp) (mem_range.mpr (by omega)) bad
    unfold prev at e
    split at e <;> omega

theorem Circuit.neighbors (p : Circuit G X a l) (sym : ∀ x y, G x y → G y x)
    {x : W} (hx : x ∈ (range l).image a) :
    ∃ u v : W, u ≠ v ∧ (u,x) ∈ ringEdges l a ∧ (x,v) ∈ ringEdges l a ∧
      ({u,v} : Finset W) ⊆ X.filter (G x) := by
  obtain ⟨u,v,ne,hu,hv⟩ := p.two hx
  obtain ⟨mu,_,gu⟩ := p.arc hu
  obtain ⟨_,mv,gv⟩ := p.arc hv
  exact ⟨u,v,ne,hu,hv,insert_subset (mem_filter.mpr ⟨p.sub mu,sym _ _ gu⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨p.sub mv,gv⟩))⟩

theorem Circuit.exhaust (p : Circuit G X a l) (sym : ∀ x y, G x y → G y x)
    (deg : ∀ x ∈ X, (X.filter (G x)).card = 2)
    {x y : W} (hx : x ∈ (range l).image a) (hy : y ∈ X) (adj : G x y) :
    y ∈ (range l).image a ∧ ((x,y) ∈ ringEdges l a ∨ (y,x) ∈ ringEdges l a) := by
  obtain ⟨u,v,ne,hu,hv,sub⟩ := p.neighbors sym hx
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair ne,deg x (p.sub hx)])
  have mem : y ∈ ({u,v} : Finset W) := eq.symm ▸ mem_filter.mpr ⟨hy,adj⟩
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact ⟨(p.arc hu).1, Or.inr hu⟩
  · exact ⟨(p.arc hv).2.1, Or.inl hv⟩

theorem Circuit.avoid (p : Circuit G X a l) (sym : ∀ x y, G x y → G y x)
    {x : W} (deg : (X.filter (G x)).card ≤ 1) : Circuit G (X.erase x) a l := by
  refine ⟨p.1,p.2.1,p.2.2.1,fun i hi =>
    ⟨mem_erase.mpr ⟨?_,(p.2.2.2 _ hi).1⟩,(p.2.2.2 _ hi).2⟩⟩
  intro eq
  subst x
  obtain ⟨u,v,ne,_,_,sub⟩ := p.neighbors sym (mem_image_of_mem _ (mem_range.mpr hi))
  have := (card_le_card sub).trans deg
  rw [card_pair ne] at this
  omega

/-- In a 2-regular graph a cycle is an entire component. -/
theorem orient_regular (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : ∀ x ∈ X, (X.filter (G x)).card = 2) :
    ∃ E, Rings X E ∧ Covers G X E ∧ (X.Nonempty → Cyclic X E) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, .empty, by simp [Covers], by simp⟩
    obtain ⟨l,a,p⟩ := find_cycle loop ne (fun x hx => (deg x hx).ge)
    let R := (range l).image a
    let T := X \ R
    have rn : R.Nonempty := ⟨a 0, mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩
    have smaller : T ⊂ X := sdiff_ssubset p.sub rn
    have degT : ∀ x ∈ T, (T.filter (G x)).card = 2 := by
      intro x hx
      obtain ⟨inside,out⟩ := mem_sdiff.mp hx
      have he : T.filter (G x) = X.filter (G x) := by
        ext y
        simp only [T,mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
          ⟨⟨h.1,fun hy => out (p.exhaust sym deg hy inside (sym x y h.2)).1⟩,h.2⟩⟩
      rw [he,deg _ inside]
    obtain ⟨D,r,cov,_⟩ := ih T smaller degT
    refine ⟨D ∪ ringEdges l a, ?_, ?_, ?_⟩
    · have rt : Rings (T ∪ R) (D ∪ ringEdges l a) := .add r p.1 a p.2.1 p.2.2.1
        (fun i hi h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_range.mpr hi)))
      rw [show T ∪ R = X from sdiff_union_of_subset p.sub] at rt
      exact rt
    · intro x y
      simp only [mem_union]
      constructor
      · rintro ((old | add) | (old | add))
        · obtain ⟨mx,my,adj⟩ := (cov x y).mp (Or.inl old)
          exact ⟨smaller.1 mx,smaller.1 my,adj⟩
        · obtain ⟨mx,my,adj⟩ := p.arc add
          exact ⟨p.sub mx,p.sub my,adj⟩
        · obtain ⟨mx,my,adj⟩ := (cov x y).mp (Or.inr old)
          exact ⟨smaller.1 mx,smaller.1 my,adj⟩
        · obtain ⟨my,mx,adj⟩ := p.arc add
          exact ⟨p.sub mx,p.sub my,sym _ _ adj⟩
      · rintro ⟨hx,hy,adj⟩
        by_cases h : x ∈ R
        · exact (p.exhaust sym deg h hy adj).2.imp Or.inr Or.inr
        have k : y ∉ R := fun k => h (p.exhaust sym deg k hx (sym _ _ adj)).1
        exact ((cov x y).mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,mem_sdiff.mpr ⟨hy,k⟩,adj⟩).imp Or.inl Or.inl
    · exact fun _ => ⟨l,p.1,a,p.2.1,p.2.2.1,fun i hi =>
        ⟨(p.2.2.2 i hi).1,mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)⟩⟩

private noncomputable def attach (G : W → W → Prop) [DecidableRel G] (X : Finset W)
    (x : W) (D : Finset (W × W)) := D ∪ (X.filter (G x)).image (fun y => (y,x))

private theorem cover_attach (sym : ∀ x y, G x y → G y x) {x : W} (hx : x ∈ X)
    (old : Covers G (X.erase x) E) : Covers G X (attach G X x E) := by
  intro u v
  simp only [attach, mem_union,mem_image,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ((huv | ⟨y,⟨hy,adj⟩,rfl,rfl⟩) | (hvu | ⟨y,⟨hy,adj⟩,rfl,rfl⟩))
    · obtain ⟨mu,mv,adj⟩ := (old u v).mp (Or.inl huv)
      exact ⟨(mem_erase.mp mu).2,(mem_erase.mp mv).2,adj⟩
    · exact ⟨hy,hx,sym _ _ adj⟩
    · obtain ⟨mu,mv,adj⟩ := (old u v).mp (Or.inr hvu)
      exact ⟨(mem_erase.mp mu).2,(mem_erase.mp mv).2,adj⟩
    · exact ⟨hx,hy,adj⟩
  · rintro ⟨mu,mv,adj⟩
    by_cases h : u = x
    · subst u
      exact Or.inr (Or.inr ⟨v,⟨mv,adj⟩,rfl,rfl⟩)
    by_cases k : v = x
    · subst v
      exact Or.inl (Or.inr ⟨u,⟨mu,sym _ _ adj⟩,rfl,rfl⟩)
    exact ((old u v).mpr
      ⟨mem_erase.mpr ⟨h,mu⟩,mem_erase.mpr ⟨k,mv⟩,adj⟩).imp Or.inl Or.inl

private theorem forest_attach (loop : ∀ x, ¬ G x x) {x : W} (hx : x ∈ X)
    (deg : (X.filter (G x)).card ≤ 1) (old : Pseudoforest (X.erase x) E) :
    Pseudoforest X (attach G X x E) := by
  obtain ⟨R,D,r,t⟩ := old
  refine ⟨R,D,r,?_⟩
  rcases (X.filter (G x)).eq_empty_or_nonempty with empty | ne
  · have t' := t.isolated (not_mem_erase x X)
    rw [insert_erase hx] at t'
    simpa [attach,empty] using t'
  · obtain ⟨y,one⟩ := card_eq_one.mp (le_antisymm deg (card_pos.mpr ne))
    have hy : y ∈ X.filter (G x) := by rw [one]; simp
    obtain ⟨my,adj⟩ := mem_filter.mp hy
    have neq : y ≠ x := fun h => loop x (h ▸ adj)
    have t' := t.leaf (mem_erase.mpr ⟨neq,my⟩) (not_mem_erase x X)
    rw [insert_erase hx] at t'
    simpa [attach,one,Finset.union_comm E] using t'

/-- Sparse undirected graphs have the required presentation. A given
simple cycle guarantees a directed cycle somewhere in the presentation. -/
theorem orient (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x) (small : Sparse G X) :
    ∃ E, Pseudoforest X E ∧ Covers G X E ∧ (HasCycle G X → Cyclic X E) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases many : ∀ x ∈ X, 2 ≤ (X.filter (G x)).card
    · obtain ⟨E,r,cov,cy⟩ := orient_regular sym loop (degree_two small many)
      refine ⟨E,⟨_,_,r,.start⟩,cov,?_⟩
      rintro ⟨l,a,p⟩
      exact cy ⟨a 0,(p.2.2.2 0 (by have := p.1; omega)).1⟩
    push_neg at many
    obtain ⟨x,hx,few⟩ := many
    obtain ⟨E,r,cov,cy⟩ := ih (X.erase x) (erase_ssubset hx)
      (fun T sub => small T (sub.trans (erase_subset x X)))
    refine ⟨_,forest_attach loop hx (by omega) r,cover_attach sym hx cov,?_⟩
    rintro ⟨l,a,p⟩
    obtain ⟨k,hk,b,cl,inj,mem⟩ := cy ⟨l,a,p.avoid sym (x := x) (by omega)⟩
    exact ⟨k,hk,b,cl,inj,fun i hi =>
      ⟨(mem_erase.mp (mem i hi).1).2,mem_union_left _ (mem i hi).2⟩⟩

def Oriented (E : Finset (W × W)) : Prop := ∀ x y, (x,y) ∈ E → (y,x) ∉ E

private theorem ring_oriented (hl : 3 ≤ l) (cl : a l = a 0)
    (inj : Set.InjOn a ↑(range l)) : Oriented (ringEdges l a) := by
  intro x y hxy hyx
  obtain ⟨i,hi,ei⟩ := mem_image.mp hxy
  obtain ⟨j,hj,ej⟩ := mem_image.mp hyx
  simp only [Prod.mk.injEq] at ei ej
  obtain ⟨rfl,rfl⟩ := ei
  have index (k m : ℕ) (hk : k ∈ range l) (hm : m ∈ range l)
      (eq : a k = a (m+1)) : k=m+1 ∨ k=0 ∧ m+1=l := by
    have := mem_range.mp hm
    by_cases last : m+1=l
    · rw [last,cl] at eq
      exact Or.inr ⟨inj hk (mem_range.mpr (by omega)) eq,last⟩
    · exact Or.inl (inj hk (mem_range.mpr (by omega)) eq)
  have a1 := index j i hj hi ej.1
  have a2 := index i j hi hj ej.2.symm
  omega

private theorem rings_oriented (r : Rings X E) : Oriented E := by
  induction r with
  | empty => simp [Oriented]
  | @add X E old l hl a cl inj fresh ih =>
    intro x y hxy hyx
    rcases mem_union.mp hxy with ho | nn <;> rcases mem_union.mp hyx with ko | mm
    · exact ih x y ho ko
    · obtain ⟨j,hj,eq⟩ := mem_image.mp mm
      exact fresh j (mem_range.mp hj) ((show a j = y from congrArg Prod.fst eq).symm ▸ (old.info.2 _ ho).2)
    · obtain ⟨j,hj,eq⟩ := mem_image.mp nn
      exact fresh j (mem_range.mp hj) ((show a j = x from congrArg Prod.fst eq).symm ▸ (old.info.2 _ ko).2)
    · exact ring_oriented hl cl inj x y nn mm

theorem oriented (p : Pseudoforest X E) : Oriented E := by
  obtain ⟨R,D,r,t⟩ := p
  induction t with
  | start => exact rings_oriented r
  | isolated _ _ ih => exact ih
  | @leaf X E old x u parent fresh ih =>
    intro a b hab hba
    rcases mem_insert.mp hab with m | ho <;> rcases mem_insert.mp hba with n | ko
    · simp only [Prod.mk.injEq] at m n
      exact fresh ((n.1.symm.trans m.2) ▸ parent)
    · have eq : b = u := congrArg Prod.snd m
      exact fresh (eq ▸ ((old.info r).2 _ ko).1)
    · have eq : a = u := congrArg Prod.snd n
      exact fresh (eq ▸ ((old.info r).2 _ ho).1)
    · exact ih a b ho ko

end Rainbow.Graph
