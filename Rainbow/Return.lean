import Rainbow.Star
import Rainbow.Peel

/-! Extend a path through successive layers of the red neighbourhood.
The red edge is reserved until the last step. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

variable {u v y : V} {r : C} {f : ℕ → V} {m j : ℕ}

noncomputable def deep (c : V → V → C) (R : Finset V) (F : Finset C) (h : ℕ) : ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) R (fun _ U => core c U F (2*h))

lemma deep_sub (c : V → V → C) (R : Finset V) (F : Finset C) (h j : ℕ) :
    deep c R F h j ⊆ R := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact (filter_subset _ _).trans ih

lemma deep_loss (H : Caps c S B b A) (hh : 3 ≤ h) (hF : F.card ≤ h) (j : ℕ) :
    S.card ≤ (deep c S F h j).card + j*(5*h*b) := by
  induction j with
  | zero => simp [deep]
  | succ j ih =>
    have z := core_loss (H.sub (deep_sub c S F h j) Subset.rfl) hh hF
    rw [show deep c S F h (j+1) = core c (deep c S F h j) F (2*h) from rfl,Nat.succ_mul j]
    omega

lemma step_out (x : f m ∈ core c T F (2*h))
    (size : m+1 ≤ h) (r : C) :
    ∃ z ∈ T, z ∉ verts f m ∧ c (f m) z ∉ F ∧ c (f m) z ∉ links c f m ∧ c (f m) z ≠ r := by
  have many := (mem_filter.mp x).2
  let E := (verts f m).image (c (f m)) ∪ insert r (links c f m)
  have few : E.card ≤ 2*h := by
    apply (card_union_le _ _).trans
    have a := (card_image_le (s := verts f m) (f := c (f m))).trans (verts_le f m)
    have d := card_insert_le r (links c f m)
    have e := links_le c f m
    omega
  obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬ palette c T (f m) \ F ⊆ E from
    fun e => (not_le_of_gt many) ((card_le_card e).trans few))
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp a
  exact ⟨z,(mem_erase.mp hz).2,fun w => out (mem_union_left _ (mem_image_of_mem _ w)),b,
    fun w => out (mem_union_right _ (mem_insert_of_mem w)),
    fun e => out (mem_union_right _ (mem_insert.mpr (Or.inl e)))⟩

lemma return_path (sym : ∀ x y, c x y = c y x) (p : Trail c S F f m)
    (endpt : f m ∈ deep c (nbr c S {r} (f 0)) F h j)
    (size : m+j+1 ≤ h) (hr : r ∉ F) (free : r ∉ links c f m) :
    RingIn c S F (m+j+1) := by
  induction j generalizing f m with
  | zero =>
    have e := mem_singleton.mp (mem_nbr.mp endpt).2.2
    apply p.close
    · rwa [sym,e]
    · rwa [sym,e]
  | succ j ih =>
    change f m ∈ core c (deep c (nbr c S {r} (f 0)) F h j) F (2*h) at endpt
    obtain ⟨z,hz,hv,hf,hl,ne⟩ := step_out (f := f) (m := m) endpt (by omega) r
    have az := (mem_nbr.mp (deep_sub _ _ _ _ _ hz)).1
    rw [show m+(j+1)+1 = m+1+j+1 by omega]
    apply ih (p.step az hv hf hl)
    · rw [snoc_last,snoc_old _ _ (Nat.zero_le m)]; exact hz
    · omega
    · rw [links_snoc,mem_insert]; exact fun d => d.elim (Ne.symm ne) free

lemma seed (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u)
    (hd : c v u ∉ F) (hy : y ∈ S) (hvy : v ≠ y) (huy : u ≠ y)
    (he : c u y ∉ F) (hne : c u y ≠ c v u) :
    ∃ f, Trail c S F f 2 ∧ f 0 = v ∧ f 2 = y ∧
      links c f 2 = {c u y, c v u} ∧ verts f 2 = {y,u,v} := by
  have p := Trail.start c F hv
  have q := p.step (x := u) hu (by simp [verts,Ne.symm hvu]) hd (by simp [links])
  have w := q.step (x := y) hy
    (by rw [verts_snoc]; simp [verts,Ne.symm hvy,Ne.symm huy]) he
    (by rw [links_snoc,snoc_last]; simp [links,hne])
  refine ⟨_,w,rfl,rfl,?_,?_⟩
  · rw [links_snoc,links_snoc]; simp [links]
  · rw [verts_snoc,verts_snoc]; simp [verts]

lemma return_forced {l : ℕ} (sym : ∀ x y, c x y = c y x)
    (bad : ¬ RingIn c S F l) (hl : 3 ≤ l) (lh : l ≤ h)
    (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u)
    (hr : r ∉ F) (hd : c v u ∉ F) (hne : c v u ≠ r)
    (hy : y ∈ deep c (nbr c S {r} v) F h (l-3)) :
    c u y ∈ insert r F ∨ c u y = c v u := by
  by_contra! no
  obtain ⟨a,e,d⟩ := mem_nbr.mp (deep_sub _ _ _ _ _ hy)
  have ne : u ≠ y := fun z => hne (z.symm ▸ mem_singleton.mp d)
  obtain ⟨f,p,z,w,g,_⟩ := seed hv hu hvu hd a e ne
    (fun h => no.1 (mem_insert_of_mem h)) no.2
  have endpt : f 2 ∈ deep c (nbr c S {r} (f 0)) F h (l-3) := by rwa [z,w]
  have free : r ∉ links c f 2 := by
    rw [g,mem_insert,mem_singleton]
    exact fun t => t.elim (fun i => no.1 (mem_insert.mpr (Or.inl i.symm))) (Ne.symm hne)
  have P := return_path sym p endpt (by omega) hr free
  rw [show 2+(l-3)+1 = l by omega] at P
  exact bad P

noncomputable def oddSet (c : V → V → C) (S : Finset V) (v u : V) (r : C) :=
  (nbr c S {r} v).filter fun y => c u y ≠ r ∧ c u y ≠ c v u

lemma square_low (sym : ∀ x y, c x y = c y x) (bad : ¬ RingIn c S ∅ 4)
    (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hne : c v u ≠ r)
    (hy : y ∈ oddSet c S v u r) : (palette c (oddSet c S v u r) y).card ≤ 3 := by
  obtain ⟨hy',a,b⟩ := mem_filter.mp hy
  obtain ⟨ys,vy,d⟩ := mem_nbr.mp hy'
  have uy : u ≠ y := fun z => hne (z.symm ▸ mem_singleton.mp d)
  obtain ⟨f,p,z,w,g,t⟩ := seed hv hu hvu (F := ∅) (by simp) ys vy uy (by simp) b
  have sub : palette c (oddSet c S v u r) y ⊆ insert r (links c f 2) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨xy,xo⟩ := mem_erase.mp hx
    obtain ⟨xs,vx,cx⟩ := mem_nbr.mp (mem_filter.mp xo).1
    have ux : u ≠ x := fun q => hne (q.symm ▸ mem_singleton.mp cx)
    by_contra out
    rw [mem_insert,not_or] at out
    have ex := p.step xs (by rw [t];simp [xy,Ne.symm ux,Ne.symm vx]) (by simp)
      (by rw [w];exact out.2)
    apply bad
    apply ex.close (by simp)
    rw [links_snoc,snoc_last,snoc_old _ _ (by decide : 0 ≤ 2),z,w,sym x v,
      mem_singleton.mp cx,g]
    simp [Ne.symm a,Ne.symm hne,Ne.symm out.1]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (links_le c f 2) 1))

end Rainbow
