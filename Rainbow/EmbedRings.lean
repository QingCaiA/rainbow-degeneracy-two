import Rainbow.Basic
import Rainbow.EmbedDefs

namespace Rainbow
open Finset

variable {W V C : Type*} {X R : Finset W} {E D : Finset (W × W)}
    {c : V → V → C} {S : Finset V} {h : ℕ}

/-- The cycle in the source retains both injections in any rainbow copy. -/
theorem cyclic_copy_ring (cy : Cyclic X E) (emb : Copy c X E) (allV : ∀ v, v ∈ S) :
    ∃ l : ℕ, 3 ≤ l ∧ RingIn c S ∅ l := by
  obtain ⟨l, hl, a, cl, inj, mem⟩ := cy
  obtain ⟨f, vf, ef⟩ := emb
  refine ⟨l, hl, fun i => f (a i), congrArg f cl, ?_, ?_, fun i _ => ⟨allV _, by simp⟩⟩
  · intro i hi j hj eq
    exact inj hi hj (vf (mem i (mem_range.mp hi)).1 (mem j (mem_range.mp hj)).1 eq)
  · intro i hi j hj eq
    exact inj hi hj (congrArg Prod.fst
      (ef (mem i (mem_range.mp hi)).2 (mem j (mem_range.mp hj)).2 eq))

variable [DecidableEq V] [DecidableEq C] [DecidableEq W]

/-- Supply of cycles, robust to simultaneous losses of vertices and colours. -/
def RingSupply (c : V → V → C) (S : Finset V) (h : ℕ) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∀ l : ℕ, 3 ≤ l → l ≤ h → RingIn c (S \ U) F l

omit [DecidableEq C] in
theorem RingSupply.spare (supply : RingSupply c S h) (hpos : 3 ≤ h)
    (U : Finset V) (hu : U.card ≤ h) : ∃ v ∈ S, v ∉ U := by
  obtain ⟨a, _, _, _, mem⟩ := supply U ∅ hu (by simp) 3 le_rfl hpos
  exact ⟨a 0, mem_sdiff.mp (mem 0 (by decide)).1⟩

noncomputable def tint (c : V → V → C) (f : W → V) (e : W × W) : C := c (f e.1) (f e.2)

def Placed (c : V → V → C) (S : Finset V) (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ f : W → V, (∀ x ∈ X, f x ∈ S) ∧ Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E

omit [DecidableEq W] [DecidableEq V] [DecidableEq C] in
theorem tint_eq {f g : W → V} (inside : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (agree : ∀ x ∈ X, g x = f x) : ∀ e ∈ E, tint c g e = tint c f e := by
  intro e he
  rw [tint, agree e.1 (inside e he).1, agree e.2 (inside e he).2]
  rfl

private theorem inject_union {A B : Type*} [DecidableEq A] [DecidableEq B]
    {f g : A → B} {s : Finset A} {l : ℕ} {a : ℕ → A} {v : ℕ → B}
    (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x)
    (new : Set.InjOn v ↑(range l)) (read : ∀ i < l, g (a i) = v i)
    (avoids : ∀ i < l, v i ∉ s.image f) :
    Set.InjOn g ↑(s ∪ (range l).image a) := by
  have cross (x : A) (hx : x ∈ s) (y : A) (hy : y ∈ (range l).image a) : g x ≠ g y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [agree x hx, read i (mem_range.mp hi)]
    exact fun eq => avoids i (mem_range.mp hi) (mem_image.mpr ⟨x, hx, eq⟩)
  intro x hx y hy eq
  rcases mem_union.mp hx with ox | nx <;> rcases mem_union.mp hy with oy | ny
  · rw [agree _ ox, agree _ oy] at eq
    exact old ox oy eq
  · exact (cross _ ox _ ny eq).elim
  · exact (cross _ oy _ nx eq.symm).elim
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp nx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ny
    rw [read _ (mem_range.mp hi), read _ (mem_range.mp hj)] at eq
    exact congrArg a (new hi hj eq)

omit [DecidableEq V] [DecidableEq W] in
private theorem extend_ring {l : ℕ} {a : ℕ → W} (inj : Set.InjOn a ↑(range l))
    (fresh : ∀ i < l, a i ∉ R) (cl : a l = a 0)
    {v : ℕ → V} (vc : v l = v 0) (hl : 3 ≤ l) (f : W → V) :
    ∃ g : W → V, (∀ x ∈ R, g x = f x) ∧ (∀ i ≤ l, g (a i) = v i) := by
  let u : ↥(range l) → W := fun i => a i.val
  let w : ↥(range l) → V := fun i => v i.val
  have iu : Function.Injective u :=
    fun i j eq => Subtype.ext (inj i.property j.property eq)
  let g := Function.extend u w f
  have at_i (i : ℕ) (hi : i < l) : g (a i) = v i :=
    iu.extend_apply w f ⟨i, mem_range.mpr hi⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact fresh i.val (mem_range.mp i.property) hx
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · rw [cl, vc]
      exact at_i 0 (by omega)
    · exact at_i i lt

/-- Pick one cycle at a time in the same deepest layer. Both images of the
previous embedding are removed before the next invocation of the supply. -/
theorem place_rings (r : Rings R D) (supply : RingSupply c S h) (hpos : 3 ≤ h)
    (size : R.card ≤ h) : Placed c S R D := by
  induction r with
  | empty =>
    obtain ⟨v, _⟩ := supply.spare hpos ∅ (by simp)
    exact ⟨fun _ => v, by simp, by simp, by simp⟩
  | @add R D old l hl a cl inj fresh ih =>
    have sr : R.card ≤ h := (card_le_card (subset_union_left ..)).trans size
    have sl : l ≤ h := by
      have s := (card_le_card (subset_union_right ..)).trans size
      rwa [card_image_iff.mpr inj, card_range] at s
    obtain ⟨f, inside, vf, ef⟩ := ih sr
    obtain ⟨v, vc, vi, ei, mem⟩ := supply (R.image f) (D.image (tint c f))
      (card_image_le.trans sr) (card_image_le.trans (old.info.1.trans sr)) l hl sl
    obtain ⟨g, agree, read⟩ := extend_ring inj fresh cl vc hl f
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with ho | hn
      · rw [agree _ ho]
        exact inside x ho
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      rw [read i (mem_range.mp hi).le]
      exact (mem_sdiff.mp (mem i (mem_range.mp hi)).1).1
    · exact inject_union vf agree vi (fun i hi => read i hi.le)
        (fun i hi => (mem_sdiff.mp (mem i hi).1).2)
    · refine inject_union ef (tint_eq old.info.2 agree) ei ?_ (fun i hi => (mem i hi).2)
      intro i hi
      change c (g (a i)) (g (a (i+1))) = c (v i) (v (i+1))
      rw [read i hi.le, read (i+1) hi]

end Rainbow
