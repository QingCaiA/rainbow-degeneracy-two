import Rainbow.EmbedRings

namespace Rainbow
open Finset
variable {W V C : Type*} [DecidableEq W] [DecidableEq V] [DecidableEq C]
  {X R : Finset W} {E D : Finset (W × W)} {S : Finset V} {c : V → V → C}
  {h b A : ℕ} {B : Finset C}

/-- Simultaneously remove all vertices seeing at most 2h colours. -/
noncomputable def layer (c : V → V → C) (h : ℕ) (S : Finset V) : ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) S (fun _ U => core c U ∅ (2*h))

theorem layer_nested (c : V → V → C) (h : ℕ) (S : Finset V) :
    Antitone (layer c h S) :=
  antitone_nat_of_succ_le fun _ => filter_subset _ _

theorem layer_sub (c : V → V → C) (h : ℕ) (S : Finset V) (j : ℕ) :
    layer c h S j ⊆ S := layer_nested c h S (Nat.zero_le j)

/-- Forbid colours already present and all colours to occupied vertices.
The union has size at most 2h even if some exclusions coincide. -/
theorem layer_next {x : V} {j : ℕ} (hx : x ∈ layer c h S (j+1))
    (U : Finset V) (F : Finset C) (hu : U.card ≤ h) (hf : F.card ≤ h) :
    ∃ y ∈ layer c h S j, y ∉ U ∧ c x y ∉ F := by
  have many := (mem_filter.mp hx).2
  rw [sdiff_empty] at many
  have few : (U.image (c x) ∪ F).card ≤ 2*h := by
    have iu : (U.image (c x)).card ≤ h := card_image_le.trans hu
    exact (card_union_le _ _).trans (by omega)
  by_contra bad
  refine (not_lt_of_ge ((card_le_card ?_).trans few)) many
  intro col hcol
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hcol
  by_cases occ : y ∈ U
  · exact mem_union_left _ (mem_image_of_mem _ occ)
  · exact mem_union_right _ (by
      by_contra out
      exact bad ⟨y, (mem_erase.mp hy).2, occ, out⟩)

private theorem inject_insert {I J : Type*} [DecidableEq I] [DecidableEq J]
    {f g : I → J} {s : Finset I} {i : I}
    (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x) (new : g i ∉ s.image f) :
    Set.InjOn g ↑(insert i s) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl | ox <;> rcases mem_insert.mp hy with rfl | oy
  · rfl
  · exact (new (mem_image.mpr ⟨y, oy, (agree y oy).symm.trans eq.symm⟩)).elim
  · exact (new (mem_image.mpr ⟨x, ox, (agree x ox).symm.trans eq⟩)).elim
  · rw [agree x ox, agree y oy] at eq
    exact old ox oy eq

omit [DecidableEq C] in
private theorem add_vertex {u : W} {y : V} {f : W → V}
    (fresh : u ∉ X) (inside : ∀ x ∈ X, f x ∈ S) (vf : Set.InjOn f ↑X)
    (hy : y ∈ S) (free : y ∉ X.image f) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ g u = y ∧
      (∀ x ∈ insert u X, g x ∈ S) ∧ Set.InjOn g ↑(insert u X) := by
  let g := Function.update f u y
  have same : ∀ x ∈ X, g x = f x :=
    fun x hx => Function.update_of_ne (show x ≠ u from fun eq => fresh (eq ▸ hx)) _ _
  have read : g u = y := Function.update_self ..
  refine ⟨g, same, read, ?_, inject_insert vf same (read.symm ▸ free)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | old
  · rwa [read]
  · rw [same _ old]
    exact inside _ old

/-- Each new source vertex costs one layer. The old edge colours stay
unchanged, and the new edge (if any) avoids all of them. -/
theorem place_forest (r : Rings R D) (t : ForestOver R D X E)
    (supply : RingSupply c (layer c h S h) h) (hpos : 3 ≤ h)
    (j : ℕ) (size : j + X.card ≤ h) : Placed c (layer c h S j) X E := by
  induction t generalizing j with
  | start =>
    obtain ⟨f, loc, vf, ef⟩ := place_rings r supply hpos (by omega)
    exact ⟨f, fun x hx => layer_nested c h S (by omega : j ≤ h) (loc x hx), vf, ef⟩
  | @isolated X E old u fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f, loc, vf, ef⟩ := ih (j+1) (by omega)
    obtain ⟨y, hy, free⟩ := supply.spare hpos (X.image f) (card_image_le.trans (by omega))
    obtain ⟨g, same, _, inside, vg⟩ := add_vertex fresh
      (fun x hx => layer_nested c h S (Nat.le_succ j) (loc x hx)) vf
      (layer_nested c h S (by omega : j ≤ h) hy) free
    exact ⟨g, inside, vg, ef.congr (fun e he => (tint_eq (old.info r).2 same e he).symm)⟩
  | @leaf X E old x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f, loc, vf, ef⟩ := ih (j+1) (by omega)
    obtain ⟨y, hy, free, safe⟩ := layer_next (loc x parent) (X.image f) (E.image (tint c f))
      (card_image_le.trans (by omega)) (card_image_le.trans ((old.info r).1.trans (by omega)))
    obtain ⟨g, same, read, inside, vg⟩ := add_vertex fresh
      (fun z hz => layer_nested c h S (Nat.le_succ j) (loc z hz)) vf hy free
    refine ⟨g, inside, vg, inject_insert ef (tint_eq (old.info r).2 same) ?_⟩
    change c (g x) (g u) ∉ _
    rwa [same _ parent, read]

theorem layer_mass (peel : ∀ T ⊆ S,
    mass c T B ≤ mass c (core c T ∅ (2*h)) B + 40*h^2*b^2) (j : ℕ) :
    mass c S B ≤ mass c (layer c h S j) B + j*(40*h^2*b^2) := by
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    have step := peel _ (layer_sub c h S j)
    rw [show layer c h S (j+1) = core c (layer c h S j) ∅ (2*h) from rfl, Nat.succ_mul j]
    omega

/-- Pass to the deepest layer and then discard both previously used sets. -/
theorem layer_supply
    (hm : bound h b A S.card + 40*(h:ℝ)^3*b^2 + 2*h*S.card + 2*h*b < mass c S B)
    (peel : ∀ T ⊆ S, mass c T B ≤ mass c (core c T ∅ (2*h)) B + 40*h^2*b^2)
    (loss : ∀ T ⊆ S, ∀ U : Finset V, ∀ F : Finset C,
      mass c T B ≤ mass c (T \ U) (B \ F) + 2*U.card*S.card + 2*F.card*b)
    (rings : ∀ T ⊆ S, ∀ F : Finset C, F.card ≤ h → ∀ l : ℕ, 3 ≤ l → l ≤ h →
      bound h b A S.card < (mass c T (B \ F) : ℝ) → RingIn c T F l) :
    RingSupply c (layer c h S h) h := by
  intro U F hu hf l hl lh
  have sub := layer_sub c h S h
  apply rings _ (sdiff_subset.trans sub) _ hf _ hl lh
  have pre := layer_mass peel h
  have post := loss _ sub U F
  have dv : 2*U.card*S.card ≤ 2*h*S.card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
  have dc : 2*F.card*b ≤ 2*h*b :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
  have norm : h*(40*h^2*b^2) = 40*h^3*b^2 := by ring
  rw [norm] at pre
  have total : mass c S B ≤ mass c (layer c h S h \ U) (B \ F) +
      40*h^3*b^2 + 2*h*S.card + 2*h*b := by omega
  have lifted : (mass c S B : ℝ) ≤ mass c (layer c h S h \ U) (B \ F) +
      40*(h:ℝ)^3*b^2 + 2*h*S.card + 2*h*b := by exact_mod_cast total
  linarith only [hm, lifted]

/-- The finite embedding theorem. The three counting inputs are proved
separately. They do not depend on the source pseudoforest. -/
theorem embed_pseudoforest (p : Pseudoforest X E) (hpos : 3 ≤ h) (hX : X.card ≤ h)
    (hm : bound h b A S.card + 40*(h:ℝ)^3*b^2 + 2*h*S.card + 2*h*b < mass c S B)
    (peel : ∀ T ⊆ S, mass c T B ≤ mass c (core c T ∅ (2*h)) B + 40*h^2*b^2)
    (loss : ∀ T ⊆ S, ∀ U : Finset V, ∀ F : Finset C,
      mass c T B ≤ mass c (T \ U) (B \ F) + 2*U.card*S.card + 2*F.card*b)
    (rings : ∀ T ⊆ S, ∀ F : Finset C, F.card ≤ h → ∀ l : ℕ, 3 ≤ l → l ≤ h →
      bound h b A S.card < (mass c T (B \ F) : ℝ) → RingIn c T F l) :
    Copy c X E := by
  obtain ⟨R, D, r, t⟩ := p
  obtain ⟨f, _, vf, ef⟩ := place_forest r t (layer_supply hm peel loss rings) hpos 0
    (by simpa using hX)
  exact ⟨f, vf, ef⟩

end Rainbow
