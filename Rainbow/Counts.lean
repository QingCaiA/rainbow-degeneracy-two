import Rainbow.Basic

/-! Counts of oriented edges. Symmetry is used explicitly where both
orientations must contribute equally. -/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S T X Y : Finset V} {B F : Finset C} {x y : V} {b A : ℕ}

@[simp] lemma mem_pairs :
    (x,y) ∈ pairs c S B ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ c x y ∈ B := by
  simp [pairs, and_assoc]

@[simp] lemma mem_nbr :
    y ∈ nbr c S B x ↔ y ∈ S ∧ x ≠ y ∧ c x y ∈ B := by
  simp [nbr]

lemma mass_mono (hT : T ⊆ S) (hF : F ⊆ B) : mass c T F ≤ mass c S B := by
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨hx, hy, hn, hc⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨hT hx, hT hy, hn, hF hc⟩

lemma Caps.sub (H : Caps c S B b A) (hT : T ⊆ S) (hF : F ⊆ B) : Caps c T F b A :=
  ⟨H.sym, H.pos, H.sq, fun i => (mass_mono hT Subset.rfl).trans (H.all i),
    fun i hi => (mass_mono hT Subset.rfl).trans (H.small i (hF hi))⟩

lemma mass_sum (c : V → V → C) (S : Finset V) (B : Finset C) :
    mass c S B = ∑ i ∈ B, mass c S {i} := by
  symm
  simpa only [mass, pairs, mem_singleton, filter_filter] using
    sum_card_fiberwise_eq_card_filter
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2) B (fun p => c p.1 p.2)

lemma mass_le (c : V → V → C) (S : Finset V) (B : Finset C) : mass c S B ≤ S.card^2 := by
  unfold mass pairs
  exact (card_filter_le _ _).trans (by rw [card_product, sq])

lemma mass_bound (c : V → V → C) (S : Finset V) (B : Finset C) (d : ℕ)
    (H : ∀ i ∈ B, mass c S {i} ≤ 2*d) : mass c S B ≤ B.card * (2*d) := by
  rw [mass_sum]
  exact (sum_le_sum H).trans (by simp)

private noncomputable def box (c : V → V → C) (X Y : Finset V) (B : Finset C) :=
  (X ×ˢ Y).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ B

private lemma mem_box :
    (x,y) ∈ box c X Y B ↔ x ∈ X ∧ y ∈ Y ∧ x ≠ y ∧ c x y ∈ B := by
  simp [box, and_assoc]

private lemma box_rows (c : V → V → C) (X Y : Finset V) (B : Finset C) :
    (box c X Y B).card = ∑ x ∈ X, (nbr c Y B x).card := by
  simp only [box, nbr, card_eq_sum_ones, sum_filter, sum_product]

private lemma box_swap (hs : ∀ x y, c x y = c y x) (X Y : Finset V) (B : Finset C) :
    (box c X Y B).card = (box c Y X B).card := by
  apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
  rintro ⟨x,y⟩
  simp only [Prod.swap_prod_mk, mem_box]
  rw [hs x y, ne_comm]
  exact and_left_comm

lemma mass_rows (c : V → V → C) (S : Finset V) (B : Finset C) :
    mass c S B = ∑ x ∈ S, (nbr c S B x).card := box_rows c S S B

lemma across (hs : ∀ x y, c x y = c y x) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hd : Disjoint X Y) (B : Finset C) :
    2 * (∑ x ∈ X, (nbr c Y B x).card) ≤ mass c S B := by
  have h : Disjoint (box c X Y B) (box c Y X B) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h₁ h₂
    exact disjoint_left.mp hd (mem_box.mp h₁).1 (mem_box.mp h₂).1
  rw [← box_rows, two_mul]
  calc
    _ = (box c X Y B ∪ box c Y X B).card := by
      rw [card_union_of_disjoint h, box_swap hs X Y B]
    _ ≤ mass c S B := by
      apply card_le_card
      rintro ⟨x,y⟩ hxy
      rcases mem_union.mp hxy with ha | ha
      · obtain ⟨hx,hy,hn,hc⟩ := mem_box.mp ha
        exact mem_pairs.mpr ⟨hX hx,hY hy,hn,hc⟩
      · obtain ⟨hx,hy,hn,hc⟩ := mem_box.mp ha
        exact mem_pairs.mpr ⟨hY hx,hX hy,hn,hc⟩

lemma degree_bound (hs : ∀ x y, c x y = c y x) {x : V} (hx : x ∈ S) {i : C}
    (hi : mass c S {i} ≤ 2*b) : (nbr c S {i} x).card ≤ b := by
  have h := (across hs (singleton_subset_iff.mpr hx) (erase_subset x S)
    (by simp) {i}).trans hi
  have he : nbr c (S.erase x) {i} x = nbr c S {i} x := by
    ext y
    simp only [mem_nbr, mem_erase]
    exact ⟨fun t => ⟨t.1.2,t.2⟩, fun t => ⟨⟨t.2.1.symm,t.1⟩,t.2⟩⟩
  rw [sum_singleton, he] at h
  omega


lemma mass_drop (hs : ∀ x y, c x y = c y x) (B : Finset C) (hT : T ⊆ S) :
    mass c S B ≤ mass c T B + 2 * ∑ x ∈ S \ T, (nbr c S B x).card := by
  have h : pairs c S B ⊆ pairs c T B ∪ (box c (S \ T) S B ∪ box c S (S \ T) B) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp hxy
    by_cases hxt : x ∈ T
    · by_cases hyt : y ∈ T
      · exact mem_union_left _ (mem_pairs.mpr ⟨hxt,hyt,hn,hc⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_box.mpr ⟨hT hxt, mem_sdiff.mpr ⟨hy,hyt⟩,hn,hc⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_box.mpr ⟨mem_sdiff.mpr ⟨hx,hxt⟩,hy,hn,hc⟩))
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply (card_union_le _ _).trans
  rw [box_swap hs S (S \ T) B, box_rows, two_mul]

lemma remove_loss (H : Caps c S B b A) (T : Finset V) (ht : T ⊆ S)
    (D : Finset V) (F : Finset C) :
    mass c T B ≤ mass c (T \ D) (B \ F) + 2*D.card*S.card + 2*F.card*b := by
  have hdeg : (∑ x ∈ T \ (T \ D), (nbr c T B x).card) ≤ D.card*S.card := by
    have hsub : T \ (T \ D) ⊆ D := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      by_contra h
      exact h₂ (mem_sdiff.mpr ⟨h₁,h⟩)
    calc
      _ ≤ ∑ _x ∈ T \ (T \ D), S.card := by
        exact sum_le_sum fun _ _ => (card_filter_le _ _).trans (card_le_card ht)
      _ = (T \ (T \ D)).card * S.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
  have hcol : mass c (T \ D) B ≤ mass c (T \ D) (B \ F) + 2*F.card*b := by
    have hsub : pairs c (T \ D) B ⊆ pairs c (T \ D) (B \ F) ∪ pairs c (T \ D) (B ∩ F) := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp hxy
      by_cases hf : c x y ∈ F
      · exact mem_union_right _ (mem_pairs.mpr ⟨hx,hy,hn,mem_inter.mpr ⟨hc,hf⟩⟩)
      · exact mem_union_left _ (mem_pairs.mpr ⟨hx,hy,hn,mem_sdiff.mpr ⟨hc,hf⟩⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    have h' := H.sub (sdiff_subset (t := D) |>.trans ht) (show B ∩ F ⊆ B from inter_subset_left)
    apply (mass_bound c (T \ D) (B ∩ F) b h'.small).trans
    rw [← mul_assoc, mul_comm _ 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  have hd := mass_drop H.sym B (show T \ D ⊆ T from sdiff_subset)
  rw [mul_assoc 2 D.card]
  omega

end Rainbow
