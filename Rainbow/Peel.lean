import Rainbow.Counts

/-! Control the number of low colour-degree vertices by counting incidences
between vertices and colours. All counts are integral. -/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S T : Finset V} {B F : Finset C} {b A h q : ℕ}

private noncomputable def supportV (c : V → V → C) (S : Finset V) (i : C) :=
  S.filter (fun x => i ∈ palette c S x)

private lemma vertex_cost (H : Caps c S B b A) (i : C) :
    2*mass c S {i} ≤ 3*b*(supportV c S i).card := by
  let U := supportV c S i
  have h1 : mass c S {i} ≤ U.card^2 := by
    apply le_trans _ (mass_le c U {i})
    apply card_le_card
    rintro ⟨x,y⟩ e
    obtain ⟨hx, hy, hn, hc⟩ := mem_pairs.mp e
    have he := mem_singleton.mp hc
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨hx, mem_image.mpr ⟨y,mem_erase.mpr ⟨hn.symm,hy⟩,he⟩⟩,
      mem_filter.mpr ⟨hy,mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,hx⟩,(H.sym y x).trans he⟩⟩, hn, hc⟩
  have h2 : mass c S {i} ≤ 2*b^2 := (H.all i).trans (Nat.mul_le_mul_left _ H.sq)
  change 2*mass c S {i} ≤ 3*b*U.card
  rcases le_total (2*U.card) (3*b) with hl|hl
  · nlinarith only [h1, Nat.mul_le_mul_right U.card hl]
  · nlinarith only [h2, Nat.mul_le_mul_left b hl, Nat.zero_le (b^2)]

private lemma supports_cost (I : Finset C)
    (hc : ∀ x ∈ S, (palette c S x).card ≤ q) :
    (∑ i ∈ I, (supportV c S i).card) ≤ S.card*q := by
  calc
    _ = ∑ x ∈ S, (I.filter fun i => i ∈ palette c S x).card := by
      simp only [supportV, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ S, q := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (hc x hx)
      exact card_le_card fun _ hi => (mem_filter.mp hi).2
    _ = _ := by simp

lemma low (H : Caps c S B b A) {q : ℕ} (hT : T ⊆ S)
    (h : ∀ x ∈ T, (palette c T x).card ≤ q) : 2*T.card ≤ 2+3*q*b := by
  let I := T.biUnion (palette c T)
  have hm : mass c T I = T.card*(T.card-1) := by
    rw [mass_rows]
    apply sum_const_nat
    intro x hx
    have he : nbr c T I x = T.erase x := by
      ext y
      rw [mem_nbr, mem_erase]
      exact ⟨fun a => ⟨a.2.1.symm,a.1⟩, fun a =>
        ⟨a.2,a.1.symm,mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_erase.mpr a)⟩⟩⟩
    rw [he, card_erase_of_mem hx]
  have he : T.card*(2*(T.card-1)) ≤ T.card*(3*q*b) := by
    calc
      _ = 2*mass c T I := by rw [hm]; ring
      _ = ∑ i ∈ I, 2*mass c T {i} := by rw [mass_sum, mul_sum]
      _ ≤ ∑ i ∈ I, 3*b*(supportV c T i).card :=
        sum_le_sum fun i _ => vertex_cost (H.sub hT Subset.rfl) i
      _ ≤ 3*b*(T.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (supports_cost I h)
      _ = _ := by ring
  by_cases hz : T.card = 0
  · omega
  · have := Nat.le_of_mul_le_mul_left he (by omega)
    omega


private lemma outside {x : V} (hx : x ∈ S \ core c S F q) :
    (palette c S x).card ≤ q + F.card := by
  obtain ⟨hxs,hxc⟩ := mem_sdiff.mp hx
  have he : (palette c S x \ F).card ≤ q := le_of_not_gt fun hgt =>
    hxc (mem_filter.mpr ⟨hxs,hgt⟩)
  exact (card_le_card_sdiff_add_card (s := palette c S x) (t := F)).trans
    (Nat.add_le_add_right he _)

lemma core_loss (H : Caps c S B b A) (hh : 3 ≤ h) (hF : F.card ≤ h) :
    S.card ≤ (core c S F (2*h)).card + 5*h*b := by
  let K := core c S F (2*h)
  let T := S \ K
  have hs : T ⊆ S := sdiff_subset
  have hT : ∀ x ∈ T, (palette c T x).card ≤ 3*h := by
    intro x hx
    have hm : palette c T x ⊆ palette c S x := by
      apply image_mono
      exact fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,hs (mem_erase.mp hy).2⟩
    exact (card_le_card hm).trans ((outside hx).trans (by omega))
  have hv : T.card + K.card = S.card :=
    card_sdiff_add_card_eq_card (show K ⊆ S from filter_subset _ _)
  have hl := low H hs hT
  have hb := H.pos
  change S.card ≤ K.card + 5*h*b
  nlinarith only [hv, hl, Nat.mul_le_mul hh hb]

private lemma row_cost (H : Caps c S B b A) {x : V} (hx : x ∈ S) :
    (nbr c S B x).card ≤ (palette c S x).card*b := by
  let I := palette c S x ∩ B
  have ht : (nbr c S B x : Set V).MapsTo (c x) I := by
    intro y hy
    obtain ⟨hs,hn,hc⟩ := mem_nbr.mp hy
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hn.symm,hs⟩),hc⟩
  rw [card_eq_sum_card_fiberwise ht]
  calc
    _ ≤ ∑ _i ∈ I, b := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (degree_bound H.sym hx (H.small i (mem_inter.mp hi).2))
      apply card_le_card
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨hs,hn,_⟩ := mem_nbr.mp hy
      exact mem_nbr.mpr ⟨hs,hn,mem_singleton.mpr he⟩
    _ = I.card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card inter_subset_left)

lemma peel (H : Caps c S B b A) (hh : 3 ≤ h) (T : Finset V) (ht : T ⊆ S) :
    mass c T B ≤ mass c (core c T ∅ (2*h)) B + 40*h^2*b^2 := by
  let K := core c T ∅ (2*h)
  have HK : K ⊆ T := filter_subset _ _
  have HT := H.sub ht (show B ⊆ B from Subset.rfl)
  have hc : (T \ K).card ≤ 5*h*b := by
    rw [card_sdiff HK]
    exact Nat.sub_le_iff_le_add'.mpr (core_loss HT hh (by simp))
  apply (mass_drop H.sym B HK).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ 2 * ∑ _x ∈ T \ K, 2*h*b := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro x hx
      apply (row_cost HT (mem_sdiff.mp hx).1).trans
      apply Nat.mul_le_mul_right
      simpa only [card_empty, Nat.add_zero] using outside hx
    _ = 2 * ((T \ K).card * (2*h*b)) := by simp
    _ ≤ 2 * (5*h*b * (2*h*b)) := by gcongr
    _ = 20*h^2*b^2 := by ring
    _ ≤ 40*h^2*b^2 := by gcongr; omega

end Rainbow
