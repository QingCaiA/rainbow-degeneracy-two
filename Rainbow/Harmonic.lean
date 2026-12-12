import Rainbow.Counts

/-! Charge an erased vertex against the increment of the natural logarithm.
For a singleton the mass is zero, including when the cutoff is zero. -/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}

private lemma log_increment (x y z L : ℝ)
    (hy : 0 < y) (hxy : y+1 = x) (hL : 0 ≤ L) (hz : x*z ≤ L) :
    z ≤ L * (Real.log x - Real.log y) := by
  have hx : 0 < x := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at he
  have ht := mul_le_mul_of_nonneg_right he hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at ht
  have h : 1 ≤ (Real.log x - Real.log y) * x := by linarith only [ht,hxy]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h hL, hz]

private lemma no_pairs (c : V → V → C) (S : Finset V) (B : Finset C) (hc : S.card ≤ 1) :
    mass c S B = 0 := by
  apply card_eq_zero.mpr
  apply subset_empty.mp
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,hn,_⟩ := mem_pairs.mp h
  exact (hn (card_le_one_iff.mp hc hx hy)).elim

lemma harmonic (hs : ∀ x y, c x y = c y x) (S : Finset V) (B : Finset C) (d L : ℕ)
    (step : ∀ T ⊆ S, d < T.card → ∃ x ∈ T, T.card * (nbr c T B x).card ≤ L) :
    (mass c S B : ℝ) ≤ (d:ℝ)^2 + 2*L*(1+Real.log S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hlog : 0 ≤ Real.log S.card := by
      by_cases he : S.card = 0
      · simp [he]
      · exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero he))
    by_cases hc : S.card ≤ 1
    · rw [no_pairs c S B hc, Nat.cast_zero]
      positivity
    by_cases hd : S.card ≤ d
    · have hm : mass c S B ≤ d^2 := (mass_le c S B).trans (by gcongr)
      exact le_add_of_le_of_nonneg (by exact_mod_cast hm) (by positivity)
    obtain ⟨x,hx,hdeg⟩ := step S Subset.rfl (by omega)
    have he : S \ S.erase x = {x} := by
      ext y
      by_cases h : y = x
      · simp [h,hx]
      · simp [h]
    have hd := mass_drop hs B (erase_subset x S)
    rw [he, sum_singleton] at hd
    have hdrop : (mass c S B : ℝ) ≤ mass c (S.erase x) B + 2*(nbr c S B x).card :=
      by exact_mod_cast hd
    have hb := ih (S.erase x) (erase_ssubset hx) (fun T ht => step T (ht.trans (erase_subset x S)))
    have hcard := card_erase_add_one hx
    have hinc := log_increment S.card (S.erase x).card (nbr c S B x).card L
      (by exact_mod_cast (show 0 < (S.erase x).card by omega))
      (by exact_mod_cast hcard) (by positivity) (by exact_mod_cast hdeg)
    linarith only [hdrop,hb,hinc]

end Rainbow
