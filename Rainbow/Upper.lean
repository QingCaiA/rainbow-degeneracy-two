import Rainbow.UpperGrowth

/-!
# Upper bound via monochromatic binary cuts

The equal-clique reserve and the use of a second collection of cliques
follow Wu and Yan, arXiv:2309.05606, Section 4. Here a split rule maintaining
a gap in the remaining colour balances replaces the separate cases in
their Stage 2. The potential uses the natural logarithm.
-/

namespace Rainbow
open Real Filter

namespace Cuts

theorem parameters (k : ℕ) (hk : 1 ≤ k) (hl : 10000 ≤ log k) :
    ∃ r : ℕ, 64 ≤ r ∧ r*r ≤ k ∧ 128 * (k:ℝ) ≤ r*(r:ℝ)*log r ∧
      (top k r : ℝ) ≤ 800 * sqrt ((k:ℝ)^3 / log k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl' : 0 < log k := by linarith
  let q := sqrt ((k:ℝ) / log k)
  let r := ⌊100*q⌋₊
  have hq2 : q^2 = (k:ℝ) / log k := sq_sqrt (by positivity)
  have heq : q^2 * log k = k := by rw [hq2,div_mul_cancel₀ _ hl'.ne']
  have hq : 1 ≤ q := by
    have h1 : (1:ℝ) ≤ q^2 := by
      rw [hq2]
      exact (one_le_div hl').mpr (log_le_self hk'.le)
    nlinarith [show 0 ≤ q from sqrt_nonneg _]
  have hru : (r:ℝ) ≤ 100*q := Nat.floor_le (by positivity)
  have hrl : 64*q ≤ (r:ℝ) := by
    have : 100*q < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hr : (64:ℝ) ≤ r := by linarith
  have hr2 : (r:ℝ)*r ≤ k := by
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg q)]
  have hqr : 4096*q^2 ≤ (r:ℝ)*r := by nlinarith
  have hkr : sqrt (k:ℝ) ≤ (r:ℝ)*r := by
    have hs := log_le_self (sqrt_nonneg (k:ℝ))
    rw [log_sqrt hk'.le] at hs
    have h1 : sqrt (k:ℝ) ≤ 2*q^2 := by
      apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hk')
      nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg q),heq,sq_sqrt hk'.le]
    nlinarith
  have hlog : log k ≤ 4*log r := by
    have h := log_le_log (sqrt_pos_of_pos hk') hkr
    rw [log_sqrt hk'.le,log_mul (by linarith) (by linarith)] at h
    linarith
  refine ⟨r,by exact_mod_cast hr,by exact_mod_cast hr2,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hqr hl'.le,
      mul_le_mul_of_nonneg_left hlog (mul_self_nonneg (r:ℝ)),heq,hk']
  · have hscale : (k:ℝ)*q = sqrt ((k:ℝ)^3 / log k) := by
      rw [show (k:ℝ)^3 / log k = ((k:ℝ)*q)^2 by
        rw [mul_pow,hq2]; ring, sqrt_sq (by positivity)]
    unfold top
    push_cast
    rw [← hscale]
    nlinarith only [mul_le_mul_of_nonneg_left hru hk'.le]

end Cuts

/-- All budgets of the prescribed total can be achieved using binary cuts,
simultaneously for every order at or above the displayed bound. -/
theorem upper : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
    800 * sqrt ((k:ℝ)^3 / log k) ≤ n →
    ∀ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 → Plan n e := by
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 10000)]
    with k hk hl n hn
  obtain ⟨r,hr,hrk,hlog',hscale⟩ := Cuts.parameters k hk hl
  have hm : 2*k < Cuts.top k r := by unfold Cuts.top; nlinarith
  have hnm : Cuts.top k r ≤ n := by exact_mod_cast hscale.trans hn
  exact Cuts.extend hm hnm (Cuts.exactOrder hr hrk hlog')

end Rainbow
