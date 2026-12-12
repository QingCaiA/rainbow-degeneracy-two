import Rainbow.UpperSplit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Rainbow.Cuts

open Real

theorem save {E t y : ℕ} (hy : 0 < y) (ht : 2 ≤ t) (h : E ≤ 4*t*y) :
    (E:ℝ) * (log (↑(y+t:ℕ)) - log y) ≤ 16 * (edges t : ℝ) := by
  have hyp : 0 < (y:ℝ) := by exact_mod_cast hy
  have ht' : 0 < ((y:ℝ)+t) := by positivity
  have h1 : log ((y:ℝ)+t) - log y ≤ t / (y:ℝ) := by
    rw [← log_div ht'.ne' hyp.ne']
    refine (log_le_sub_one_of_pos (div_pos ht' hyp)).trans ?_
    rw [add_div,div_self hyp.ne']
    linarith
  have ht2 : t*t ≤ 4 * edges t := by nlinarith [twice t]
  have ht3 : (t:ℝ)*t ≤ 4 * edges t := by exact_mod_cast ht2
  have h' : (E:ℝ) ≤ 4 * t * y := by exact_mod_cast h
  rw [Nat.cast_add]
  calc
    _ ≤ (E:ℝ)*(t/y) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ 4*(t:ℝ)*y*(t/y) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = 4*(t:ℝ)*t := by rw [mul_assoc, mul_div_cancel₀ _ hyp.ne']
    _ ≤ _ := by linarith

theorem progress {k r x X C : ℕ} (hr : 64 ≤ r) (hk : r*r ≤ k)
    (hlog : 128 * (k:ℝ) ≤ r * (r:ℝ) * log r)
    (hX : 4*k*r ≤ X) (hx : 0 < x) (hxn : x ≤ top k r)
    (hs : x < 16*k ∨ edges x ≤ k*top k r)
    (hpot : (big k r : ℝ)*(log X - log x) ≤ 16 * (C:ℝ)) :
    k*k ≤ C := by
  have hk' : 1 ≤ k := by nlinarith
  have hs' : x*x ≤ 64*k*k*r := by
    rcases hs with h|h
    · nlinarith [Nat.mul_le_mul_left (k*k) hr]
    · unfold top at h hxn
      nlinarith only [twice x,h,hxn,Nat.mul_le_mul_left (k*r) hk']
  have hsq : x*x*r ≤ 4*(X*X) := by
    nlinarith only [Nat.mul_le_mul_right r hs', Nat.mul_self_le_mul_self hX]
  have hpow : x^4*r ≤ X^4 := by
    apply le_of_mul_le_mul_right _ (show 0<r by omega)
    nlinarith only [Nat.mul_self_le_mul_self hsq, Nat.mul_le_mul_left (X^4) hr,
      Nat.zero_le (X^4)]
  have hpow' : (x:ℝ)^4*r ≤ (X:ℝ)^4 := by exact_mod_cast hpow
  have hlog' := log_le_log (by positivity) hpow'
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hlog'
  norm_num at hlog'
  have haux : log r ≤ 4*(log X-log x) := by linarith only [hlog']
  have h1 := mul_le_mul_of_nonneg_left haux (show 0 ≤ (big k r:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)
  unfold big at hpot h1
  push_cast at hpot h1
  have hC : (k:ℝ)*k ≤ C := by nlinarith only [hpot,h1,h2,Nat.cast_nonneg (α := ℝ) C]
  exact_mod_cast hC

end Rainbow.Cuts
