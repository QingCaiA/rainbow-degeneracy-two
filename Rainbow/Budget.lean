import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Integer colour budgets

A distribution with half the labels assigned equal small classes, and the
others sharing the remaining edges as evenly as possible. The comparison
with the deletion estimate uses explicit inequalities, including rounding.
-/

open Filter Finset

namespace Rainbow

noncomputable def scale (k : ℕ) : ℝ := Real.sqrt ((k : ℝ)^3 / Real.log k)

def Budget (R T U k n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ (b A : ℕ) (w : Fin k → ℕ) (B : Finset (Fin k)),
    (∑ i, w i) = n.choose 2 ∧ 1 ≤ b ∧ A ≤ b^2 ∧
    (∀ i, w i ≤ A) ∧ (∀ i ∈ B, w i ≤ b) ∧
    (R : ℝ)*b^2 + T*A*(1+Real.log n) + U*n < ∑ i ∈ B, (w i : ℝ)

/-- Exact division with a one-unit bonus on a subset of the large labels. -/
private theorem distribute (k n b : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : b ≤ k) :
    ∃ (w : Fin k → ℕ) (B : Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ i ∈ B, w i ≤ b) ∧ (∑ i ∈ B, w i) = (k/2)*b := by
  let p := k/2
  obtain ⟨B, _, hB⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin k))) (n := p) (by simp [p, Nat.div_le_self])
  let E := n.choose 2 - p*b
  let q := k-p
  have hq : 0 < q := by dsimp [p, q]; omega
  have hqk : k ≤ 2*q := by dsimp [p, q]; omega
  have hC : Bᶜ.card = q := by rw [card_compl, Fintype.card_fin, hB]
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
    (s := Bᶜ) (n := E%q) (by rw [hC]; exact (Nat.mod_lt _ hq).le)
  have hE : p*b ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [mul_right_comm]
    exact Nat.mul_le_mul (by dsimp [p]; omega) (by omega)
  have hsmall : b ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ B then b else E/q + if i ∈ S then 1 else 0
  have hsum : (∑ i ∈ B, w i) = p*b := by
    calc
      _ = ∑ _i ∈ B, b := sum_congr rfl fun i hi => by simp [w, hi]
      _ = _ := by simp [hB]
  have hrest : (∑ i ∈ Bᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Bᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => by simp [w, mem_compl.mp hi]
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w, B, ?_, ?_, ?_, hsum⟩
  · rw [← sum_add_sum_compl B, hsum, hrest]
    exact Nat.add_sub_of_le hE
  · intro i
    dsimp [w]
    split_ifs <;> omega
  · intro i hi
    simp [w, hi]

private theorem log_large :
    Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem ratio_large :
    Tendsto (fun k : ℕ => (k : ℝ) / Real.log k) atTop atTop := by
  refine ((Real.tendsto_exp_div_pow_atTop 1).comp log_large).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, pow_one, Real.exp_log (Nat.cast_pos.mpr hk)]

private theorem scale_lower (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, c * k ≤ scale k := by
  filter_upwards [ratio_large.eventually (eventually_ge_atTop (c^2))] with k hk
  apply Real.le_sqrt_of_sq_le
  calc
    _ = c^2*(k : ℝ)^2 := mul_pow _ _ _
    _ ≤ ((k : ℝ) / Real.log k)*(k : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ = (k : ℝ)^3 / Real.log k := by ring

theorem scale_large : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [one_mul] using scale_lower 1

private theorem floor_lower (D M : ℕ) (hd : 1 ≤ D) :
    ∀ᶠ k : ℕ in atTop, M*k ≤ ⌊scale k / D⌋₊ := by
  filter_upwards [scale_lower ((M : ℝ) * D)] with k hk
  apply Nat.le_floor
  rw [le_div_iff₀ (by exact_mod_cast hd : 0 < (D : ℝ)), Nat.cast_mul, mul_right_comm]
  exact hk

private theorem floor_upper (D k n : ℕ) (hd : 1 ≤ D) (hk : 1 ≤ k)
    (hl : 1 ≤ Real.log k) (he : n = ⌊scale k / D⌋₊) :
    (n : ℝ)^2 * D^2 * Real.log k ≤ (k : ℝ)^3 ∧ Real.log n ≤ 2 * Real.log k := by
  have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hl' : 0 < Real.log k := by linarith
  have hn : (n : ℝ)*D ≤ scale k := by
    apply (le_div_iff₀ (by linarith : 0 < (D : ℝ))).mp
    rw [he]
    exact Nat.floor_le (by unfold scale; positivity)
  have hs : (n : ℝ)^2 * D^2 * Real.log k ≤ (k : ℝ)^3 := by
    rw [← mul_pow, ← le_div_iff₀ hl']
    exact (Real.le_sqrt (by positivity) (by positivity)).mp hn
  refine ⟨hs, ?_⟩
  have hn' : (n : ℝ) ≤ (k : ℝ)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ ≤ (n : ℝ)^2 * D^2 * Real.log k := by
        have hD : 1 ≤ (D : ℝ)^2 := one_le_pow₀ hd'
        exact le_trans (le_mul_of_one_le_right (sq_nonneg _) hD)
          (le_mul_of_one_le_right (by positivity) hl)
      _ ≤ (k : ℝ)^3 := hs
      _ ≤ ((k : ℝ)^2)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hk' (by decide)
  rcases eq_or_ne n 0 with h|h
  · rw [h, Nat.cast_zero, Real.log_zero]; linarith
  · have hb := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hn'
    rw [Real.log_pow, Nat.cast_ofNat] at hb
    exact hb

/- Taking a cap of floor(n²/k)+1 accommodates rounding up on the large
   classes. It can also absorb an arbitrary fixed linear loss U*n. -/
private theorem cap_nat (k n U : ℕ) (hk : 1 ≤ k) (hn : (U+2)*k ≤ n) :
    U*n ≤ n^2/k+1 ∧ (n^2/k+1)*k ≤ 2*n^2 := by
  rw [Nat.add_mul] at hn
  constructor
  · apply Nat.le_succ_of_le
    rw [Nat.le_div_iff_mul_le hk, mul_right_comm, sq]
    exact Nat.mul_le_mul_right _ (by omega)
  · have h1 : n^2/k*k ≤ n^2 := by rw [mul_comm]; exact Nat.mul_div_le _ _
    have h2 : k ≤ n^2 := by
      rw [sq]
      exact le_trans (by omega : k ≤ n) (Nat.le_mul_of_pos_right _ (by omega))
    rw [Nat.add_mul, one_mul]
    omega

private theorem cap_real (k n A D L : ℝ) (hk : 0 < k) (hL : 0 ≤ L)
    (hn : n^2 * D^2 * L ≤ k^3) (hA : A*k ≤ 2*n^2) :
    D^2 * L * A ≤ 2*k^2 := by
  apply le_of_mul_le_mul_right _ hk
  calc
    _ = D^2 * L * (A*k) := by ring
    _ ≤ D^2 * L * (2*n^2) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 2 * (n^2 * D^2 * L) := by ring
    _ ≤ 2*k^3 := by gcongr
    _ = (2*k^2)*k := by ring

private theorem cap_square (k A b P D L : ℝ) (hA : 0 ≤ A)
    (hb : k ≤ 2*P*b) (hk : 0 ≤ k) (hP : 0 < P) (hD : 1 ≤ D)
    (hL : 8*P^2 ≤ L) (hcap : D^2 * L * A ≤ 2*k^2) : A ≤ b^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*P^2)
  calc
    _ ≤ L * A := mul_le_mul_of_nonneg_right hL hA
    _ ≤ D^2 * L * A := by
      have hl : 0 ≤ L := le_trans (by positivity) hL
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD)
    _ ≤ 2*k^2 := hcap
    _ ≤ 2*(2*P*b)^2 := by gcongr
    _ = 8*P^2*b^2 := by ring

/-- Comparison after multiplying by P. The three allowances use at most
    k²/18 and k²/12 in total, while the small classes use at least k²/6. -/
private theorem compare_mass (k n b p A R T U P D L l : ℝ)
    (hk : 0 < k) (hb : 0 ≤ b) (hA : 0 ≤ A) (hP : 0 < P) (hT : 0 ≤ T)
    (hp : k ≤ 3*p) (hbk : P*b ≤ k) (hkb : k ≤ 2*P*b)
    (hR : 18*R ≤ P) (hD : 24*P*(3*T+1) ≤ D^2)
    (hL : 1 ≤ L) (hl : l ≤ 2*L) (hcap : D^2 * L * A ≤ 2*k^2)
    (hlin : U*n ≤ A) :
    R*b^2 + T*A*(1+l) + U*n < p*b := by
  have h₁ : 18*P*(R*b^2) ≤ k^2 := by
    calc
      _ = (18*R)*P*b^2 := by ring
      _ ≤ P*P*b^2 := by gcongr
      _ = (P*b)^2 := by ring
      _ ≤ k^2 := by gcongr
  have h₂ : 24*P*(T*A*(1+l) + U*n) ≤ 2*k^2 := by
    have hL' : 0 ≤ L := by linarith
    calc
      _ ≤ 24*P*(T*A*(3*L) + L*A) := by
        have ha : 1+l ≤ 3*L := by linarith
        have hc : U*n ≤ L*A := le_trans hlin (le_mul_of_one_le_left hA hL)
        gcongr
      _ = 24*P*(3*T+1)*L*A := by ring
      _ ≤ D^2 * L * A := by gcongr
      _ ≤ 2*k^2 := hcap
  have h₃ : k^2 ≤ 6*P*(p*b) := by
    calc
      _ = k*k := sq k
      _ ≤ (3*p)*(2*P*b) := mul_le_mul hp hkb hk.le (le_trans hk.le hp)
      _ = 6*P*(p*b) := by ring
  apply lt_of_mul_lt_mul_left _ hP.le
  linarith only [h₁, h₂, h₃, sq_pos_of_pos hk]

/-- A sufficient condition on two fixed divisors P and D. -/
theorem budget_of_divisors (R T U P D : ℕ)
    (hP : 1 ≤ P) (hD : 1 ≤ D) (hR : 18*R ≤ P)
    (hT : 24*P*(3*T+1) ≤ D^2) :
    ∀ᶠ k : ℕ in atTop, Budget R T U k ⌊scale k / D⌋₊ := by
  filter_upwards [eventually_ge_atTop P, eventually_ge_atTop 2, floor_lower D (U+2) hD,
    log_large.eventually (eventually_ge_atTop (8*(P : ℝ)^2)),
    log_large.eventually (eventually_ge_atTop 1)] with k hpk hk hn hL hl
  let n := ⌊scale k / D⌋₊
  let b := k/P
  let A := n^2/k+1
  let p := k/2
  have hk' : 1 ≤ k := by omega
  have hnk : 2*k ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ U+2)) hn
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le hP).mpr (by simpa)
  have hbk : P*b ≤ k := Nat.mul_div_le _ _
  have hkb : k ≤ 2*P*b := by
    have h1 : k < k/P*P + P := Nat.lt_div_mul_add hP
    have h2 : P ≤ P*(k/P) := Nat.le_mul_of_pos_right _ hb
    rw [mul_comm (k/P) P] at h1
    rw [mul_assoc]
    dsimp [b]; omega
  have hp : k ≤ 3*p := by dsimp [p]; omega
  obtain ⟨hs, hlog⟩ := floor_upper D k n hD hk' hl rfl
  obtain ⟨hlin, hcap⟩ := cap_nat k n U hk' hn
  have hreal : (D : ℝ)^2 * Real.log k * A ≤ 2*(k : ℝ)^2 :=
    cap_real k n A D (Real.log k) (by exact_mod_cast (show 0 < k by omega))
      (by linarith) hs (by exact_mod_cast hcap)
  have hsmall : A ≤ b^2 := by
    have h := cap_square k A b P D (Real.log k) (by positivity) (by exact_mod_cast hkb)
      (by positivity) (by exact_mod_cast (show 0 < P by omega))
      (by exact_mod_cast hD) hL hreal
    exact_mod_cast h
  obtain ⟨w, B, hsum, hw, hB, hcount⟩ :=
    distribute k n b hk' hnk (Nat.div_le_self _ _)
  refine ⟨show 1 ≤ n by omega, b, A, w, B, hsum, hb, hsmall, hw, hB, ?_⟩
  rw [← Nat.cast_sum, hcount, Nat.cast_mul]
  apply compare_mass k n b p A R T U P D (Real.log k) (Real.log n)
  · exact_mod_cast (show 0 < k by omega)
  · positivity
  · positivity
  · exact_mod_cast (show 0 < P by omega)
  · positivity
  · exact_mod_cast hp
  · exact_mod_cast hbk
  · exact_mod_cast hkb
  · exact_mod_cast hR
  · exact_mod_cast hT
  · exact hl
  · exact hlog
  · exact hreal
  · exact_mod_cast hlin

theorem eventual_budget (R T U : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, Budget R T U k ⌊scale k / D⌋₊ := by
  let P := 18*R+1
  let D := 24*P*(3*T+1)
  have hd : 0 < D := by dsimp [D, P]; positivity
  refine ⟨D, hd, budget_of_divisors R T U P D (Nat.succ_pos _) hd (Nat.le_succ _) ?_⟩
  change D ≤ D^2
  rw [sq]
  exact Nat.le_mul_of_pos_right _ hd

theorem square_budget :
    ∀ᶠ k : ℕ in atTop, Budget 5000 12 0 k ⌊scale k / 10000⌋₊ := by
  simpa only [Nat.cast_ofNat] using budget_of_divisors 5000 12 0 100000 10000
    (by decide) (by decide) (by decide) (by decide)

end Rainbow
