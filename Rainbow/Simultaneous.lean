import Rainbow.Graph
import Rainbow.AnyBudget

/-! A single realizable vector forces a rainbow copy of each allowed pattern.
The vector is chosen before the target graph and before the colouring.
Different target graphs may use different embeddings. -/

namespace Rainbow
open Filter Finset

def Matches {k n : ℕ} (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ i, mass c univ {i} = 2*w i

theorem witness {R T U k n : ℕ} (hk : 1 ≤ k) (hb : Budget R T U k n) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
        ∃ B b A, Caps c univ B b A ∧
          2*((R : ℝ)*b^2 + T*A*(1+Real.log n) + U*n) < mass c univ B := by
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,large⟩ := hb
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨hs,hw⟩
  refine ⟨B,b,A,⟨hs,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
    fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩,?_⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  rw [hm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  exact mul_lt_mul_of_pos_left large (by norm_num)

/-- One bad order and one feasible budget for the four-cycle. -/
theorem square_witness : ∀ᶠ k : ℕ in atTop,
    let n := ⌊scale k / 10000⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → RingIn c univ ∅ 4 := by
  filter_upwards [eventually_ge_atTop 1, square_budget] with k hk hb
  obtain ⟨w,ws,ex,p⟩ := witness hk hb
  refine ⟨w,ws,ex,fun c h => ?_⟩
  obtain ⟨B,b,A,H,hm⟩ := p c h
  apply square H
  rw [card_univ,Fintype.card_fin]
  push_cast at hm
  linarith only [hm]

/-- One realizable distribution works even when the pattern is chosen
after seeing the colouring. The ambient label type can be arbitrary. -/
theorem simultaneous (h : ℕ) (hh : 3 ≤ h) :
    ∀ᶠ k : ℕ in atTop,
    let n := ⌊scale k / (10000 * (h:ℝ)^6)⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (W : Type*) (X : Finset W) (G : W → W → Prop) [DecidableRel G],
        X.card ≤ h → (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → Graph.Sparse G X →
        Graph.Copy c X G := by
  classical
  have norm : (↑(100*h^2*cutOff h : ℕ) : ℝ) = 10000 * (h:ℝ)^6 := by
    unfold cutOff
    push_cast
    ring
  filter_upwards [eventually_ge_atTop 1, family_budget h hh] with k hk hb
  rw [norm] at hb
  obtain ⟨w,ws,ex,q⟩ := witness hk hb
  refine ⟨w,ws,ex,fun c a => ?_⟩
  intro W X G _ size sym loop small
  obtain ⟨E,p,cover,_⟩ := Graph.orient sym loop small
  apply (Graph.copy_iff cover (Graph.oriented p) a.1).mpr
  obtain ⟨B,b,A,H,hm⟩ := q c a
  apply force H p hh size
  rw [card_univ,Fintype.card_fin]
  unfold bound
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast H.pos
  have h1 : (h:ℝ)*b ≤ h*b^2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hb1]
  push_cast at hm
  linarith only [hm, h1, sq_nonneg ((cutOff h : ℝ)*b)]

end Rainbow
