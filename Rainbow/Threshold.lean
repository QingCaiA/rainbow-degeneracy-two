import Rainbow.Finite
import Rainbow.Upper
import Rainbow.Budget
import Rainbow.Realize
import Rainbow.EmbedRings

/-!
# Eventual thresholds for prescribed colour counts

The lower bound rules out the required universal property by exhibiting a
single bad order for each sufficiently large number of colours. The upper
bound constructs a colouring for every order from the displayed cutoff on.
-/

open Filter Finset
namespace Rainbow
variable {W : Type*} {X : Finset W} {E : Finset (W × W)}

/-- Every distribution, allowing unused colours, at every order from N onward.
Counts inside `mass` are oriented, so an edge contributes two. -/
def Universal (X : Finset W) (E : Finset (W × W)) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ¬ Copy c X E

/-- Transfer a host cycle to an arbitrary injective labelling of the source. -/
theorem RingIn.copy [DecidableEq W] {V C : Type*} {c : V → V → C}
    {S : Finset V} {F : Finset C} {l : ℕ}
    (cy : RingIn c S F l) (hl : 3 ≤ l) (a : ℕ → W)
    (cl : a l = a 0) (inj : Set.InjOn a ↑(range l)) :
    Copy c ((range l).image a) (ringEdges l a) := by
  obtain ⟨v,vc,vi,ei,_⟩ := cy
  let f := fun x => v (Function.invFunOn a ↑(range l) x)
  have read (i : ℕ) (hi : i < l) : f (a i) = v i :=
    congrArg v (inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have next (i : ℕ) (hi : i < l) : f (a (i+1)) = v (i+1) := by
    by_cases hz : i+1 = l
    · rw [hz,cl,vc,read 0 (by omega)]
    · exact read _ (by omega)
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [read i (mem_range.mp hi), read j (mem_range.mp hj)] at he
    exact congrArg a (vi hi hj he)
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    change c (f (a i)) (f (a (i+1))) = c (f (a j)) (f (a (j+1))) at he
    rw [read i (mem_range.mp hi), next i (mem_range.mp hi),
      read j (mem_range.mp hj), next j (mem_range.mp hj)] at he
    rw [ei hi hj he]

private theorem obstruction {k n N R T U : ℕ} (hb : Budget R T U k n)
    (hit : ∀ (c : Fin n → Fin n → Fin k) (B : Finset (Fin k)) (b A : ℕ),
      Caps c univ B b A →
      2*((R : ℝ)*b^2 + T*A*(1+Real.log n) + U*n) < mass c univ B → Copy c X E)
    (hu : Universal X E k N) : n < N := by
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,large⟩ := hb
  by_contra! hn
  obtain ⟨c,hs,hw,hfree⟩ := hu n hn w ws
  have H : Caps c univ B b A :=
    ⟨hs,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  apply hfree
  apply hit c B b A H
  rw [hm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  exact mul_lt_mul_of_pos_left large (by norm_num)

theorem family_budget (h : ℕ) (hh : 3 ≤ h) :
    ∀ᶠ k : ℕ in atTop, Budget ((cutOff h)^2 + 20*h^3 + h) (8*h^3) h k
      ⌊scale k / (↑(100*h^2*cutOff h : ℕ):ℝ)⌋₊ := by
  have hh' : 1 ≤ h := by omega
  have hc : 0 < cutOff h := by unfold cutOff; positivity
  have hr : 18*((cutOff h)^2 + 20*h^3 + h) ≤ 20*(cutOff h)^2 := by
    unfold cutOff
    have h1 : h ≤ h^8 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hh' (by decide : 1 ≤ 8))
    have h2 : h^3 ≤ h^8 := pow_le_pow_right₀ hh' (by decide)
    linarith only [h1,h2,Nat.zero_le (h^8)]
  have ht : 24*(20*(cutOff h)^2)*(3*(8*h^3)+1) ≤ (100*h^2*cutOff h)^2 := by
    have he : 480*(24*h^3+1) ≤ 10000*h^4 := by
      linarith only [Nat.mul_le_mul_right (h^3) hh, show 1 ≤ h^3 from one_le_pow₀ hh']
    linarith only [Nat.mul_le_mul_right ((cutOff h)^2) he]
  have hp : 0 < 20*(cutOff h)^2 := by positivity
  have hd : 0 < 100*h^2*cutOff h := by positivity
  exact budget_of_divisors _ _ h _ _ hp hd hr ht

/-- A uniform choice of the divisor when the number of vertices is bounded. -/
theorem pseudoforest_divisor [DecidableEq W] (p : Pseudoforest X E)
    (h : ℕ) (hh : 3 ≤ h) (hx : X.card ≤ h) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Universal X E k N →
      ⌊scale k / (↑(100*h^2*cutOff h : ℕ):ℝ)⌋₊ < N := by
  have hb := family_budget h hh
  set D := 100*h^2*cutOff h
  filter_upwards [hb] with k hk
  intro N hu
  apply obstruction hk _ hu
  intro c B b A H hm
  apply force H p hh hx
  rw [card_univ,Fintype.card_fin]
  unfold bound
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast H.pos
  have h1 : (h:ℝ)*b ≤ h*b^2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hb1]
  push_cast at hm
  linarith only [hm, h1, sq_nonneg ((cutOff h : ℝ)*b)]

/-- A single obstruction order for each sufficiently large k.
The fixed pseudoforest need not contain a cycle for this direction. -/
theorem pseudoforest_lower [DecidableEq W] (p : Pseudoforest X E) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Universal X E k N →
      ⌊scale k / D⌋₊ < N := by
  let h := max 3 X.card
  have h0 : 0 < h := lt_of_lt_of_le (by decide : 0 < 3) (le_max_left ..)
  exact ⟨100*h^2*cutOff h, by unfold cutOff; positivity,
    pseudoforest_divisor p h (le_max_left ..) (le_max_right ..)⟩

/-- The explicit divisor 10000 for every labelling of C₄. -/
theorem square_lower [DecidableEq W] (a : ℕ → W) (cl : a 4 = a 0)
    (inj : Set.InjOn a ↑(range 4)) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Universal ((range 4).image a) (ringEdges 4 a) k N →
      ⌊scale k / 10000⌋₊ < N := by
  filter_upwards [square_budget] with k hk
  intro N hu
  apply obstruction hk _ hu
  intro c B b A H hm
  refine (square H ?_).copy (by decide) a cl inj
  rw [card_univ,Fintype.card_fin]
  push_cast at hm
  linarith only [hm]

/-- A graph with a cycle is avoided by avoiding all rainbow cycles.
No pseudoforest hypothesis is used in the upper bound. -/
theorem cyclic_upper (cy : Cyclic X E) :
    ∀ᶠ k : ℕ in atTop, Universal X E k ⌈800 * scale k⌉₊ := by
  filter_upwards [upper, eventually_ge_atTop 1] with k hu hk
  intro n hn w hw
  have hn' : 800 * scale k ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨c,hs,he,hc⟩ := realize hk (hu n hn' w hw)
  refine ⟨c,hs,he,fun copy => ?_⟩
  obtain ⟨l,hl,ring⟩ := cyclic_copy_ring cy copy (S := univ) mem_univ
  exact hc l hl ring

private theorem combine {D : ℕ} (cy : Cyclic X E)
    (lower : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Universal X E k N → ⌊scale k / D⌋₊ < N) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Universal X E k n} N ∧
      scale k / D < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  filter_upwards [cyclic_upper cy,lower,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have hex : ∃ m, Universal X E k m := ⟨_,hu⟩
  refine ⟨Nat.find hex,Nat.isLeast_find hex,?_,?_⟩
  · have hn := hl (Nat.find hex) (Nat.find_spec hex)
    exact (Nat.floor_lt (by positivity)).mp hn
  · have hn : (Nat.find hex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' hex hu)
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
    linarith only [hn,h,hs]

/-- The least eventual threshold has the stated two-sided order for
each fixed cyclic pseudoforest, including disconnected ones. -/
theorem pseudoforest_threshold [DecidableEq W] (p : Pseudoforest X E) (cy : Cyclic X E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Universal X E k n} N ∧
      c*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k := by
  obtain ⟨D,hd,lower⟩ := pseudoforest_lower p
  refine ⟨1/(D:ℝ),by positivity,?_⟩
  filter_upwards [combine cy lower] with k hk
  obtain ⟨N,hleast,hl,hu⟩ := hk
  refine ⟨N,hleast,?_,hu⟩
  rw [one_div, inv_mul_eq_div]
  exact hl.le

/-- Every fixed simple cycle of length at least three. -/
theorem cycle_threshold [DecidableEq W] {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
    (cl : a l = a 0) (inj : Set.InjOn a ↑(range l)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal ((range l).image a) (ringEdges l a) k n} N ∧
      c*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k :=
  pseudoforest_threshold (one_ring hl a cl inj).1 (one_ring hl a cl inj).2

/-- A quantitative result for C₄ with the same cutoff convention. -/
theorem square_threshold [DecidableEq W] (a : ℕ → W)
    (cl : a 4 = a 0) (inj : Set.InjOn a ↑(range 4)) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal ((range 4).image a) (ringEdges 4 a) k n} N ∧
      scale k / 10000 < N ∧ (N:ℝ) ≤ 801*scale k := by
  have h := square_lower a cl inj
  have hl : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      Universal ((range 4).image a) (ringEdges 4 a) k N → ⌊scale k / (↑(10000:ℕ):ℝ)⌋₊ < N := by
    simpa only [Nat.cast_ofNat] using h
  simpa only [Nat.cast_ofNat] using
    combine (one_ring (by decide : 3 ≤ 4) a cl inj).2 hl

end Rainbow
