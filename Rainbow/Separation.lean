import Rainbow.Obstruction

/-! Two connected 2-trees with asymptotically separated thresholds. -/

namespace Rainbow.Graph
open Finset Filter

/-- A labelling in construction order. Start with the edge 0-1, then
each vertex has precisely two earlier neighbours, adjacent to each other. -/
def TwoTreeOrder {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] : Prop :=
  2 ≤ n ∧ (∀ x y, G x y → G y x) ∧ (∀ x, ¬ G x x) ∧
  (∀ x y, x.val = 0 → y.val = 1 → G x y) ∧
  ∀ x : Fin n, 2 ≤ x.val →
    (univ.filter fun y => y < x ∧ G x y).card = 2 ∧
    ∀ u v, u < x → v < x → G x u → G x v → u ≠ v → G u v

def Triangle (x y : Fin 3) : Prop := x ≠ y

noncomputable instance triangleDec : DecidableRel Triangle := fun x y => by unfold Triangle; infer_instance

theorem triangle_order : TwoTreeOrder Triangle := by
  refine ⟨by decide,fun _ _ h => Ne.symm h,fun _ h => h rfl,?_,?_⟩
  · intro x y hx hy e
    subst y
    omega
  intro x hx
  refine ⟨?_,fun _ _ _ _ _ _ h => h⟩
  revert x
  unfold Triangle
  decide

set_option maxHeartbeats 800000 in
theorem nine_order : TwoTreeOrder Nine := by
  refine ⟨by decide,nine_sym,nine_loop,?_,?_⟩
  · unfold Nine
    decide
  have deg : ∀ x : Fin 9, 2 ≤ x.val → (univ.filter fun y => y < x ∧ Nine x y).card = 2 := by
    decide
  have edge : ∀ x u v : Fin 9, u < x ∧ v < x ∧ Nine x u ∧ Nine x v ∧ u ≠ v → Nine u v := by
    unfold Nine
    decide
  exact fun x hx => ⟨deg x hx,fun u v a b c d e => edge x u v ⟨a,b,c,d,e⟩⟩

theorem triangle_connected : Connected Triangle univ := by
  refine ⟨univ_nonempty,?_⟩
  rintro T sub ⟨y,hy⟩
  obtain ⟨x,hx,fresh⟩ := exists_of_ssubset sub
  exact ⟨x,hx,fresh,y,hy,fun eq => fresh (eq.symm ▸ hy)⟩

theorem triangle_degeneracy : DegeneracyTwo Triangle univ := by
  have degree : ∀ x, (univ.filter (Triangle x)).card = 2 := by decide
  constructor
  · rintro T _ ⟨x,hx⟩
    exact ⟨x,hx,(card_le_card (filter_subset_filter (Triangle x) (subset_univ T))).trans_eq
      (degree x)⟩
  · exact ⟨univ,Subset.rfl,univ_nonempty,fun x _ => (degree x).ge⟩

/-- The old triangle order, specialized from the earlier library. -/
theorem triangle_threshold :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal univ Triangle k n} N ∧ d*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k :=
  unicyclic_threshold (fun _ _ h => Ne.symm h) (fun _ h => h rfl)
    triangle_connected (by decide)

theorem cutoff_le (k : ℕ) : cutoff k ≤ 2*k := by
  have root : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_iff.mpr (by norm_num))
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_mul_of_nonneg_right root (by positivity)

-- Same growth calculation as in the private lemmas of Rainbow.Budget.
private theorem scale_dominates (c : ℝ) : ∀ᶠ k : ℕ in atTop, c*k ≤ scale k := by
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => (k : ℝ) / Real.log k) atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 1).comp logs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply, pow_one, Real.exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [ratio.eventually (eventually_ge_atTop (c^2))] with k hk
  apply Real.le_sqrt_of_sq_le
  calc
    _ = c^2*(k : ℝ)^2 := mul_pow _ _ _
    _ ≤ ((k : ℝ) / Real.log k)*(k : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ = (k : ℝ)^3 / Real.log k := by ring

/-- The least triangle threshold eventually exceeds every fixed multiple
of the least threshold for Nine. The order of the quantifiers matters. -/
theorem separation (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ a b : ℕ,
      IsLeast {n | Universal univ Triangle k n} a ∧
      IsLeast {n | Universal univ Nine k n} b ∧ 0 < b ∧ M*b < (a:ℝ) := by
  obtain ⟨d,hd,tri⟩ := triangle_threshold
  obtain ⟨D,_,nine⟩ := nine_threshold
  filter_upwards [tri,nine,scale_dominates ((2*M+1)/d),eventually_gt_atTop 0]
    with k t r large hk
  obtain ⟨a,ha,lo,_⟩ := t
  obtain ⟨b,hb,hkD,up⟩ := r
  have bpos : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hkD; omega
  have bmax : (b:ℝ) ≤ 2*k := by exact_mod_cast up.trans (cutoff_le k)
  have s := mul_le_mul_of_nonneg_left large hd.le
  rw [← mul_assoc,mul_div_cancel₀ _ hd.ne'] at s
  refine ⟨a,b,ha,hb,bpos,?_⟩
  linarith only [s,lo,mul_le_mul_of_nonneg_left bmax hM,show 0 < (k:ℝ) from Nat.cast_pos.mpr hk]

/-- Containment here is as a subgraph. No restriction on additional edges. -/
def ContainsNine {W : Type*} (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ p : Fin 9 → W, Function.Injective p ∧ (∀ i, p i ∈ X) ∧
    ∀ i j, Nine i j → G (p i) (p j)

theorem containing_threshold {W : Type*} {X : Finset W} {G : W → W → Prop}
    (loop : ∀ x, ¬ G x x) (inc : ContainsNine X G) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ k ≤ D*N ∧ N ≤ cutoff k := by
  classical
  obtain ⟨p,inj,mem,sub⟩ := inc
  obtain ⟨D,pos,lower⟩ := linear_lower X G loop
  refine ⟨D,pos,?_⟩
  filter_upwards [lower,eventually_ge_atTop 1] with k lo hk
  have top : Universal X G k (cutoff k) := by
    intro n hn w hw
    obtain ⟨c,sym,cost,free⟩ := nonsplit_upper nine_obstruction hk n hn w hw
    refine ⟨c,sym,cost,?_⟩
    rintro ⟨f,fi,colors⟩
    apply free
    refine ⟨f ∘ p,fun i _ j _ eq => inj (fi (mem i) (mem j) eq),?_⟩
    intro x _ y _ xy u _ v _ uv eq
    rcases colors _ (mem x) _ (mem y) (sub _ _ xy) _ (mem u) _ (mem v)
      (sub _ _ uv) eq with h|h
    · exact Or.inl ⟨inj h.1,inj h.2⟩
    · exact Or.inr ⟨inj h.1,inj h.2⟩
  have ex : ∃ n, Universal X G k n := ⟨_,top⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,lo _ (Nat.find_spec ex),Nat.find_min' ex top⟩

end Rainbow.Graph
