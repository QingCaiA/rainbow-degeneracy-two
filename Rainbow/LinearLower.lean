import Rainbow.Graph

/-!
# A linear lower bound for fixed targets

The order here is the general lower bound of Wu and Yan. We use a counting
argument on all vertex maps, allowing collisions. For any ordered quadruple
whose first index is fresh, expose all images except that of the first index.
At most one diagonal image and at most b other images give equal colours.
The same exclusions automatically enforce injectivity.
-/

namespace Rainbow.Graph
open Filter Finset

private theorem one_coordinate {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    (x : I) (P : (I → V) → Prop) [DecidablePred P] (q : ℕ)
    (bound : ∀ f : I → V, (univ.filter fun z => P (Function.update f x z)).card ≤ q) :
    (univ.filter P).card * Fintype.card V ≤ Fintype.card (I → V) * q := by
  classical
  let swap : (I → V) × V → (I → V) × V :=
    fun a => (Function.update a.1 x a.2, a.1 x)
  have invol : Function.Involutive swap := by
    rintro ⟨f,z⟩
    simp [swap]
  have eq : ((univ : Finset (I → V)).filter P ×ˢ (univ : Finset V)).card =
      ((univ ×ˢ univ).filter fun a : (I → V) × V =>
        P (Function.update a.1 x a.2)).card := by
    apply card_bijective swap invol.bijective
    rintro ⟨f,z⟩
    simp [swap]
  rw [card_product,card_univ] at eq
  rw [eq,card_filter,sum_product]
  calc
    _ ≤ ∑ _ : I → V, q := by
      apply sum_le_sum
      intro f _
      simpa only [card_filter] using bound f
    _ = _ := by simp

private theorem rainbow_map {I V C : Type*} [Fintype I] [Fintype V] [Nonempty V]
    [DecidableEq V] [DecidableEq C] (c : V → V → C)
    (sc : ∀ x y, c x y = c y x) (b : ℕ)
    (localBound : ∀ x i, (nbr c univ {i} x).card ≤ b)
    (big : Fintype.card I ^ 4 * (b+1) < Fintype.card V) :
    ∃ f : I → V, ∀ x y u v, x ≠ y → x ≠ u → x ≠ v →
      c (f x) (f y) ≠ c (f u) (f v) := by
  classical
  let bad (a : I × I × I × I) (f : I → V) :=
    a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2.1 ∧ a.1 ≠ a.2.2.2 ∧
      c (f a.1) (f a.2.1) = c (f a.2.2.1) (f a.2.2.2)
  let B (a : I × I × I × I) := univ.filter (bad a)
  have bound (a : I × I × I × I) : (B a).card * Fintype.card V ≤
      Fintype.card (I → V) * (b+1) := by
    obtain ⟨x,y,u,v⟩ := a
    apply one_coordinate x
    intro f
    let S := nbr c univ {c (f u) (f v)} (f y)
    apply le_trans _ (show (insert (f y) S).card ≤ b+1 from
      (card_insert_le _ _).trans (Nat.add_le_add_right (localBound _ _) 1))
    apply card_le_card
    intro z hz
    obtain ⟨_,xy,xu,xv,col⟩ := mem_filter.mp hz
    change x ≠ y at xy
    change x ≠ u at xu
    change x ≠ v at xv
    by_cases h : z = f y
    · exact mem_insert.mpr (.inl h)
    refine mem_insert_of_mem (mem_nbr.mpr ⟨mem_univ _,Ne.symm h,mem_singleton.mpr ?_⟩)
    rw [sc]
    simpa only [Function.update_self,Function.update_of_ne xy.symm,
      Function.update_of_ne xu.symm,Function.update_of_ne xv.symm] using col
  apply Classical.byContradiction
  intro no
  push_neg at no
  have sub : (univ : Finset (I → V)) ⊆ univ.biUnion B := by
    intro f _
    obtain ⟨x,y,u,v,xy,xu,xv,col⟩ := no f
    exact mem_biUnion.mpr ⟨(x,y,u,v),mem_univ _,mem_filter.mpr
      ⟨mem_univ _,xy,xu,xv,col⟩⟩
  have count := Nat.mul_le_mul_right (Fintype.card V)
    ((card_le_card sub).trans card_biUnion_le)
  rw [card_univ,sum_mul] at count
  have total := count.trans (sum_le_sum fun a _ => bound a)
  have eq : (∑ _ : I × I × I × I, Fintype.card (I → V) * (b+1)) =
      Fintype.card (I → V) * (Fintype.card I ^ 4 * (b+1)) := by
    simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_prod]
    ring
  rw [eq] at total
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left big Fintype.card_pos)) total

/-- A local monochromatic degree cap suffices to force any fixed loopless target. -/
theorem copy_of_degrees {W V C : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [DecidableEq C] (X : Finset W) (G : W → W → Prop) (loop : ∀ x, ¬ G x x)
    (c : V → V → C) (sc : ∀ x y, c x y = c y x) (b : ℕ)
    (localBound : ∀ x i, (nbr c univ {i} x).card ≤ b)
    (big : X.card ^ 4 * (b+1) < Fintype.card V) : Copy c X G := by
  classical
  obtain ⟨f,hf⟩ := rainbow_map (I := ↥X) c sc b localBound (by simpa)
  let g : W → V := fun x => if hx : x ∈ X then f ⟨x,hx⟩ else Classical.arbitrary V
  have good (x : W) (hx : x ∈ X) (y : W) (hy : y ∈ X) (u : W) (hu : u ∈ X)
      (v : W) (hv : v ∈ X) (xy : x ≠ y) (eq : c (g x) (g y) = c (g u) (g v)) :
      x = u ∨ x = v := by
    by_contra! ne
    apply hf ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨v,hv⟩
      (fun h => xy (congrArg Subtype.val h))
      (fun h => ne.1 (congrArg Subtype.val h))
      (fun h => ne.2 (congrArg Subtype.val h))
    simpa [g,hx,hy,hu,hv] using eq
  refine ⟨g,?_,?_⟩
  · intro x hx y hy e
    by_contra ne
    exact (good x hx y hy y hy y hy ne (by rw [e])).elim ne ne
  · intro x hx y hy edge u hu v hv _ eq
    have ne : x ≠ y := by rintro rfl; exact loop x edge
    have h₁ := good x hx y hy u hu v hv ne eq
    have h₂ := good y hy x hx u hu v hv ne.symm ((sc _ _).trans eq)
    rcases h₁ with h|h <;> rcases h₂ with j|j
    · exact (ne (h.trans j.symm)).elim
    · exact .inl ⟨h,j⟩
    · exact .inr ⟨h,j⟩
    · exact (ne (h.trans j.symm)).elim

private theorem balanced (k M : ℕ) (hk : 0 < k) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = M ∧ ∀ i, w i ≤ M/k+1 := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
    (n := M%k) (by simpa using (Nat.mod_lt M hk).le)
  refine ⟨fun i => M/k + if i ∈ S then 1 else 0,?_,fun i => ?_⟩
  · rw [sum_add_distrib,sum_ite_mem]
    simpa [hs] using Nat.div_add_mod M k
  · dsimp only
    split <;> omega

/-- The published linear lower order, phrased for every candidate eventual
threshold, so it also applies when no finite threshold exists. -/
theorem linear_lower {W : Type*} (X : Finset W) (G : W → W → Prop)
    (loop : ∀ x, ¬ G x x) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Universal X G k N → k ≤ D*N := by
  let D := 4*(X.card^4+1)
  have hD : 0 < D := by dsimp [D]; omega
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (D*D)] with k hk
  let n := k/D
  have dn : D ≤ n := (Nat.le_div_iff_mul_le hD).mpr hk
  have hn : 0 < n := hD.trans_le dn
  have hk' : 0 < k := lt_of_lt_of_le (Nat.mul_pos hD hD) hk
  have kn : n*D ≤ k := by rw [mul_comm]; exact Nat.mul_div_le _ _
  let M := n.choose 2
  have prod : D*(M/k) ≤ n := by
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (n*D)*(M/k) := by ring
      _ ≤ k*(M/k) := Nat.mul_le_mul_right _ kn
      _ ≤ M := Nat.mul_div_le _ _
      _ ≤ n*(n-1) := by rw [show M = n*(n-1)/2 from Nat.choose_two_right n]; exact Nat.div_le_self _ _
      _ ≤ n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have size : X.card^4 * (M/k+1+1) < n := by
    have eq : 4*(X.card^4 * (M/k+1+1)) ≤ D*(M/k)+2*D := by
      calc
        _ = (4*X.card^4)*(M/k+1+1) := by ring
        _ ≤ D*(M/k+1+1) := Nat.mul_le_mul_right _ (by dsimp [D]; omega)
        _ = _ := by ring
    omega
  obtain ⟨w,sw,cap⟩ := balanced k M hk'
  intro N h
  apply le_of_not_gt
  intro bad
  have le : N ≤ n := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact bad.le)
  obtain ⟨c,sc,counts,free⟩ := h n le w sw
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply free
  apply copy_of_degrees X G loop c sc (M/k+1) _ (by simpa using size)
  intro x i
  apply degree_bound sc (mem_univ _)
  rw [counts]
  exact Nat.mul_le_mul_left _ (cap i)

end Rainbow.Graph
