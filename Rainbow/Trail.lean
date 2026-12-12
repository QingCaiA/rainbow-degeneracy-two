import Rainbow.Basic

set_option linter.unusedSectionVars false
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

noncomputable def verts (f : ℕ → V) (m : ℕ) := (range (m+1)).image f

noncomputable def links (c : V → V → C) (f : ℕ → V) (m : ℕ) :=
  (range m).image fun i => c (f i) (f (i+1))

structure Trail (c : V → V → C) (S : Finset V) (F : Finset C)
    (f : ℕ → V) (m : ℕ) : Prop where
  inj : Set.InjOn f ↑(range (m+1))
  diff : Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range m)
  sub : ∀ i ≤ m, f i ∈ S
  ok : ∀ i < m, c (f i) (f (i+1)) ∉ F

variable {f : ℕ → V} {m : ℕ} {x : V}

lemma mem_vert (f : ℕ → V) {i m : ℕ} (h : i ≤ m) : f i ∈ verts f m :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

lemma mem_link (c : V → V → C) (f : ℕ → V) {i m : ℕ} (h : i < m) :
    c (f i) (f (i+1)) ∈ links c f m := mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

lemma verts_le (f : ℕ → V) (m : ℕ) : (verts f m).card ≤ m+1 :=
  card_image_le.trans_eq (card_range _)

lemma links_le (c : V → V → C) (f : ℕ → V) (m : ℕ) : (links c f m).card ≤ m :=
  card_image_le.trans_eq (card_range _)

lemma Trail.start (c : V → V → C) (F : Finset C) (hx : x ∈ S) :
    Trail c S F (fun _ => x) 0 where
  inj := by simp
  diff := by simp
  sub := by intros; exact hx
  ok := by simp

noncomputable def snoc (f : ℕ → V) (m : ℕ) (x : V) (i : ℕ) := if i ≤ m then f i else x

@[simp] lemma snoc_old (f : ℕ → V) (x : V) {i m : ℕ} (hi : i ≤ m) :
    snoc f m x i = f i := if_pos hi
@[simp] lemma snoc_last (f : ℕ → V) (m : ℕ) (x : V) :
    snoc f m x (m+1) = x := if_neg (by omega)

lemma add_inj {W : Type*} {a g : ℕ → W} {n : ℕ}
    (i : Set.InjOn a ↑(range n)) (e : ∀ j < n, g j = a j)
    (d : ∀ j < n, a j ≠ g n) : Set.InjOn g ↑(range (n+1)) := by
  intro j hj k hk he
  simp only [mem_coe,mem_range] at hj hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|rfl
  · rw [e _ hj, e _ hk] at he
    exact i (mem_range.mpr hj) (mem_range.mpr hk) he
  · exact (d _ hj ((e _ hj).symm.trans he)).elim
  · exact (d _ hk ((e _ hk).symm.trans he.symm)).elim
  · rfl

lemma Trail.diff_snoc (P : Trail c S F f m) (d : c (f m) x ∉ links c f m) :
    Set.InjOn (fun i => c (snoc f m x i) (snoc f m x (i+1))) ↑(range (m+1)) := by
  apply add_inj P.diff
  · intro j hj
    simp only [snoc_old f x (Nat.le_of_lt hj),snoc_old f x (Nat.succ_le_of_lt hj)]
  · intro j hj
    simp only [snoc_last,snoc_old f x (le_refl m)]
    exact fun he => d (he ▸ mem_link c f hj)

lemma Trail.step (P : Trail c S F f m) (hx : x ∈ S) (hv : x ∉ verts f m)
    (hc : c (f m) x ∉ F) (d : c (f m) x ∉ links c f m) :
    Trail c S F (snoc f m x) (m+1) where
  inj := by
    apply add_inj P.inj
    · intro j hj; exact snoc_old _ _ (by omega)
    · intro j hj; rw [snoc_last]; exact fun e => hv (e ▸ mem_vert f (show j ≤ m by omega))
  diff := P.diff_snoc d
  sub := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · rw [snoc_old _ _ (Nat.le_of_lt_succ hj)]; exact P.sub _ (by omega)
    · rwa [snoc_last]
  ok := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · rw [snoc_old _ _ (Nat.le_of_lt hj),snoc_old _ _ (Nat.succ_le_of_lt hj)]; exact P.ok j hj
    · rwa [snoc_last,snoc_old _ _ (le_refl _)]

lemma Trail.close (P : Trail c S F f m) (hc : c (f m) (f 0) ∉ F)
    (d : c (f m) (f 0) ∉ links c f m) : RingIn c S F (m+1) := by
  refine ⟨snoc f m (f 0), by rw [snoc_last,snoc_old _ _ (Nat.zero_le m)], ?_, P.diff_snoc d, ?_⟩
  · intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi),snoc_old _ _ (Nat.le_of_lt_succ hj)] at e
    exact P.inj (mem_range.mpr hi) (mem_range.mpr hj) e
  · intro i hi
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi)]
    refine ⟨P.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [snoc_old _ _ (Nat.succ_le_of_lt hi)]; exact P.ok i hi
    · rwa [snoc_last]

lemma verts_snoc (f : ℕ → V) (m : ℕ) (x : V) :
    verts (snoc f m x) (m+1) = insert x (verts f m) := by
  unfold verts
  rw [range_add_one, image_insert,snoc_last]
  congr 1
  exact image_congr (fun i hi => snoc_old _ _ (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma links_snoc (c : V → V → C) (f : ℕ → V) (m : ℕ) (x : V) :
    links c (snoc f m x) (m+1) = insert (c (f m) x) (links c f m) := by
  unfold links
  rw [range_add_one, image_insert,snoc_last,snoc_old _ _ (le_refl m)]
  congr 1
  apply image_congr
  intro i hi
  simp only [snoc_old f x (Nat.le_of_lt (mem_range.mp hi)),snoc_old f x (Nat.succ_le_of_lt (mem_range.mp hi))]

lemma Trail.clean (P : Trail c S F f m) : Disjoint (links c f m) F := by
  rw [disjoint_left]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact P.ok j (mem_range.mp hj)

lemma RingIn.mono {l : ℕ} (P : RingIn c T F l) (ht : T ⊆ S) : RingIn c S F l := by
  obtain ⟨g,a,e,d,p⟩ := P
  exact ⟨g,a,e,d,fun i hi => ⟨ht (p i hi).1,(p i hi).2⟩⟩

end Rainbow
