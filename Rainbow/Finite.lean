import Rainbow.Delete
import Rainbow.Embed

/-! Main finite inequalities. The mass counts both orientations. -/

set_option linter.unusedSectionVars false
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

/-- A graph with no rainbow square can have at most
5000 b² + 12 A (1 + log n) undirected edges in the designated colours. -/
theorem square_bound (H : Caps c S B b A) (bad : ¬ RingIn c S ∅ 4) :
    (mass c S B : ℝ) ≤ 10000*(b:ℝ)^2 + 24*A*(1+Real.log S.card) := by
  have u := harmonic H.sym S B (100*b) (12*A) (fun _ ht hn =>
    square_delete (H.sub ht Subset.rfl) (fun p => bad (p.mono ht)) hn)
  push_cast at u
  linarith only [u]

theorem square (H : Caps c S B b A)
    (hm : 10000*(b:ℝ)^2 + 24*A*(1+Real.log S.card) < mass c S B) : RingIn c S ∅ 4 :=
  Classical.byContradiction fun bad => (not_le_of_gt hm) (square_bound H bad)

/-- The restricted palette is held fixed during deletion.
The excluded colours may occur in the host, but not in the ring. -/
theorem cycle_bound {l : ℕ} (H : Caps c S B b A) (bad : ¬ RingIn c S F l)
    (hl : 3 ≤ l) (lh : l ≤ h) (hf : F.card ≤ h) (df : Disjoint B F) :
    (mass c S B : ℝ) ≤ bound h b A S.card := by
  have u := harmonic H.sym S B (cutOff h*b) (8*h^3*A) (fun _ ht hn =>
    cycle_delete (H.sub ht Subset.rfl) (fun p => bad (p.mono ht)) hl lh hf df hn)
  unfold bound
  push_cast at u
  linarith only [u]

lemma bound_mono {n m : ℕ} (e : n ≤ m) :
    bound h b A n ≤ bound h b A m := by
  have log : Real.log n ≤ Real.log m := by
    by_cases a : n = 0
    · by_cases z : m = 0
      · simp [a,z]
      simp only [a,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast e)
  unfold bound
  gcongr

theorem protected_ring (H : Caps c S B b A)
    (T : Finset V) (ht : T ⊆ S) (F : Finset C) (hf : F.card ≤ h)
    (l : ℕ) (hl : 3 ≤ l) (lh : l ≤ h)
    (hm : bound h b A S.card < (mass c T (B \ F) : ℝ)) : RingIn c T F l := by
  by_contra bad
  have u := cycle_bound (H.sub ht (show B \ F ⊆ B from sdiff_subset)) bad hl lh hf
    (by rw [disjoint_left]; exact fun _ a => (mem_sdiff.mp a).2)
  exact (not_le_of_gt hm) (u.trans (bound_mono (card_le_card ht)))

/-- A common sufficient condition for every pseudoforest on at most h vertices. -/
theorem force {W : Type*} [DecidableEq W] {X : Finset W} {E : Finset (W × W)}
    (H : Caps c S B b A) (p : Pseudoforest X E) (hh : 3 ≤ h) (hx : X.card ≤ h)
    (hm : bound h b A S.card + 40*(h:ℝ)^3*b^2 + 2*h*S.card + 2*h*b < mass c S B) :
    Copy c X E :=
  embed_pseudoforest p hh hx hm (peel H hh) (remove_loss H) (protected_ring H)

end Rainbow
