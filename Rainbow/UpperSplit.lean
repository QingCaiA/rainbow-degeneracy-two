import Rainbow.UpperCuts
import Mathlib.Data.Nat.Find

/-! A colour with at least E credits is charged at most E if its balance
is at least 2E, and otherwise is charged as much as possible. This
maintains a gap between the small and the large balances. -/

namespace Rainbow.Cuts

noncomputable abbrev big (k r : ℕ) := k*r*r
noncomputable abbrev top (k r : ℕ) := 8*k*r

theorem splitSize {k r x e : ℕ} (hr : 64 ≤ r) (hk : r*r ≤ k)
    (hx : 16*k ≤ x) (hxn : x ≤ top k r) (he : big k r ≤ e) :
    ∃ t y : ℕ, x = y+t ∧ 0 < y ∧ 2 ≤ t ∧ t ≤ y ∧ t ≤ edges r ∧
      y*t ≤ e ∧ big k r ≤ 4*t*y ∧ (e-y*t < top k r ∨ big k r ≤ e-y*t) := by
  let E := big k r
  let L := if 2*E ≤ e then E else e
  let D := edges r
  have hE : E ≤ L ∧ L ≤ 2*E ∧ L ≤ e := by
    change E ≤ e at he
    unfold L
    split <;> omega
  have hr2 : 2 ≤ D := by
    unfold D
    nlinarith [twice r]
  have hd : D ≤ k := by unfold D; have := twice r; omega
  have hlarge : 4*x ≤ E := by
    unfold top at hxn
    unfold E big
    nlinarith [Nat.mul_le_mul_left (k*r) hr]
  have hcost : 2*E < D*(x-D) := by
    have h1 := Nat.mul_le_mul_left D (show 15*k ≤ x-D by omega)
    have h2 : 2*(r*r) < 15*D := by
      unfold D
      nlinarith [twice r]
    have h3 := Nat.mul_lt_mul_of_pos_left h2 (show 0<k by omega)
    unfold E big
    nlinarith only [h1,h3]
  let P := fun t => t*(x-t) ≤ L
  let t := Nat.findGreatest P D
  have ht : 2 ≤ t := Nat.le_findGreatest (P := P) hr2 (by unfold P; omega)
  have htL : t*(x-t) ≤ L := Nat.findGreatest_spec (P := P) hr2 (by unfold P; omega)
  have htD : t < D := by
    have : t ≤ D := Nat.findGreatest_le _
    by_contra! hh
    rw [le_antisymm this hh] at htL
    omega
  have hmax : L < (t+1)*(x-(t+1)) := Nat.lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self t) htD)
  let y := x-t
  change t*y ≤ L at htL
  have hxy : x = y+t := by unfold y; omega
  have hy : t ≤ y := by omega
  have hgap : L < t*y + y := by
    have h := Nat.mul_le_mul_left (t+1) (show x-(t+1) ≤ y by omega)
    rw [Nat.succ_mul t y] at h
    omega
  have htE : E ≤ 4*t*y := by
    have hh := Nat.mul_le_mul_right y ht
    nlinarith only [hh,hgap,hE.1]
  rw [mul_comm t y] at htL hgap
  refine ⟨t,y,hxy,by omega,ht,hy,htD.le,by omega,htE,?_⟩
  change e-y*t < top k r ∨ E ≤ e-y*t
  unfold L at htL hgap
  split at htL <;> split at hgap <;> omega

end Rainbow.Cuts
