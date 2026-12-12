import Rainbow.UpperPlan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic of monochromatic cuts. A pool only records a predicate on its
budget, so the order in which its constituent cliques will be filled is free. -/

namespace Rainbow.Cuts
open Finset
variable {k : ℕ}
abbrev Money (k : ℕ) := Fin k → ℕ
abbrev Pool (k : ℕ) := Money k → Prop
noncomputable abbrev edges (n : ℕ) := n.choose 2

def add (n : ℕ) (P : Pool k) (e : Money k) : Prop :=
  ∃ f g, Plan n f ∧ P g ∧ ∀ i, e i = f i + g i

noncomputable def many (m n : ℕ) (P : Pool k) : Pool k :=
  Nat.rec (motive := fun _ => Pool k) P (fun _ Q => add n Q) m

def emptyPool : Pool k := fun e => e = 0
def ready (P : Pool k) (C : ℕ) : Prop := ∀ e, (∑ i, e i) = C → P e

noncomputable def spend (e : Money k) (i : Fin k) (d : ℕ) : Money k :=
  fun j => e j - if j = i then d else 0

theorem refund {e : Money k} {i d} (h : d ≤ e i) (j : Fin k) :
    spend e i d j + (if j = i then d else 0) = e j := by
  unfold spend
  split
  · subst j
    exact Nat.sub_add_cancel h
  · simp

theorem spent {e : Money k} {i d} (h : d ≤ e i) :
    (∑ j, spend e i d j) + d = ∑ j, e j := by
  conv_rhs => arg 2; ext j; rw [← refund h j]
  simp [sum_add_distrib,Finset.sum_ite_eq']

theorem afford {e : Money k} {d : ℕ} (h : k*d < ∑ i, e i) :
    ∃ i, d+1 ≤ e i := by
  by_contra! hh
  have hle : (∑ i, e i) ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => by have := hh i; omega
  simp at hle
  omega

theorem splitCut {e : Money k} {P : Pool k} {i a b} (h : a*b ≤ e i)
    (p : add a (add b P) (spend e i (a*b))) : add (a+b) P e := by
  obtain ⟨f,g,hf,⟨u,v,hu,hv,hh⟩,he⟩ := p
  refine ⟨_,v,Plan.join i hf hu,hv,fun j => ?_⟩
  have := refund h j
  rw [he,hh] at this
  omega

theorem star {e : Money k} {P : Pool k} {i a} (h : a ≤ e i)
    (p : add a P (spend e i a)) : add (a+1) P e := by
  obtain ⟨f,g,hf,hg,he⟩ := p
  refine ⟨_,g,Plan.join i hf (.single (show 1 ≤ 1 by decide)),hg,fun j => ?_⟩
  have := refund h j
  rw [he] at this
  simp only [Pi.zero_apply,add_zero,mul_one]
  omega

theorem pull {a b : ℕ} {P : Pool k} {e : Money k}
    (p : add a (add b P) e) : add b (add a P) e := by
  obtain ⟨f,g,hf,⟨u,v,hu,hv,hh⟩,he⟩ := p
  exact ⟨u,fun j => f j + v j,hu,⟨f,v,hf,hv,fun _ => rfl⟩,
    fun j => by rw [he,hh]; dsimp; omega⟩

theorem pullMany {m a b : ℕ} {P : Pool k} {e : Money k}
    (p : many m a (add b P) e) : add b (many m a P) e := by
  induction m generalizing e with
  | zero => exact p
  | succ m ih =>
    obtain ⟨f,g,hf,hg,he⟩ := p
    exact pull ⟨f,g,hf,ih hg,he⟩

theorem base {P : Pool k} {e : Money k} {a} (ha : a ≤ 1) (p : P e) : add a P e :=
  ⟨0,e,.single ha,p,fun _ => (zero_add _).symm⟩

theorem emptyReady : ready (emptyPool (k := k)) 0 := by
  intro e he
  exact funext fun i => Nat.eq_zero_of_le_zero (he ▸ single_le_sum (f := e) (fun i _ => Nat.zero_le _) (mem_univ i))

theorem manyZero (m : ℕ) : ready (many m 0 (emptyPool (k := k))) 0 := by
  induction m with
  | zero => exact emptyReady
  | succ m ih => exact fun e he => base (by decide) (ih e he)

theorem manyOne (m : ℕ) : ready (many m 1 (emptyPool (k := k))) 0 := by
  induction m with
  | zero => exact emptyReady
  | succ m ih => exact fun e he => base (by decide) (ih e he)

theorem stepEdges (n : ℕ) : edges (n+1) = edges n + n := by
  simp [edges,Nat.choose_succ_succ,add_comm]

theorem twice (n : ℕ) : 2*edges n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stepEdges]; nlinarith

theorem cross (a b : ℕ) : edges (a+b) = edges a + edges b + a*b := by
  nlinarith [twice (a+b),twice a,twice b]

theorem least (n : ℕ) : n ≤ edges n + 1 := by
  cases n with
  | zero => omega
  | succ n => rw [stepEdges]; omega

theorem clusters (k n : ℕ) : ready (many k n (emptyPool (k := k))) (k * edges n) := by
  induction n with
  | zero =>
    have h : edges 0 = 0 := rfl
    rw [h,mul_zero]
    exact manyZero k
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      have h : edges 1 = 0 := rfl
      rw [h,mul_zero]
      exact manyOne k
    suffices ∀ m s : ℕ, m+s=k →
        ready (many m (n+1) (many s n (emptyPool (k := k)))) (k*edges n + m*n) from by
      rw [stepEdges,mul_add]
      exact this k 0 (by omega)
    intro m
    induction m with
    | zero =>
      intro s hs
      have : s = k := by omega
      subst s
      simpa [many] using ih
    | succ m hm =>
      intro s hs e he
      · have hk := Nat.mul_le_mul_left k (least n)
        have hmn : 0 < (m+1)*n := Nat.mul_pos (by omega) (by omega)
        obtain ⟨i,hi⟩ := afford (e := e) (d := n-1) (by
          have := Nat.mul_sub_left_distrib k n 1
          rw [mul_add,mul_one] at hk
          rw [mul_one] at this
          omega)
        have hp := hm s.succ (by omega) (spend e i n) (by
          have := spent (e := e) (i := i) (d := n) (by omega)
          rw [Nat.succ_mul] at he
          omega)
        exact star (by omega) (pullMany (b := n) hp)

/-- A reserve of k², or k times the order of the clique being processed,
suffices for successive single-vertex cuts. -/
theorem stars {P : Pool k} {C n : ℕ} (hp : ready P C) (hc : k*k ≤ C ∨ k*n ≤ C) :
    ready (add n P) (edges n + C) := by
  induction n with
  | zero =>
    intro e he
    exact base (by decide) (hp e (by simpa [edges] using he))
  | succ n ih =>
    have hc' : k*k ≤ C ∨ k*n ≤ C := by
      rw [Nat.mul_succ] at hc
      omega
    intro e he
    rw [stepEdges] at he
    by_cases hz : n = 0
    · subst n
      exact base (by decide) (hp e (by simpa [edges] using he))
    have hn : k*n < ∑ i, e i := by
      rcases hc with h|h
      · have hsq : 2*k*n ≤ k*k + n*n := by
          have h : (2:ℤ)*k*n ≤ (k:ℤ)*k + (n:ℤ)*n := by
            nlinarith [sq_nonneg ((k:ℤ)-n)]
          exact_mod_cast h
        nlinarith [twice n, show 0<n by omega]
      · rw [Nat.mul_succ] at h
        omega
    obtain ⟨i,hi⟩ := afford hn
    apply star (i := i) (by omega)
    apply ih hc'
    have := spent (e := e) (i := i) (d := n) (by omega)
    omega

end Rainbow.Cuts
