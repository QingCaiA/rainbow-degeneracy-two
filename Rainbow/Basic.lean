import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

noncomputable def pairs (c : V → V → C) (S : Finset V) (B : Finset C) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ B

noncomputable def mass (c : V → V → C) (S : Finset V) (B : Finset C) :=
  (pairs c S B).card

noncomputable def nbr (c : V → V → C) (S : Finset V) (B : Finset C) (x : V) :=
  S.filter fun y => x ≠ y ∧ c x y ∈ B

noncomputable def palette (c : V → V → C) (S : Finset V) (x : V) :=
  (S.erase x).image (c x)

structure Caps (c : V → V → C) (S : Finset V) (B : Finset C) (b A : ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  pos : 1 ≤ b
  sq : A ≤ b^2
  all : ∀ i, mass c S {i} ≤ 2*A
  small : ∀ i ∈ B, mass c S {i} ≤ 2*b

def RingIn (c : V → V → C) (S : Finset V) (F : Finset C) (l : ℕ) : Prop :=
  ∃ f : ℕ → V, f l = f 0 ∧ Set.InjOn f ↑(range l) ∧
    Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range l) ∧
    ∀ i < l, f i ∈ S ∧ c (f i) (f (i+1)) ∉ F

noncomputable def core (c : V → V → C) (S : Finset V) (F : Finset C) (q : ℕ) :=
  S.filter fun x => q < (palette c S x \ F).card

noncomputable def cutOff (h : ℕ) := 100*h^4

noncomputable def bound (h b A n : ℕ) : ℝ :=
  ((cutOff h : ℝ) * b)^2 + 16 * (h:ℝ)^3 * A * (1 + Real.log n)

end Rainbow
