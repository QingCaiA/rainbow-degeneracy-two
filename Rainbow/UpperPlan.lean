import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace Rainbow

/-- The counts of a colouring built entirely by monochromatic binary cuts. -/
inductive Plan {k : ℕ} : ℕ → (Fin k → ℕ) → Prop
  | single {n : ℕ} (h : n ≤ 1) : Plan n 0
  | join {a b : ℕ} {f g : Fin k → ℕ} (i : Fin k) :
      Plan a f → Plan b g → Plan (a+b) (fun j => f j + g j + if j=i then a*b else 0)

end Rainbow
