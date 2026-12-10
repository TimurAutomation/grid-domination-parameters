import RectStrict
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
namespace IntegerDemand.Spec
open IntegerDemand.Rect IntegerDemand.Profile
open scoped BigOperators
def reception (m n : Nat) (f : Cell → Nat) (u : Cell) : Nat :=
  ∑ v ∈ grid m n, if v ∈ cross u then f v else 0
def feasible (m n q : Nat) (f : Cell → Nat) : Prop :=
  ∀ u ∈ grid m n, q ≤ reception m n f u
def total (m n : Nat) (f : Cell → Nat) : Nat := ∑ v ∈ grid m n, f v
def baseline (m n : Nat) : ℚ := H (min m n) (max m n)
theorem RECT2 :
    ∀ m n : Nat, 11 ≤ m → 11 ≤ n →
      (∀ f : Cell → Nat, feasible m n 2 f → ⌈2*L m n⌉ ≤ (total m n f:ℤ)) ∧
      43/275 < L m n-baseline m n ∧
      (15 ≤ m → 15 ≤ n → ⌈2*baseline m n⌉ < ⌈2*L m n⌉) := by sorry
end IntegerDemand.Spec
