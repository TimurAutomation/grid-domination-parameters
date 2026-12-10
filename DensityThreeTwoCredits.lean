import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! AR density (3,2): local credit and finite accounting. This does not yet
identify the graph signal or establish the infinite density theorem. -/
namespace TruncatedSquare.Construction.DensityThreeTwo
open scoped BigOperators

def credit (f a : Nat) : Nat := f + if f = 0 ∧ a = 2 then 1 else 0

theorem empty_credit (f0 f1 f2 f3 a0 a1 a2 a3 : Nat)
    (hf0 : f0 ≤ 1) (hf1 : f1 ≤ 1) (hf2 : f2 ≤ 1) (hf3 : f3 ≤ 1)
    (ha0 : a0 ≤ 2) (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2) (ha3 : a3 ≤ 2)
    (h0 : 2 ≤ 2*f0+a0+f3+f1) (h1 : 2 ≤ 2*f1+a1+f0+f2)
    (h2 : 2 ≤ 2*f2+a2+f1+f3) (h3 : 2 ≤ 2*f3+a3+f2+f0) :
    2 ≤ credit f0 a0 + credit f1 a1 + credit f2 a2 + credit f3 a3 := by
  unfold credit
  split_ifs <;> omega

def bit (b : Bool) : Nat := if b then 1 else 0
def count (a b c d : Bool) : Nat := bit a + bit b + bit c + bit d
def emit (a b c d : Bool) : Nat :=
  credit (bit a) (bit b + bit d) + credit (bit b) (bit a + bit c) +
  credit (bit c) (bit b + bit d) + credit (bit d) (bit c + bit a)

theorem emission (a b c d : Bool) :
    emit a b c d ≤ count a b c d + 2*(count a b c d-1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem emission_counterexample_adjacent :
    emit true true false false = 2 ∧ count true true false false = 2 := by decide

/-- Arithmetic conclusion once the actual incoming/outgoing double count and
annulus correction are established. E=empty cells, C=occupied, T=towers. -/
theorem finite_accounting (N E C T B : Nat)
    (partition : N = E+C) (occupied : C ≤ T)
    (budget : 2*E ≤ T + 2*(T-C) + B) :
    2*N ≤ 3*T+B := by omega

/-- Correct explicit annulus error: 12 credits per annulus cell is a
conservative bound (actual budget at most 10). -/
theorem square_accounting (n E C T : Nat)
    (partition : (2*n+1)^2 = E+C) (occupied : C ≤ T)
    (budget : 2*E ≤ T+2*(T-C)+12*(8*n+8)) :
    2*(2*n+1)^2 ≤ 3*T+96*(n+1) := by
  have h := finite_accounting ((2*n+1)^2) E C T (12*(8*n+8)) partition occupied budget
  omega

end TruncatedSquare.Construction.DensityThreeTwo
#print axioms TruncatedSquare.Construction.DensityThreeTwo.empty_credit
#print axioms TruncatedSquare.Construction.DensityThreeTwo.emission
#print axioms TruncatedSquare.Construction.DensityThreeTwo.emission_counterexample_adjacent
#print axioms TruncatedSquare.Construction.DensityThreeTwo.finite_accounting
#print axioms TruncatedSquare.Construction.DensityThreeTwo.square_accounting
