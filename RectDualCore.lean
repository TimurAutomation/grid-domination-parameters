import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace IntegerDemand.Dual
open scoped BigOperators

/-- Weak duality on a finite symmetric nonnegative neighborhood matrix.
This is the actual weighted-demand inequality, without a fractional optimum assumption. -/
theorem weak_dual {V : Type} (S : Finset V) (A : V → V → ℚ)
    (f y : V → ℚ) (q : ℚ)
    (sym : ∀ u v, A u v = A v u)
    (hf : ∀ v ∈ S, 0 ≤ f v) (hy : ∀ v ∈ S, 0 ≤ y v)
    (cover : ∀ u ∈ S, q ≤ ∑ v ∈ S, A u v * f v)
    (pack : ∀ v ∈ S, (∑ u ∈ S, A v u * y u) ≤ 1) :
    q * (∑ u ∈ S, y u) ≤ ∑ v ∈ S, f v := by
  calc
    q * (∑ u ∈ S, y u) = ∑ u ∈ S, q * y u := Finset.mul_sum ..
    _ ≤ ∑ u ∈ S, (∑ v ∈ S, A u v * f v) * y u :=
      Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (cover u hu) (hy u hu))
    _ = ∑ u ∈ S, ∑ v ∈ S, A u v * f v * y u := by
      simp only [Finset.sum_mul]
    _ = ∑ v ∈ S, ∑ u ∈ S, A u v * f v * y u := Finset.sum_comm
    _ = ∑ v ∈ S, f v * (∑ u ∈ S, A v u * y u) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [sym u v]
      ring
    _ ≤ ∑ v ∈ S, f v * 1 :=
      Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (pack v hv) (hf v hv))
    _ = ∑ v ∈ S, f v := by simp

def positivePart (x : ℚ) : ℚ := max 0 x

theorem pos_nonneg (x : ℚ) : 0 ≤ positivePart x := le_max_left _ _
theorem le_pos (x : ℚ) : x ≤ positivePart x := le_max_right _ _

def deficit (b : Bool) (x : ℚ) : ℚ :=
  if b then positivePart (1/5-x) else 0
def ghost (b : Bool) (x : ℚ) : ℚ :=
  if b then x-1/5 else 0

theorem deficit_nonneg (b : Bool) (x : ℚ) : 0 ≤ deficit b x := by
  cases b <;> simp [deficit, pos_nonneg]

theorem ghost_deficit_nonneg (b : Bool) (x : ℚ) :
    0 ≤ ghost b x + deficit b x := by
  cases b with
  | false => simp [ghost, deficit]
  | true =>
    have h := le_pos (1/5-x)
    simp only [ghost, deficit, Bool.true_eq, if_true]
    linarith

def weight (a b : ℚ) (i j : Bool) : ℚ :=
    a+b-1/5-deficit i b-deficit j a

theorem weight_nonneg (a b : ℚ) (i j : Bool)
    (ha : 1/8 ≤ a) (hb : 1/8 ≤ b)
    (hai : i = true → 3/11 ≤ a) (hbj : j = true → 3/11 ≤ b) :
    0 ≤ weight a b i j := by
  cases i <;> cases j
  · simp [weight, deficit]; linarith
  · have h := hbj rfl
    simp only [weight, deficit, Bool.false_eq_true, if_false, Bool.true_eq, if_true, positivePart]
    rcases le_total (1/5-a) 0 with h'|h'
    · rw [max_eq_left h']; linarith
    · rw [max_eq_right h']; linarith
  · have h := hai rfl
    simp only [weight, deficit, Bool.false_eq_true, if_false, Bool.true_eq, if_true, positivePart]
    rcases le_total (1/5-b) 0 with h'|h'
    · rw [max_eq_left h']; linarith
    · rw [max_eq_right h']; linarith
  · have h1 := hai rfl
    have h2 := hbj rfl
    have h3 : 1/5-a ≤ 0 := by linarith
    have h4 : 1/5-b ≤ 0 := by linarith
    simp only [weight, deficit, ite_true, positivePart, max_eq_left h3, max_eq_left h4]
    linarith

/-- Algebraic ghost-boundary identity before subtracting nonnegative corrections. -/
theorem cross_identity (a b al ar bl br : ℚ)
    (ha : 3*a+al+ar=1) (hb : 3*b+bl+br=1) :
    (a+b-1/5)+(al+b-1/5)+(ar+b-1/5)+(a+bl-1/5)+(a+br-1/5)=1 := by
  linarith

/-- At each vertex, deleting the missing ghost contributions and correcting
the center suffices. Other nonnegative neighbor corrections can only help. -/
theorem boundary_pack (a b : ℚ) (i j : Bool) (c : ℚ) (hc : 0 ≤ c) :
    1-ghost i b-ghost j a-deficit i b-deficit j a-c ≤ 1 := by
  have h1 := ghost_deficit_nonneg i b
  have h2 := ghost_deficit_nonneg j a
  linarith

/-- Exact uniform improvement constants, independent of rectangle size. -/
theorem strict_gain (m : ℚ) (b S T a : ℚ)
    (hm : 11 ≤ m) (hb : 3/11 ≤ b) (hS : S < 2/25)
    (hT : T < 2/25) (ha : a ≤ 2/11) :
    42/275 < 2*m*b/5-2*S-2*T-4*a := by
  have h : 0 ≤ (m-11)*(b-3/11) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem rounded_gain (m : ℚ) (b S T a : ℚ)
    (hm : 15 ≤ m) (hb : 3/11 ≤ b) (hS : S < 2/25)
    (hT : T < 2/25) (ha : a ≤ 2/11) :
    1/2 < 2*m*b/5-2*S-2*T-4*a := by
  have h : 0 ≤ (m-15)*(b-3/11) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end IntegerDemand.Dual
#print axioms IntegerDemand.Dual.weak_dual
#print axioms IntegerDemand.Dual.weight_nonneg
#print axioms IntegerDemand.Dual.cross_identity
#print axioms IntegerDemand.Dual.boundary_pack
#print axioms IntegerDemand.Dual.strict_gain
#print axioms IntegerDemand.Dual.rounded_gain
