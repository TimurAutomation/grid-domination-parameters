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

theorem cast_reception (m n : Nat) (f : Cell → Nat) (u : Cell) :
    (reception m n f u : ℚ) = ∑ v ∈ grid m n, A u v * (f v:ℚ) := by
  unfold reception
  push_cast
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : v ∈ cross u <;> simp [A,h]

theorem integer_bound (m n q : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (f : Cell → Nat) (h : feasible m n q f) :
    ⌈(q:ℚ)*L m n⌉ ≤ (total m n f : ℤ) := by
  apply Int.ceil_le.mpr
  have hh := lower_all m n hm hn (fun v => (f v:ℚ)) (q:ℚ)
    (fun v _ => Nat.cast_nonneg _) (fun u hu => by
      rw [← cast_reception]
      exact_mod_cast h u hu)
  unfold total
  push_cast
  exact hh

theorem L_sym (m n : Nat) : L m n=L n m := by unfold L; ring

def baseline (m n : Nat) : ℚ := H (min m n) (max m n)
theorem improvement (m n : Nat) (hm : 11 ≤ m) (hn : 11 ≤ n) :
    42/275 < L m n-baseline m n := by
  rcases le_total m n with h|h
  · simpa [baseline,min_eq_left h,max_eq_right h] using strict_original m n hm h
  · rw [L_sym m n]
    simpa [baseline,min_eq_right h,max_eq_left h] using strict_original n m hn h

theorem rounding_improvement (m n : Nat) (hm : 15 ≤ m) (hn : 15 ≤ n) :
    ⌈2*baseline m n⌉ < ⌈2*L m n⌉ := by
  have hh : 1/2 < L m n-baseline m n := by
    rcases le_total m n with h|h
    · simpa [baseline,min_eq_left h,max_eq_right h] using rounded_original m n hm h
    · rw [L_sym m n]
      simpa [baseline,min_eq_right h,max_eq_left h] using rounded_original n m hn h
  have h1 := Int.ceil_lt_add_one (2*baseline m n)
  have h2 := Int.le_ceil (2*L m n)
  exact_mod_cast (show (⌈2*baseline m n⌉:ℚ) < (⌈2*L m n⌉:ℚ) by linarith)

theorem RECT2 :
    ∀ m n : Nat, 11 ≤ m → 11 ≤ n →
      (∀ f : Cell → Nat, feasible m n 2 f → ⌈2*L m n⌉ ≤ (total m n f:ℤ)) ∧
      42/275 < L m n-baseline m n ∧
      (15 ≤ m → 15 ≤ n → ⌈2*baseline m n⌉ < ⌈2*L m n⌉) := by
  intro m n hm hn
  exact ⟨integer_bound m n 2 (by omega) (by omega),improvement m n hm hn,rounding_improvement m n⟩

theorem RECTQ_lower :
    ∀ m n q : Nat, 3 ≤ m → 3 ≤ n → 3 ≤ q →
      ∀ f : Cell → Nat, feasible m n q f → ⌈(q:ℚ)*L m n⌉ ≤ (total m n f:ℤ) := by
  intro m n q hm hn hq
  exact integer_bound m n q hm hn

end IntegerDemand.Spec
#print axioms IntegerDemand.Spec.RECT2
#print axioms IntegerDemand.Spec.RECTQ_lower
