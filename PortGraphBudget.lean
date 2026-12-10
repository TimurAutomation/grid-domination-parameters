import PortGraphCore
import PortGraphGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TruncatedSquare.GraphBudget
open TruncatedSquare.Geometry
open scoped BigOperators

/-- Count the radius levels in which a receiver is reached. For a first
reachable radius d this equals max(t-d,0), proved below. -/
def signal (v u : V) : Nat → Nat
  | 0 => 0
  | t+1 => signal v u t + if u ∈ ball v t then 1 else 0

theorem ball_mono (v : V) (k l : Nat) (h : k ≤ l) : ball v k ⊆ ball v l := by
  induction l with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    exact Finset.Subset.rfl
  | succ l ih =>
    by_cases hkl : k ≤ l
    · exact (ih hkl).trans (Finset.subset_union_left)
    · have he : k = l+1 := by omega
      subst k
      exact Finset.Subset.rfl

theorem signal_zero (v u : V) (t : Nat) (h : u ∉ ball v t) : signal v u t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : u ∉ ball v t := fun hm => h (ball_mono v t (t+1) (by omega) hm)
    simp [signal,hn,ih hn]

theorem signal_of_first_radius (v u : V) (d t : Nat)
    (h : ∀ k, u ∈ ball v k ↔ d ≤ k) : signal v u t = t-d := by
  induction t with
  | zero => simp [signal]
  | succ t ih =>
    by_cases hd : d ≤ t
    · simp [signal,ih,h,hd]; omega
    · simp [signal,ih,h,hd]; omega

theorem signal_clipped_succ (v u : V) (t r : Nat) :
    min (r+1) (signal v u (t+1)) =
      min r (signal v u t) + if u ∈ ball v t then 1 else 0 := by
  by_cases h : u ∈ ball v t
  · simp [signal,h]
  · simp [signal,h,signal_zero v u t h]

/-- Sum of the actual graph ball cardinalities at the last min(t,r) radii. -/
def budget (v : V) : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | t+1,r+1 => budget v t r + (ball v t).card

theorem sum_indicator_le (A B : Finset V) :
    (∑ u ∈ A, if u ∈ B then (1:Nat) else 0) ≤ B.card := by
  classical
  calc
    (∑ u ∈ A, if u ∈ B then (1:Nat) else 0) = (A.filter (· ∈ B)).card := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ B.card := Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2)

theorem graph_budget (A : Finset V) (v : V) (t r : Nat) :
    (∑ u ∈ A, min r (signal v u t)) ≤ budget v t r := by
  induction t generalizing r with
  | zero => simp [signal,budget]
  | succ t ih =>
    cases r with
    | zero => simp [budget]
    | succ r =>
      simp only [signal_clipped_succ,Finset.sum_add_distrib,budget]
      exact Nat.add_le_add (ih r) (sum_indicator_le A (ball v t))

theorem graph_budget_small (v : V) :
    budget v 3 2 = 13 ∧ budget v 3 3 = 14 ∧
    budget v 4 1 = 17 ∧ budget v 3 1 = 9 := by
  obtain ⟨h0,h1,h2,h3⟩ := small_ball_counts v
  simp [budget,h0,h1,h2,h3]

/-- Generic finite double count on this actual graph. V0 may be any finite
receiver window, not necessarily a rectangle or periodic. -/
theorem finite_graph_bound (T V0 : Finset V) (t r K : Nat)
    (cover : ∀ u ∈ V0, r ≤ ∑ v ∈ T, signal v u t)
    (hK : ∀ v ∈ T, budget v t r ≤ K) :
    r * V0.card ≤ K * T.card :=
  TruncatedSquare.weighted_capacity_bound T V0 (fun v u => signal v u t) r K cover
    (fun v hv => le_trans (graph_budget V0 v t r) (hK v hv))

theorem finite_32 (T A : Finset V)
    (h : ∀ u ∈ A, 2 ≤ ∑ v ∈ T, signal v u 3) : 2*A.card ≤ 13*T.card :=
  finite_graph_bound T A 3 2 13 h (fun v _ => le_of_eq (graph_budget_small v).1)

theorem finite_33 (T A : Finset V)
    (h : ∀ u ∈ A, 3 ≤ ∑ v ∈ T, signal v u 3) : 3*A.card ≤ 14*T.card :=
  finite_graph_bound T A 3 3 14 h (fun v _ => le_of_eq (graph_budget_small v).2.1)

theorem finite_41 (T A : Finset V)
    (h : ∀ u ∈ A, 1 ≤ ∑ v ∈ T, signal v u 4) : A.card ≤ 17*T.card := by
  simpa using finite_graph_bound T A 4 1 17 h (fun v _ => le_of_eq (graph_budget_small v).2.2.1)

theorem finite_31 (T A : Finset V)
    (h : ∀ u ∈ A, 1 ≤ ∑ v ∈ T, signal v u 3) : A.card ≤ 9*T.card := by
  simpa using finite_graph_bound T A 3 1 9 h (fun v _ => le_of_eq (graph_budget_small v).2.2.2)

end TruncatedSquare.GraphBudget

#print axioms TruncatedSquare.GraphBudget.signal_of_first_radius
#print axioms TruncatedSquare.GraphBudget.graph_budget
#print axioms TruncatedSquare.GraphBudget.graph_budget_small
#print axioms TruncatedSquare.GraphBudget.finite_graph_bound
#print axioms TruncatedSquare.GraphBudget.finite_32
#print axioms TruncatedSquare.GraphBudget.finite_33
#print axioms TruncatedSquare.GraphBudget.finite_41
#print axioms TruncatedSquare.GraphBudget.finite_31
