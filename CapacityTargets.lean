import CapacitySpec
namespace TruncatedSquare.Proof.Capacity
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect TruncatedSquare.Proof.Shell
open scoped BigOperators

theorem Q3_original (m n : Nat) (hm : 0<m) (hn : 0<n) :
    let N := 4*m*n+2*m+2*n
    (∀ k r T, Covers (rectangle m n) T (k+1) (r+1) →
      ⌈((r+1:Nat):ℚ)*N/cap (k+1) (r+1)⌉≤(T.card:Int)) ∧
    (∀ k s, (N:ℚ)/ballCount (k+1)<((s+2:Nat):ℚ)*N/cap (k+2) (s+2)) ∧
    (∀ k s, N*((s+2)*ballCount (k+1)-cap (k+2) (s+2))≥cap (k+2) (s+2)*ballCount (k+1) →
      ⌈(N:ℚ)/ballCount (k+1)⌉<⌈((s+2:Nat):ℚ)*N/cap (k+2) (s+2)⌉) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k r T h
    have hh := finite_ceil_bounds m n k r hm hn T h
    exact hh.1.trans hh.2
  · intro k s
    exact (Q3_main m n k s hm hn).1
  · intro k s
    exact (Q3_main m n k s hm hn).2.1

theorem Q4_sharp_full_ball (m n k r : Nat) (u : V)
    (hu : u∈rectangle m n) (hb : ball u k⊆rectangle m n) :
    K (rectangle m n) (k+1) r=cap (k+1) r := by
  apply le_antisymm (finite_max_le _ _ _)
  rw [←finite_budget_full (rectangle m n) u (k+1) r (by simpa using hb)]
  exact Finset.le_sup (f:=fun v => finiteBudget (rectangle m n) v (k+1) r) hu

end TruncatedSquare.Proof.Capacity
#print axioms TruncatedSquare.Proof.Capacity.Q3_original
#print axioms TruncatedSquare.Proof.Capacity.Q4_sharp_full_ball
