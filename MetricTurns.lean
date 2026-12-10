import MetricFormula
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry

theorem cost_turn (b a : Port) :
    cost b a≤cost b (cw a)+1 ∧ cost b (cw a)≤cost b a+1 := by
  cases b <;> cases a <;> decide

theorem min_lip (a b c d : Int)
    (h1 : a≤c+1) (h2 : b≤d+1) :
    min a b≤min c d+1 := by
  by_cases h : c≤d
  · rw [min_eq_left h]
    exact le_trans (min_le_left _ _) h1
  · rw [min_eq_right (by omega : d≤c)]
    exact le_trans (min_le_right _ _) h2

theorem left_lipschitz (v : V) :
    D v≤D (left v)+1 ∧ D (left v)≤D v+1 := by
  rcases v with ⟨x,y,a⟩
  have hN := cost_turn .N a
  have hH := cost_turn (opposite (horizontal x)) a
  have hV := cost_turn (opposite (vertical y)) a
  have h1 := min_lip
    (cost .N (horizontal x)+cost (opposite (vertical y)) a)
    (cost .N (vertical y)+cost (opposite (horizontal x)) a)
    (cost .N (horizontal x)+cost (opposite (vertical y)) (cw a))
    (cost .N (vertical y)+cost (opposite (horizontal x)) (cw a))
    (by omega) (by omega)
  have h2 := min_lip
    (cost .N (horizontal x)+cost (opposite (vertical y)) (cw a))
    (cost .N (vertical y)+cost (opposite (horizontal x)) (cw a))
    (cost .N (horizontal x)+cost (opposite (vertical y)) a)
    (cost .N (vertical y)+cost (opposite (horizontal x)) a)
    (by omega) (by omega)
  simp only [D,left]
  split_ifs <;> omega

theorem right_lipschitz (v : V) :
    D v≤D (right v)+1 ∧ D (right v)≤D v+1 := by
  have he : left (right v)=v := by rcases v with ⟨x,y,a⟩; cases a <;> rfl
  have h := left_lipschitz (right v)
  rw [he] at h
  exact ⟨h.2,h.1⟩

end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.left_lipschitz
#print axioms TruncatedSquare.Proof.Metric.right_lipschitz
