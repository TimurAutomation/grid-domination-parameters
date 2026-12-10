import MetricTurns
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry
theorem bridgeN (x y : Int) :
    D ⟨x,y,.N⟩ ≤ D ⟨x,y+1,.S⟩+1 ∧
    D ⟨x,y+1,.S⟩ ≤ D ⟨x,y,.N⟩+1 := by
  by_cases h : 0≤y
  · have h' : 0≤y+1 := by omega
    by_cases j : 0≤x <;>
      simp [D,mag,horizontal,vertical,cost,opposite,h,h',j] <;> split_ifs <;> omega
  · by_cases h' : 0≤y+1 <;> by_cases j : 0≤x <;>
      simp [D,mag,horizontal,vertical,cost,opposite,h,h',j] <;> split_ifs <;> omega
end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.bridgeN
