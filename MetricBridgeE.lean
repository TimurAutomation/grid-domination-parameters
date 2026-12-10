import MetricTurns
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry
theorem bridgeE (x y : Int) :
    D ⟨x,y,.E⟩ ≤ D ⟨x+1,y,.W⟩+1 ∧
    D ⟨x+1,y,.W⟩ ≤ D ⟨x,y,.E⟩+1 := by
  by_cases h : 0≤x
  · have h' : 0≤x+1 := by omega
    by_cases j : 0≤y <;>
      simp [D,mag,horizontal,vertical,cost,opposite,h,h',j] <;> split_ifs <;> omega
  · by_cases h' : 0≤x+1 <;> by_cases j : 0≤y <;>
      simp [D,mag,horizontal,vertical,cost,opposite,h,h',j] <;> split_ifs <;> omega
end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.bridgeE
