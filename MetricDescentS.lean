import MetricTurns
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry
theorem descentS (x y : Int) :
    (⟨x,y,.S⟩ : V)=root ∨
    D (left ⟨x,y,.S⟩)+1=D ⟨x,y,.S⟩ ∨
    D (right ⟨x,y,.S⟩)+1=D ⟨x,y,.S⟩ ∨
    D ⟨x,y-1,.N⟩+1=D ⟨x,y,.S⟩ := by
  have he : 0≤y-1 ↔ 1≤y := by omega
  by_cases h : 0≤y <;> by_cases h' : 1≤y <;> by_cases j : 0≤x <;>
    simp [D,mag,horizontal,vertical,cost,opposite,left,right,cw,ccw,root,he,h,h',j] <;> split_ifs <;> omega
end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.descentS
