import MetricTurns
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry
theorem descentW (x y : Int) :
    (⟨x,y,.W⟩ : V)=root ∨
    D (left ⟨x,y,.W⟩)+1=D ⟨x,y,.W⟩ ∨
    D (right ⟨x,y,.W⟩)+1=D ⟨x,y,.W⟩ ∨
    D ⟨x-1,y,.E⟩+1=D ⟨x,y,.W⟩ := by
  have he : 0≤x-1 ↔ 1≤x := by omega
  by_cases h : 0≤x <;> by_cases h' : 1≤x <;> by_cases j : 0≤y <;>
    simp [D,mag,horizontal,vertical,cost,opposite,left,right,cw,ccw,root,he,h,h',j] <;> split_ifs <;> omega
end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.descentW
