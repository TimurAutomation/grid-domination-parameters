import MetricTurns
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry
theorem descentE (x y : Int) :
    (⟨x,y,.E⟩ : V)=root ∨
    D (left ⟨x,y,.E⟩)+1=D ⟨x,y,.E⟩ ∨
    D (right ⟨x,y,.E⟩)+1=D ⟨x,y,.E⟩ ∨
    D ⟨x+1,y,.W⟩+1=D ⟨x,y,.E⟩ := by
  by_cases h : 0≤x <;> by_cases h' : 0≤x+1 <;> by_cases j : 0≤y <;>
    simp [D,mag,horizontal,vertical,cost,opposite,left,right,cw,ccw,root,h,h',j] <;> split_ifs <;> omega
end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.descentE
