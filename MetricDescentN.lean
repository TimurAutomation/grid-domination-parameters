import MetricTurns
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry
theorem descentN (x y : Int) :
    (⟨x,y,.N⟩ : V)=root ∨
    D (left ⟨x,y,.N⟩)+1=D ⟨x,y,.N⟩ ∨
    D (right ⟨x,y,.N⟩)+1=D ⟨x,y,.N⟩ ∨
    D ⟨x,y+1,.S⟩+1=D ⟨x,y,.N⟩ := by
  by_cases h : 0≤y <;> by_cases h' : 0≤y+1 <;> by_cases j : 0≤x <;>
    simp [D,mag,horizontal,vertical,cost,opposite,left,right,cw,ccw,root,h,h',j] <;> split_ifs <;> omega
end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.descentN
