import RadiusLower
namespace TruncatedSquare.Proof.Radius
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric
theorem upperNEqual (m n x y : Int) (a : Port) (hm : 0<m) (hmn : m≤n)
    (hAB : (m+1)/2=(n+1)/2) (hv : Inside m n ⟨x,y,a⟩) :
    Drel .N ⟨x-n/2,y-m/2,a⟩≤radiusValue m n := by
  have hnot : ¬(m+1)/2<(n+1)/2 := by omega
  have hR : radiusValue m n=4*((n+1)/2)+(if n%2=0 ∧ m%2=0 then 1 else 0) := by simp [radiusValue,hnot]
  rw [hR]
  obtain ⟨hx0,hxn,hy0,hym,ha⟩ := hv
  change 0≤x at hx0
  change x≤n at hxn
  change 0≤y at hy0
  change y≤m at hym
  by_cases hx : 0≤x-n/2 <;> by_cases hy : 0≤y-m/2 <;> cases a <;>
    simp only [Drel,mag,horizontal,vertical,hx,hy,ite_true,ite_false,cost,opposite] <;>
    simp at ha <;> simp <;> split_ifs <;> omega
end TruncatedSquare.Proof.Radius
#print axioms TruncatedSquare.Proof.Radius.upperNEqual
