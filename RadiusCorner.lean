import RelativeMetric
namespace TruncatedSquare.Proof.Radius
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric TruncatedSquare.Proof.Rect

def H (e : Bool) : Port := if e then .E else .W
def J (f : Bool) : Port := if f then .N else .S
def signed (e : Bool) (x : Int) : Int := if e then x else -x
def endpoint (e : Bool) (n : Int) : Int := if e then n else 0
def cornerCost (s : Port) (e f : Bool) (a b : Int) : Int :=
  if b<a then 3*a+b-1+cost s (H e)
  else if a<b then 3*b+a-1+cost s (J f)
  else 4*a+(if s=H e ∨ s=J f then 0 else 1)

theorem corner_formula (s : Port) (e f : Bool) (a b : Int) (ha : 0<a) (hb : 0<b) :
    max (Drel s ⟨signed e a,signed f b,opposite (H e)⟩)
        (Drel s ⟨signed e a,signed f b,opposite (J f)⟩)=cornerCost s e f a b := by
  have ha' : ¬0≤ -a := by omega
  have hb' : ¬0≤ -b := by omega
  have ha0 : a≠0 := by omega
  have hb0 : b≠0 := by omega
  by_cases hab : b<a
  · have hba : ¬a<b := by omega
    cases e <;> cases f <;> cases s <;>
      simp [Drel,signed,H,J,mag,horizontal,vertical,cost,opposite,cornerCost,
        le_of_lt ha,le_of_lt hb,ha',hb',not_le_of_gt ha,not_le_of_gt hb,ha0,hb0,hab,hba,max_def] <;> omega
  · by_cases hba : a<b
    · cases e <;> cases f <;> cases s <;>
        simp [Drel,signed,H,J,mag,horizontal,vertical,cost,opposite,cornerCost,
          le_of_lt ha,le_of_lt hb,ha',hb',not_le_of_gt ha,not_le_of_gt hb,ha0,hb0,hab,hba,max_def] <;> omega
    · have he : a=b := by omega
      subst b
      cases e <;> cases f <;> cases s <;>
        simp [Drel,signed,H,J,mag,horizontal,vertical,cost,opposite,cornerCost,
          le_of_lt ha,ha',not_le_of_gt ha,ha0,max_def,min_def] <;> omega

theorem corner_vertices (m n : Nat) (hm : 0<m) (hn : 0<n) (e f : Bool) :
    (⟨endpoint e n,endpoint f m,opposite (H e)⟩ : V)∈rectangle m n ∧
    (⟨endpoint e n,endpoint f m,opposite (J f)⟩ : V)∈rectangle m n := by
  rw [rectangle_inside,rectangle_inside]
  cases e <;> cases f <;> simp [endpoint,H,J,opposite,Inside] <;> omega

theorem corner_distance (m n : Nat) (u : V) (e f : Bool)
    (a b : Int) (ha : 0<a) (hb : 0<b)
    (hx : endpoint e n-u.x=signed e a) (hy : endpoint f m-u.y=signed f b) :
    max (distance u ⟨endpoint e n,endpoint f m,opposite (H e)⟩ : Int)
        (distance u ⟨endpoint e n,endpoint f m,opposite (J f)⟩ : Int)=cornerCost u.a e f a b := by
  rw [distance_relative,distance_relative]
  change max (Drel u.a ⟨endpoint e n-u.x,endpoint f m-u.y,opposite (H e)⟩)
        (Drel u.a ⟨endpoint e n-u.x,endpoint f m-u.y,opposite (J f)⟩)=_
  rw [hx,hy]
  exact corner_formula _ _ _ _ _ ha hb

end TruncatedSquare.Proof.Radius
#print axioms TruncatedSquare.Proof.Radius.corner_formula
#print axioms TruncatedSquare.Proof.Radius.corner_distance
