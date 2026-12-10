import PortGraphGeometry
import Mathlib.Tactic.Linarith
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry

def root : V := ⟨0,0,.N⟩
def mag (x : Int) : Int := if 0≤x then x else -x
def horizontal (x : Int) : Port := if 0≤x then .E else .W
def vertical (y : Int) : Port := if 0≤y then .N else .S
def opposite : Port → Port
  | .N => .S | .E => .W | .S => .N | .W => .E
def cost : Port → Port → Int
  | .N,.N | .E,.E | .S,.S | .W,.W => 0
  | .N,.S | .S,.N | .E,.W | .W,.E => 2
  | _,_ => 1

def D (v : V) : Int :=
  let X := mag v.x
  let Y := mag v.y
  let H := horizontal v.x
  let J := vertical v.y
  if X=0 ∧ Y=0 then cost .N v.a
  else if Y<X then 3*X+Y-2+cost .N H+cost (opposite H) v.a
  else if X<Y then 3*Y+X-2+cost .N J+cost (opposite J) v.a
  else 4*X-1+min (cost .N H+cost (opposite J) v.a) (cost .N J+cost (opposite H) v.a)

theorem root_distance : D root=0 := by decide

theorem mag_nonneg (x : Int) : 0≤mag x := by unfold mag; split_ifs <;> omega

theorem cost_nonneg (a b : Port) : 0≤cost a b := by cases a <;> cases b <;> decide
theorem mag_zero (x : Int) (h : mag x=0) : x=0 := by unfold mag at h; split_ifs at h <;> omega

theorem distance_nonnegative (v : V) : 0≤D v := by
  rcases v with ⟨x,y,a⟩
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  have h1 := cost_nonneg .N (horizontal x)
  have h2 := cost_nonneg (opposite (horizontal x)) a
  have h3 := cost_nonneg .N (vertical y)
  have h4 := cost_nonneg (opposite (vertical y)) a
  have hm : 0≤min (cost .N (horizontal x)+cost (opposite (vertical y)) a)
      (cost .N (vertical y)+cost (opposite (horizontal x)) a) :=
    le_min (by omega) (by omega)
  simp only [D]
  split_ifs with h0 hxy hyx
  · exact cost_nonneg _ _
  · omega
  · omega
  · omega

theorem distance_zero (v : V) (h : D v=0) : v=root := by
  rcases v with ⟨x,y,a⟩
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  have h1 := cost_nonneg .N (horizontal x)
  have h2 := cost_nonneg (opposite (horizontal x)) a
  have h3 := cost_nonneg .N (vertical y)
  have h4 := cost_nonneg (opposite (vertical y)) a
  have hm : 0≤min (cost .N (horizontal x)+cost (opposite (vertical y)) a)
      (cost .N (vertical y)+cost (opposite (horizontal x)) a) :=
    le_min (by omega) (by omega)
  simp only [D] at h
  split_ifs at h with h0 hxy hyx
  · have he := mag_zero x h0.1
    have hf := mag_zero y h0.2
    have ha : a=.N := by cases a <;> simp [cost] at h ⊢
    subst x
    subst y
    subst a
    rfl
  · omega
  · omega
  · omega

end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.distance_nonnegative
#print axioms TruncatedSquare.Proof.Metric.distance_zero
