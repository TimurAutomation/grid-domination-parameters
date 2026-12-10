import PortGraphGeometry

/-! Exact radius-two reception bridge, using the existing TruncatedSquare.Geometry graph.
No periodicity or finite-window hypothesis is imposed. -/
namespace TruncatedSquare.Construction.DensityThreeTwo
open TruncatedSquare.Geometry
open scoped BigOperators

def reception (T : V → Bool) (u : V) : Nat :=
  (∑ v ∈ ball u 1, (T v).toNat) + ∑ v ∈ ball u 2, (T v).toNat

def emptyCell (T : V → Bool) (x y : Int) : Prop :=
  ∀ a : Port, T ⟨x,y,a⟩ = false

def face (T : V → Bool) (u : V) : Nat := (T (bridge u)).toNat
def side (T : V → Bool) (u : V) : Nat :=
  (T (left (bridge u))).toNat + (T (right (bridge u))).toNat

theorem ball_one_origin (a : Port) :
    ball ⟨0,0,a⟩ 1 = {⟨0,0,a⟩,left ⟨0,0,a⟩,right ⟨0,0,a⟩,bridge ⟨0,0,a⟩} := by
  cases a <;> decide

theorem ball_two_origin (a : Port) :
    ball ⟨0,0,a⟩ 2 =
      {⟨0,0,a⟩,left ⟨0,0,a⟩,right ⟨0,0,a⟩,left (left ⟨0,0,a⟩),
       bridge ⟨0,0,a⟩,left (bridge ⟨0,0,a⟩),right (bridge ⟨0,0,a⟩),
       bridge (left ⟨0,0,a⟩),bridge (right ⟨0,0,a⟩)} := by
  cases a <;> decide

theorem reception_shift (T : V → Bool) (x y : Int) (a : Port) :
    reception T ⟨x,y,a⟩ =
      reception (fun v => T (shift x y v)) ⟨0,0,a⟩ := by
  have hs : shift x y ⟨0,0,a⟩ = ⟨x,y,a⟩ := by simp [shift]
  rw [← hs]
  simp only [reception,ball_shift,Finset.sum_image (fun _ _ _ _ h => shift_injective x y h)]

theorem reception_origin (T : V → Bool) (a : Port)
    (h : emptyCell T 0 0) :
    reception T ⟨0,0,a⟩ =
      2 * face T ⟨0,0,a⟩ + side T ⟨0,0,a⟩ +
      face T (right ⟨0,0,a⟩) + face T (left ⟨0,0,a⟩) := by
  have hN := h .N
  have hE := h .E
  have hS := h .S
  have hW := h .W
  cases a <;>
    simp (disch := decide) [reception,ball_one_origin,ball_two_origin,
      face,side,left,right,bridge,cw,ccw,Finset.sum_insert,hN,hE,hS,hW] <;> omega

theorem empty_reception (T : V → Bool) (x y : Int) (a : Port)
    (h : emptyCell T x y) :
    reception T ⟨x,y,a⟩ =
      2 * face T ⟨x,y,a⟩ + side T ⟨x,y,a⟩ +
      face T (right ⟨x,y,a⟩) + face T (left ⟨x,y,a⟩) := by
  rw [reception_shift]
  have h' : emptyCell (fun v => T (shift x y v)) 0 0 := by
    intro b
    simpa [shift] using h b
  rw [reception_origin _ _ h']
  cases a <;> simp [face,side,left,right,bridge,cw,ccw,shift,sub_eq_add_neg,Int.add_comm]

/-- Every receiver's radius-two clipped signal is accounted for by distinct
vertices of the graph; membership levels encode contribution 0,1,2. -/
theorem reception_ball_support (T : V → Bool) (u : V) :
    reception T u =
      (∑ v ∈ ball u 1, (T v).toNat) + ∑ v ∈ ball u 2, (T v).toNat := rfl

end TruncatedSquare.Construction.DensityThreeTwo
#print axioms TruncatedSquare.Construction.DensityThreeTwo.ball_one_origin
#print axioms TruncatedSquare.Construction.DensityThreeTwo.ball_two_origin
#print axioms TruncatedSquare.Construction.DensityThreeTwo.empty_reception
