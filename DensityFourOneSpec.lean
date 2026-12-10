import DensityFourOneWindow
import Figure25Spec
import RectanglePhase41
namespace TruncatedSquare.Proof.DensityFourOneSpec
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityFourOneBridge TruncatedSquare.Proof.DensityFourOneWindow
open TruncatedSquare.Proof.DensityThreeTwo (window window_card vertices vertices_card towerCount octagonVertices face_card_upper face_card_lower towerCount_mono inner_vertices_in_faces)
open TruncatedSquare.Proof.Fig25 TruncatedSquare.Proof.Tile
open scoped BigOperators

theorem finite_face (T : V→Bool) (hc : covered T) (m : Nat) :
    (octagonVertices (m+8)).card≤16*towerCount T (octagonVertices (m+8))+400*(m+5) := by
  let B := (window (m+2)\window m).card
  let D := (window (m+7)\window (m+2)).card
  have hB : B+(window m).card=(window (m+2)).card := by
    unfold B
    rw [Finset.card_sdiff_of_subset (window_mono_le m (m+2) (by omega))]
    exact Nat.sub_add_cancel (Finset.card_le_card (window_mono_le m (m+2) (by omega)))
  have hD : D+(window (m+2)).card=(window (m+7)).card := by
    unfold D
    rw [Finset.card_sdiff_of_subset (window_mono_le (m+2) (m+7) (by omega))]
    exact Nat.sub_add_cancel (Finset.card_le_card (window_mono_le (m+2) (m+7) (by omega)))
  have hf := finite_window T hc (m+2) (by omega)
  rw [show m+2-2=m by omega] at hf
  change (window (m+4)).card≤4*towerCount T (vertices (m+7))+B+D at hf
  rw [window_card,window_card] at hB
  rw [window_card,window_card] at hD
  rw [window_card] at hf
  have hu := face_card_upper (m+8)
  have ht := towerCount_mono T (inner_vertices_in_faces (m+7))
  change towerCount T (vertices (m+7))≤towerCount T (octagonVertices (m+8)) at ht
  nlinarith only [hf,hB,hD,hu,ht]

theorem eventual_lower (T : V→Bool) (hc : covered T) (q : Nat) :
    ∃ N : Nat,∀ n≥N,q*(octagonVertices (n+1)).card≤
      16*(q+1)*towerCount T (octagonVertices (n+1)) := by
  refine ⟨400*(q+1)+7,?_⟩
  intro n hn
  let m := n-7
  have hm : 400*(q+1)≤m := by dsimp [m]; omega
  have hindex : m+8=n+1 := by dsimp [m]; omega
  have hf := finite_face T hc m
  have hcard := face_card_lower (m+7)
  change 4*(2*(m+7)+1)^2≤(octagonVertices (m+8)).card at hcard
  have hmul := Nat.mul_le_mul_right (m+5) hm
  have hpoly : m*(m+5)≤4*(2*(m+7)+1)^2 := by nlinarith
  have hE := hmul.trans (hpoly.trans hcard)
  have hF := Nat.mul_le_mul_left (q+1) hf
  rw [←hindex]
  nlinarith only [hE,hF]

def mask : Finset V := {⟨0,0,.E⟩,⟨1,2,.W⟩}
def witness : V→Bool := selected 2 4 0 mask

theorem witness_eq : witness=TruncatedSquare.Proof.Rect.c3 false 0 0 := by
  funext v
  rcases v with ⟨x,y,p⟩
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  have hy' : (-y)%4=(4-y%4)%4 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy|hy|hy <;>
    cases p <;> simp [witness,selected,reduce,mask,TruncatedSquare.Proof.Rect.c3,TruncatedSquare.Proof.Rect.c3mask,hx,hy,hy']

theorem witness_cover : covered witness := by
  intro u
  have h := TruncatedSquare.Proof.Rect.c3_cover false 0 0 u
  rw [←witness_eq] at h
  by_contra hn
  push_neg at hn
  have hz : TruncatedSquare.Proof.Rect.receive witness u 3=0 := by
    unfold TruncatedSquare.Proof.Rect.receive
    apply Finset.sum_eq_zero
    intro v hv
    have hh := hn v hv
    cases he : witness v <;> simp_all
  omega

theorem witness_mass : ∀ x y,rectSum witness x y 2 4=2 := by
  apply tile_mass_from_finite _ _ _ _ _ (by decide) (by decide)
  change ∀ i : Fin 2,∀ j : Fin 4,rectSum witness i.val (-(j.val:Int)) 2 4=2
  decide +kernel

theorem witness_periods :
    (∀ v,witness (shift 2 0 v)=witness v) ∧
    (∀ v,witness (shift 0 (-4) v)=witness v) :=
  ⟨horizontal_period 2 4 0 mask (by decide) (by decide),
    skew_period 2 4 0 mask (by decide) (by decide)⟩

/-- Exact unrestricted (4,1) density on the original 4.8.8 graph,
expressed by the cofinal rational lower bound and attained source-face
density 2/(4*2*4)=1/16. No periodicity premise on the lower bound. -/
theorem main :
    (∀ T : V→Bool,covered T→∀ q : Nat,∃ N : Nat,∀ n≥N,
      q*(octagonVertices (n+1)).card≤16*(q+1)*towerCount T (octagonVertices (n+1))) ∧
    (∃ T : V→Bool,covered T ∧
      (∀ v,T (shift 2 0 v)=T v) ∧
      (∀ v,T (shift 0 (-4) v)=T v) ∧ faceApprox T 2 4 2) :=
  ⟨eventual_lower,⟨witness,witness_cover,witness_periods.1,witness_periods.2,
    face_approx _ _ _ _ (by decide) (by decide) witness_mass⟩⟩

end TruncatedSquare.Proof.DensityFourOneSpec
#print axioms TruncatedSquare.Proof.DensityFourOneSpec.main
