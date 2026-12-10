import DensityThreeTwoDensity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

namespace TruncatedSquare.Proof.DensityThreeTwo
open TruncatedSquare.Geometry
open scoped BigOperators

theorem periodic_row_upper (x y : Int) (m : Nat) :
    3 * (∑ j ∈ Finset.range m, k periodic (x,y+(j:Int))) ≤ 2*m+12 := by
  refine Nat.strong_induction_on m ?_
  intro m ih
  by_cases hm : m < 6
  · have hh : (∑ j ∈ Finset.range m, k periodic (x,y+(j:Int))) ≤ m := by
      calc
        _ ≤ ∑ j ∈ Finset.range m, (1:Nat) := by
          apply Finset.sum_le_sum
          intro j _
          rw [periodic_cell_count]
          split_ifs <;> omega
        _ = m := by simp
    omega
  · have h6 : m-6+6=m := by omega
    have hsplit : (∑ j ∈ Finset.range m, k periodic (x,y+(j:Int))) =
        (∑ j ∈ Finset.range (m-6), k periodic (x,y+(j:Int))) +
        (∑ j ∈ Finset.range 6, k periodic (x,y+((m-6+j:Nat):Int))) := by
      simpa only [h6] using
        (Finset.sum_range_add (fun j => k periodic (x,y+(j:Int))) (m-6) 6)
    have hlast : (∑ j ∈ Finset.range 6, k periodic (x,y+((m-6+j:Nat):Int))) = 4 := by
      simpa only [Nat.cast_add,Int.add_assoc] using
        periodic_six_cells x (y+((m-6:Nat):Int))
    rw [hsplit,hlast]
    have hprev := ih (m-6) (by omega)
    omega

theorem periodic_square_upper (n : Nat) :
    3*towerCount periodic (vertices n) ≤ 2*(2*n+1)^2+12*(2*n+1) := by
  rw [tower_sum_eq]
  unfold window
  rw [Finset.sum_image]
  · have hp := Finset.sum_product (Finset.range (2*n+1)) (Finset.range (2*n+1))
        (fun p : Nat × Nat => k periodic ((p.1:Int)-n,(p.2:Int)-n))
    have he : (∑ p ∈ (Finset.range (2*n+1)).product (Finset.range (2*n+1)),
        k periodic ((p.1:Int)-n,(p.2:Int)-n)) =
        ∑ i ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n+1),
          k periodic ((i:Int)-n,(j:Int)-n) := hp
    rw [he,Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (2*n+1), (2*(2*n+1)+12) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [sub_eq_add_neg,add_comm] using
          periodic_row_upper ((i:Int)-n) (-(n:Int)) (2*n+1)
      _ = _ := by simp [pow_two]; ring
  · intro a ha b hb h
    apply Prod.ext
    · have h' := congrArg Prod.fst h
      dsimp at h'
      omega
    · have h' := congrArg Prod.snd h
      dsimp at h'
      omega

theorem face_card_lower (n : Nat) :
    4*(2*n+1)^2 ≤ (octagonVertices (n+1)).card := by
  rw [← vertices_card]
  exact Finset.card_le_card (inner_vertices_in_faces n)

theorem face_card_upper (n : Nat) :
    (octagonVertices n).card ≤ 4*(2*n+1)^2 := by
  rw [← vertices_card]
  exact Finset.card_le_card (faces_in_outer_vertices n)

/-- Exact rational eventual lower bound: for q≥0, density is eventually
at least q/(6(q+1)). This is the liminf inequality, without assuming
that the tower set has a density limit. All counts are actual face windows. -/
theorem density_lower (T : V → Bool)
    (hD : ∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v)
    (q n : Nat) (hn : 104*(q+1) ≤ n) :
    q*(octagonVertices (n+1)).card ≤ 6*(q+1)*towerCount T (octagonVertices (n+1)) := by
  have hh := eventual_face_lower T hD (q+1) n (by omega)
  have hc := face_card_upper (n+1)
  have hm := Nat.mul_le_mul_left q hc
  nlinarith only [hh,hm]

/-- Matching eventual upper bound in exactly the same face windows. -/
theorem density_upper (q n : Nat) (hn : 104*(q+1) ≤ n) :
    6*(q+1)*towerCount periodic (octagonVertices (n+1)) ≤
      (q+2)*(octagonVertices (n+1)).card := by
  have ht := towerCount_mono periodic (faces_in_outer_vertices (n+1))
  have hs := periodic_square_upper (n+1)
  have hc := face_card_lower n
  have hscale := Nat.mul_le_mul_left (2*(q+1)) hs
  have hsub := Nat.mul_le_mul_left (6*(q+1)) ht
  have hden := Nat.mul_le_mul_left (q+2) hc
  have hsmall := Nat.mul_le_mul_right (n+1) hn
  nlinarith only [hscale,hsub,hden,hsmall]

/-- Single exact theorem, in an integer/rational epsilon formulation.
The face window counts are positive for every n+1. Universal lower
and attained matching upper characterize the optimal liminf as 1/6. -/
theorem exact_density_one_sixth :
    (∀ T : V → Bool, (∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v) →
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        q*(octagonVertices (n+1)).card ≤ 6*(q+1)*towerCount T (octagonVertices (n+1))) ∧
    (∃ T : V → Bool, (∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v) ∧
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        6*(q+1)*towerCount T (octagonVertices (n+1)) ≤ (q+2)*(octagonVertices (n+1)).card) := by
  constructor
  · intro T hD q
    exact ⟨104*(q+1),fun n hn => density_lower T hD q n hn⟩
  · exact ⟨periodic,periodic_dominates,fun q => ⟨104*(q+1),fun n hn => density_upper q n hn⟩⟩

end TruncatedSquare.Proof.DensityThreeTwo
#print axioms TruncatedSquare.Proof.DensityThreeTwo.periodic_square_upper
#print axioms TruncatedSquare.Proof.DensityThreeTwo.density_lower
#print axioms TruncatedSquare.Proof.DensityThreeTwo.density_upper
#print axioms TruncatedSquare.Proof.DensityThreeTwo.exact_density_one_sixth
