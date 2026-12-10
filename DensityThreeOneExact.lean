import DensityThreeOneGlobal
import DensityThreeOneStar
import DensityThreeOneSquare
namespace TruncatedSquare.Proof.DensityThreeOne
open TruncatedSquare.Geometry
open TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators

/-- The prior C2 periodic construction, not a new upper bound. -/
def residue31 (x y : Int) (a : Port) : Bool := decide
  ((x=0 ∧ y=1 ∧ a=.E) ∨ (x=1 ∧ y=0 ∧ a=.N))

def periodic31 (v : V) : Bool := residue31 (v.x%2) (v.y%2) v.a

theorem periodic31_shift_eq (x y : Int) (v : V) :
    periodic31 (shift x y v) = periodic31 (shift (x%2) (y%2) v) := by
  unfold periodic31
  simp only [shift]
  have hx : (v.x+x)%2=(v.x+x%2)%2 := by omega
  have hy : (v.y+y)%2=(v.y+y%2)%2 := by omega
  rw [hx,hy]

theorem periodic31_dominates : dominates periodic31 := by
  rintro ⟨x,y,a⟩
  change 1≤TruncatedSquare.Construction.DensityThreeTwo.reception periodic31 ⟨x,y,a⟩
  rw [TruncatedSquare.Construction.DensityThreeTwo.reception_shift periodic31 x y a]
  have hf : (fun v => periodic31 (shift x y v)) =
      (fun v => periodic31 (shift (x%2) (y%2) v)) := funext (periodic31_shift_eq x y)
  rw [hf,←TruncatedSquare.Construction.DensityThreeTwo.reception_shift periodic31 (x%2) (y%2) a]
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] <;> cases a <;> decide

theorem periodic31_cell_count (x y : Int) :
    k periodic31 (x,y) = if x%2≠y%2 then 1 else 0 := by
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    simp [k,periodic31,residue31,TruncatedSquare.Construction.DensityThreeTwo.count,TruncatedSquare.Construction.DensityThreeTwo.bit,hx,hy]

theorem periodic31_two_cells (x y : Int) :
    (∑ j ∈ Finset.range 2, k periodic31 (x,y+(j:Int))) = 1 := by
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  have hm (j : Nat) : (y+(j:Int))%2=(y%2+(j:Int))%2 := by omega
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,periodic31_cell_count,hm]
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> norm_num [hx,hy]

theorem periodic31_row_upper (x y : Int) (m : Nat) :
    2*(∑ j ∈ Finset.range m, k periodic31 (x,y+(j:Int))) ≤ m+2 := by
  refine Nat.strong_induction_on m ?_
  intro m ih
  by_cases hm:m<2
  · have hh : (∑ j ∈ Finset.range m, k periodic31 (x,y+(j:Int)))≤m := by
      calc
        _ ≤ ∑ j ∈ Finset.range m, (1:Nat) := by
          apply Finset.sum_le_sum
          intro j _
          rw [periodic31_cell_count]
          split_ifs <;> omega
        _ = m := by simp
    omega
  · have h2 : m-2+2=m := by omega
    have hsplit : (∑ j ∈ Finset.range m, k periodic31 (x,y+(j:Int))) =
        (∑ j ∈ Finset.range (m-2), k periodic31 (x,y+(j:Int))) +
        (∑ j ∈ Finset.range 2, k periodic31 (x,y+((m-2+j:Nat):Int))) := by
      simpa only [h2] using
        (Finset.sum_range_add (fun j => k periodic31 (x,y+(j:Int))) (m-2) 2)
    have hlast : (∑ j ∈ Finset.range 2, k periodic31 (x,y+((m-2+j:Nat):Int))) = 1 := by
      simpa only [Nat.cast_add,Int.add_assoc] using
        periodic31_two_cells x (y+((m-2:Nat):Int))
    rw [hsplit,hlast]
    have hprev := ih (m-2) (by omega)
    omega

theorem periodic31_square_upper (n : Nat) :
    2*towerCount periodic31 (vertices n)≤(2*n+1)^2+2*(2*n+1) := by
  rw [tower_sum_eq]
  unfold window
  rw [Finset.sum_image]
  · have hp := Finset.sum_product (Finset.range (2*n+1)) (Finset.range (2*n+1))
        (fun p : Nat × Nat => k periodic31 ((p.1:Int)-n,(p.2:Int)-n))
    have he : (∑ p ∈ (Finset.range (2*n+1)).product (Finset.range (2*n+1)),
        k periodic31 ((p.1:Int)-n,(p.2:Int)-n)) =
        ∑ i ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n+1),
          k periodic31 ((i:Int)-n,(j:Int)-n) := hp
    rw [he,Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (2*n+1), ((2*n+1)+2) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [sub_eq_add_neg,add_comm] using
          periodic31_row_upper ((i:Int)-n) (-(n:Int)) (2*n+1)
      _ = _ := by simp [pow_two]; ring
  · intro a ha b hb h
    apply Prod.ext
    · have h' := congrArg Prod.fst h
      dsimp at h'
      omega
    · have h' := congrArg Prod.snd h
      dsimp at h'
      omega

theorem finite_face_bound31 (T : V → Bool) (hD : dominates T) (n : Nat) :
    (2*(n+1)+1)^2≤2*towerCount T (octagonVertices (n+1))+53*(n+1) := by
  have hb := finite_square_bound31 T hD star_universal square_universal n
  have h' : (2*(n:Int)+1)^2≤2*(towerCount T (vertices n):Int)+45*((n:Int)+1) := by omega
  have hnat : (2*n+1)^2≤2*towerCount T (vertices n)+45*(n+1) := by exact_mod_cast h'
  have hsub := towerCount_mono T (inner_vertices_in_faces n)
  have hc : (2*(n+1)+1)^2 = (2*n+1)^2+8*(n+1) := by ring
  omega

theorem density31_lower (T : V → Bool) (hD : dominates T) (q n : Nat)
    (hn : 64*(q+1)≤n) :
    q*(octagonVertices (n+1)).card≤8*(q+1)*towerCount T (octagonVertices (n+1)) := by
  have h := Nat.mul_le_mul_left (q+1) (finite_face_bound31 T hD n)
  have hc := Nat.mul_le_mul_left q (face_card_upper (n+1))
  have hs := Nat.mul_le_mul_right (n+1) hn
  nlinarith only [h,hc,hs]

theorem density31_upper (q n : Nat) (hn : 64*(q+1)≤n) :
    8*(q+1)*towerCount periodic31 (octagonVertices (n+1))≤
      (q+2)*(octagonVertices (n+1)).card := by
  have ht := towerCount_mono periodic31 (faces_in_outer_vertices (n+1))
  have hscale := Nat.mul_le_mul_left (4*(q+1)) (periodic31_square_upper (n+1))
  have hsub := Nat.mul_le_mul_left (8*(q+1)) ht
  have hden := Nat.mul_le_mul_left (q+2) (face_card_lower n)
  have hsmall := Nat.mul_le_mul_right (n+1) hn
  nlinarith only [hscale,hsub,hden,hsmall]

theorem exact_density_one_eighth :
    (∀ T : V → Bool, dominates T →
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        q*(octagonVertices (n+1)).card≤8*(q+1)*towerCount T (octagonVertices (n+1))) ∧
    (∃ T : V → Bool, dominates T ∧
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        8*(q+1)*towerCount T (octagonVertices (n+1))≤(q+2)*(octagonVertices (n+1)).card) := by
  constructor
  · intro T hD q
    exact ⟨64*(q+1),fun n hn => density31_lower T hD q n hn⟩
  · exact ⟨periodic31,periodic31_dominates,fun q => ⟨64*(q+1),fun n hn => density31_upper q n hn⟩⟩

end TruncatedSquare.Proof.DensityThreeOne
#print axioms TruncatedSquare.Proof.DensityThreeOne.periodic31_dominates
#print axioms TruncatedSquare.Proof.DensityThreeOne.exact_density_one_eighth
