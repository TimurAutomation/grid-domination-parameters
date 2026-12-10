import DensityThreeTwoSpec
import DensityThreeTwoExact
namespace TruncatedSquare.DensityTwoTwo
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators

def rawSignal (T : V → Bool) (u : V) : Nat :=
  (T u).toNat + ∑ v ∈ ball u 1, (T v).toNat
def broadcast (T : V → Bool) : Prop := ∀ u, 2 ≤ rawSignal T u

theorem signal_exact (T : V → Bool) (u : V) :
    rawSignal T u = 2*(T u).toNat+(T (left u)).toNat+
      (T (right u)).toNat+(T (bridge u)).toNat := by
  rcases u with ⟨x,y,a⟩
  cases a <;> simp [rawSignal,ball,nbr,left,right,bridge,cw,ccw,Finset.sum_insert,
    show x+1 ≠ x by omega, show x-1 ≠ x by omega, show x ≠ x+1 by omega,
    show x ≠ x-1 by omega, show y+1 ≠ y by omega, show y-1 ≠ y by omega,
    show y ≠ y+1 by omega, show y ≠ y-1 by omega] <;> omega

theorem cell_lower (T : V → Bool) (h : broadcast T) (c : Cell) :
    2 ≤ k T c := by
  rcases c with ⟨x,y⟩
  have hn := h ⟨x,y,.N⟩
  have he := h ⟨x,y,.E⟩
  have hs := h ⟨x,y,.S⟩
  have hw := h ⟨x,y,.W⟩
  rw [signal_exact] at hn he hs hw
  simp only [left,right,cw,ccw,bridge] at hn he hs hw
  have bN : (T ⟨x,y+1,.S⟩).toNat ≤ 1 := by cases T ⟨x,y+1,.S⟩ <;> decide
  have bE : (T ⟨x+1,y,.W⟩).toNat ≤ 1 := by cases T ⟨x+1,y,.W⟩ <;> decide
  have bS : (T ⟨x,y-1,.N⟩).toNat ≤ 1 := by cases T ⟨x,y-1,.N⟩ <;> decide
  have bW : (T ⟨x-1,y,.E⟩).toNat ≤ 1 := by cases T ⟨x-1,y,.E⟩ <;> decide
  simp only [k,TruncatedSquare.Construction.DensityThreeTwo.count,bit_eq_toNat,Prod.fst,Prod.snd]
  cases hN : T ⟨x,y,.N⟩ <;> cases hE : T ⟨x,y,.E⟩ <;>
    cases hS : T ⟨x,y,.S⟩ <;> cases hW : T ⟨x,y,.W⟩ <;>
    simp [hN,hE,hS,hW] at * <;> omega

def witness (v : V) : Bool := decide (v.a = .N ∨ v.a = .S)
theorem witness_cover : broadcast witness := by
  intro u
  rw [signal_exact]
  rcases u with ⟨x,y,a⟩
  cases a <;> simp [witness,left,right,bridge,cw,ccw]
theorem witness_cell (c : Cell) : k witness c = 2 := by
  rcases c with ⟨x,y⟩
  rfl
theorem finite_lower (T : V → Bool) (h : broadcast T) (n : Nat) :
    2*(2*n+1)^2 ≤ towerCount T (vertices n) := by
  rw [tower_sum_eq, ← window_card]
  calc
    _ = ∑ _c ∈ window n, (2:Nat) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun c _ => cell_lower T h c)
theorem finite_upper (n : Nat) :
    towerCount witness (vertices n) = 2*(2*n+1)^2 := by
  rw [tower_sum_eq]
  simp [witness_cell,window_card,Nat.mul_comm]

theorem lower (T : V → Bool) (h : broadcast T) (q n : Nat)
    (hn : 8*(q+1) ≤ n) :
    q*(octagonVertices (n+1)).card ≤ 2*(q+1)*towerCount T (octagonVertices (n+1)) := by
  have hf := finite_lower T h n
  have hs := towerCount_mono T (inner_vertices_in_faces n)
  have hc := face_card_upper (n+1)
  have h1 := Nat.mul_le_mul_left q hc
  have h2 := Nat.mul_le_mul_left (2*(q+1)) (le_trans hf hs)
  have h3 := Nat.mul_le_mul_right (n+1) hn
  nlinarith only [h1,h2,h3]
theorem upper (q n : Nat) (hn : 8*(q+1) ≤ n) :
    2*(q+1)*towerCount witness (octagonVertices (n+1)) ≤
      (q+2)*(octagonVertices (n+1)).card := by
  have ht := towerCount_mono witness (faces_in_outer_vertices (n+1))
  rw [finite_upper] at ht
  have hc := face_card_lower n
  have h1 := Nat.mul_le_mul_left (2*(q+1)) ht
  have h2 := Nat.mul_le_mul_left (q+2) hc
  have h3 := Nat.mul_le_mul_right (n+1) hn
  nlinarith only [h1,h2,h3]

/-- Exact optimum liminf 1/2 and attaining witness in original source-face windows. -/
theorem main :
    (∀ T : V → Bool, broadcast T → ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
      q*(TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1)).card ≤
      2*(q+1)*TruncatedSquare.DensityThreeTwoSpec.selected T (TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1))) ∧
    (∃ T : V → Bool, broadcast T ∧ ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
      2*(q+1)*TruncatedSquare.DensityThreeTwoSpec.selected T (TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1)) ≤
      (q+2)*(TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1)).card) := by
  constructor
  · intro T h q
    exact ⟨8*(q+1),fun n hn => lower T h q n hn⟩
  · exact ⟨witness,witness_cover,fun q => ⟨8*(q+1),fun n hn => upper q n hn⟩⟩

end TruncatedSquare.DensityTwoTwo
#print axioms TruncatedSquare.DensityTwoTwo.signal_exact
#print axioms TruncatedSquare.DensityTwoTwo.cell_lower
#print axioms TruncatedSquare.DensityTwoTwo.main
