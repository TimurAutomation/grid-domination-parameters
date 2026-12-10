import DensityThreeTwoConcrete

namespace TruncatedSquare.Proof.DensityThreeTwo
open TruncatedSquare.Geometry
open scoped BigOperators

def vertices (n : Nat) : Finset V := (window n).biUnion slots
def octagonVertices (n : Nat) : Finset V :=
  (vertices n).filter (fun v => cell (bridge v) ∈ window n)
def towerCount (T : V → Bool) (S : Finset V) : Nat :=
  (S.filter (fun v => T v = true)).card

theorem tower_sum_eq (T : V → Bool) (n : Nat) :
    towerCount T (vertices n) = ∑ c ∈ window n, k T c := by
  have hs : (∑ v ∈ vertices n, TruncatedSquare.Construction.DensityThreeTwo.bit (T v)) =
      towerCount T (vertices n) := by
    unfold towerCount
    simp only [TruncatedSquare.Construction.DensityThreeTwo.bit]
    rw [← Finset.sum_filter]
    simp
  rw [← hs]
  unfold vertices
  rw [Finset.sum_biUnion (fun c _ d _ h => slots_disjoint c d h)]
  apply Finset.sum_congr rfl
  intro c _
  rw [sum_slots]
  rfl

theorem vertices_card (n : Nat) : (vertices n).card = 4*(2*n+1)^2 := by
  have hs : (∑ _v ∈ vertices n, (1:Nat)) =
      ∑ c ∈ window n, ∑ _v ∈ slots c, (1:Nat) := by
    unfold vertices
    rw [Finset.sum_biUnion (fun c _ d _ h => slots_disjoint c d h)]
  simp only [sum_slots] at hs
  simpa [window_card,Nat.mul_comm] using hs

theorem vertices_mono (n : Nat) : vertices n ⊆ vertices (n+1) := by
  intro v hv
  obtain ⟨c,hc,hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨c,window_mono n hc,hv⟩

theorem inner_vertices_in_faces (n : Nat) : vertices n ⊆ octagonVertices (n+1) := by
  intro v hv
  apply Finset.mem_filter.mpr
  refine ⟨vertices_mono n hv,?_⟩
  obtain ⟨c,hc,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨d,hd,hb⟩ := Finset.mem_biUnion.mp (bridge_window n c v hc hv)
  rw [(mem_slots _ _).mp hb]
  exact hd

theorem faces_in_outer_vertices (n : Nat) : octagonVertices n ⊆ vertices n :=
  Finset.filter_subset _ _

theorem towerCount_mono (T : V → Bool) {A B : Finset V} (h : A ⊆ B) :
    towerCount T A ≤ towerCount T B := by
  unfold towerCount
  apply Finset.card_le_card
  intro v hv
  have hh := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨h hh.1,hh.2⟩

theorem finite_face_bound (T : V → Bool)
    (hD : ∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v) (n : Nat) :
    2*(2*(n+1)+1)^2 ≤ 3*towerCount T (octagonVertices (n+1)) + 96*(n+1) := by
  have hb := finite_square_bound T hD n
  rw [← tower_sum_eq] at hb
  have hsub := towerCount_mono T (inner_vertices_in_faces n)
  have hc : (2*(n+1)+1)^2 = (2*n+1)^2+8*(n+1) := by ring
  omega

/-- Integer epsilon formulation of the unrestricted asymptotic lower
bound in the source face windows. The vertex denominator is bounded by
four times the enclosing cell count. For positive q this gives density
at least (1-1/(2q))/6 from index 96*q+1 onward. -/
theorem eventual_face_lower (T : V → Bool)
    (hD : ∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v)
    (q n : Nat) (hn : 96*q ≤ n) :
    2*q*(2*(n+1)+1)^2 ≤
      3*q*towerCount T (octagonVertices (n+1)) + (2*(n+1)+1)^2 := by
  have hh := Nat.mul_le_mul_left q (finite_face_bound T hD n)
  have h1 := Nat.mul_le_mul_right (n+1) hn
  have h2 : n*(n+1) ≤ (2*(n+1)+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ 3*q*towerCount T (octagonVertices (n+1)) + (96*q)*(n+1) := by
      simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
    _ ≤ _ := Nat.add_le_add_left (le_trans h1 h2) _

/-- The published periodic upper construction, not a new construction. -/
def residuePort (r : Int) (a : Port) : Bool :=
  decide ((r=0 ∧ a=.W) ∨ (r=2 ∧ a=.E) ∨ (r=3 ∧ a=.N) ∨ (r=5 ∧ a=.S))
def periodic (v : V) : Bool := residuePort ((v.y-v.x)%6) v.a

theorem periodic_shift_eq (x y : Int) (v : V) :
    periodic (shift x y v) = periodic (shift 0 ((y-x)%6) v) := by
  unfold periodic
  simp only [shift,Int.add_zero]
  have h : (v.y+y-(v.x+x))%6 = (v.y+(y-x)%6-v.x)%6 := by omega
  rw [h]

theorem periodic_dominates (v : V) : 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception periodic v := by
  rcases v with ⟨x,y,a⟩
  rw [TruncatedSquare.Construction.DensityThreeTwo.reception_shift periodic x y a]
  have hf : (fun v => periodic (shift x y v)) =
      (fun v => periodic (shift 0 ((y-x)%6) v)) := funext (periodic_shift_eq x y)
  rw [hf,← TruncatedSquare.Construction.DensityThreeTwo.reception_shift periodic 0 ((y-x)%6) a]
  have h : (y-x)%6=0 ∨ (y-x)%6=1 ∨ (y-x)%6=2 ∨ (y-x)%6=3 ∨
      (y-x)%6=4 ∨ (y-x)%6=5 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> cases a <;> decide

theorem periodic_cell_count (x y : Int) :
    k periodic (x,y) = if (y-x)%6=0 ∨ (y-x)%6=2 ∨ (y-x)%6=3 ∨ (y-x)%6=5 then 1 else 0 := by
  have h : (y-x)%6=0 ∨ (y-x)%6=1 ∨ (y-x)%6=2 ∨ (y-x)%6=3 ∨
      (y-x)%6=4 ∨ (y-x)%6=5 := by omega
  rcases h with h|h|h|h|h|h <;>
    simp [k,periodic,residuePort,TruncatedSquare.Construction.DensityThreeTwo.count,TruncatedSquare.Construction.DensityThreeTwo.bit,h]

theorem periodic_six_cells (x y : Int) :
    (∑ j ∈ Finset.range 6, k periodic (x,y+(j:Int))) = 4 := by
  have h : (y-x)%6=0 ∨ (y-x)%6=1 ∨ (y-x)%6=2 ∨ (y-x)%6=3 ∨
      (y-x)%6=4 ∨ (y-x)%6=5 := by omega
  have hm (j : Nat) : (y+(j:Int)-x)%6 = ((y-x)%6+(j:Int))%6 := by omega
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,periodic_cell_count,hm]
  rcases h with h|h|h|h|h|h <;> norm_num [h]

end TruncatedSquare.Proof.DensityThreeTwo
#print axioms TruncatedSquare.Proof.DensityThreeTwo.finite_face_bound
#print axioms TruncatedSquare.Proof.DensityThreeTwo.eventual_face_lower
#print axioms TruncatedSquare.Proof.DensityThreeTwo.periodic_dominates
#print axioms TruncatedSquare.Proof.DensityThreeTwo.periodic_six_cells
