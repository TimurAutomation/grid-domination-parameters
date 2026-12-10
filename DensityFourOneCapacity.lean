import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace TruncatedSquare.Proof.DensityFourOneCapacity
open scoped BigOperators
variable {R C : Type} [DecidableEq R] [DecidableEq C]

def neighborhood (B : R→Finset C) (J : Finset R) : Finset C := J.biUnion B
def capacity (B : R→Finset C) (g : C→Nat) (J : Finset R) : Nat :=
  ∑ v∈neighborhood B J,g v
def degree (B : R→Finset C) (J : Finset R) (v : C) : Finset R :=
  J.filter (fun z => v∈B z)

theorem neighborhood_mono (B : R→Finset C) {J K : Finset R} (h : J⊆K) :
    neighborhood B J⊆neighborhood B K := by
  intro v hv
  obtain ⟨z,hz,hv'⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨z,h hz,hv'⟩

theorem degree_nonempty (B : R→Finset C) (J : Finset R) (v : C)
    (hv : v∈neighborhood B J) : (degree B J v).Nonempty := by
  obtain ⟨z,hz,hv'⟩ := Finset.mem_biUnion.mp hv
  exact ⟨z,Finset.mem_filter.mpr ⟨hz,hv'⟩⟩

/-- Every positive-capacity neighbor of an inclusion-minimal deficient set
has strictly smaller capacity than its number of adjacent representatives. -/
theorem minimal_degree (B : R→Finset C) (g : C→Nat) (J : Finset R)
    (hbad : capacity B g J<J.card)
    (hmin : ∀ K ⊂ J,K.card≤capacity B g K)
    (v : C) (hv : v∈neighborhood B J) :
    g v < (degree B J v).card := by
  classical
  let D := degree B J v
  let K := J \ D
  have hD : D⊆J := Finset.filter_subset _ _
  have hK : K⊆J := Finset.sdiff_subset
  have hn : D.Nonempty := degree_nonempty B J v hv
  have hstrict : K ⊂ J := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hK,?_⟩
    intro he
    obtain ⟨z,hz⟩ := hn
    have hh := hD hz
    have hmem : z∈K := by rw [he]; exact hh
    exact (Finset.mem_sdiff.mp hmem).2 hz
  have hvK : v∉neighborhood B K := by
    intro h
    obtain ⟨z,hz,hvz⟩ := Finset.mem_biUnion.mp h
    have hh := Finset.mem_sdiff.mp hz
    exact hh.2 (Finset.mem_filter.mpr ⟨hh.1,hvz⟩)
  have hs : insert v (neighborhood B K)⊆neighborhood B J := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hv
    · exact neighborhood_mono B hK hu
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le (g i))
  rw [Finset.sum_insert hvK] at hsum
  change g v+capacity B g K≤capacity B g J at hsum
  have hcard : K.card=J.card-D.card := Finset.card_sdiff_of_subset hD
  have hdle := Finset.card_le_card hD
  have hk := hmin K hstrict
  change g v<D.card
  omega

theorem capacity_of_no_minimal_deficit (B : R→Finset C) (g : C→Nat)
    (H : ∀ J : Finset R, capacity B g J<J.card →
      (∀ K ⊂ J,K.card≤capacity B g K) → False) :
    ∀ J : Finset R,J.card≤capacity B g J := by
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_contra hn
    exact H J (by omega) ih

end TruncatedSquare.Proof.DensityFourOneCapacity
#print axioms TruncatedSquare.Proof.DensityFourOneCapacity.minimal_degree
#print axioms TruncatedSquare.Proof.DensityFourOneCapacity.capacity_of_no_minimal_deficit
