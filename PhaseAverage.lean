import RectanglePhase32
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry
open scoped BigOperators

def phaseFilter {A : Type} [DecidableEq A] (T : Nat → A → Bool) (S : Finset A) (j : Nat) :=
  S.filter (fun v => T j v=true)

theorem phase_filter_card {A : Type} [DecidableEq A] (T : Nat → A → Bool) (S : Finset A) (j : Nat) :
    (phaseFilter T S j).card=∑ v∈S,(T j v).toNat := by
  symm
  calc
    _ = ∑ v∈S,if T j v=true then (1:Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      cases h : T j v <;> simp [h]
    _ = _ := by rw [←Finset.sum_filter]; simp [phaseFilter]

/-- A finite collection of phases with at most c hits at every point
has a phase of size at most c*|S|/p. No geometry hypothesis. -/
theorem phase_average {A : Type} [DecidableEq A] (T : Nat → A → Bool)
    (S : Finset A) (p c : Nat) (hp : 0<p)
    (h : ∀ v∈S,(∑ j∈Finset.range p,(T j v).toNat)≤c) :
    ∃ j∈Finset.range p,p*(phaseFilter T S j).card≤c*S.card := by
  have ht : (∑ j∈Finset.range p,(phaseFilter T S j).card)≤c*S.card := by
    simp only [phase_filter_card]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ v∈S,c := Finset.sum_le_sum h
      _ = _ := by simp [Nat.mul_comm]
  by_contra hn
  have hh : ∀ j∈Finset.range p,c*S.card+1≤p*(phaseFilter T S j).card := by
    intro j hj
    by_contra h'
    exact hn ⟨j,hj,by omega⟩
  have hs := Finset.sum_le_sum hh
  rw [←Finset.mul_sum] at hs
  have he : (∑ _j∈Finset.range p,(c*S.card+1))=p*(c*S.card+1) := by simp
  rw [he] at hs
  have hmul := Nat.mul_le_mul_left p ht
  rw [Nat.mul_add,Nat.mul_one] at hs
  omega

theorem phase_average32_reuse (S : Finset V) :
    ∃ j∈Finset.range 6,6*(phaseSet S j).card≤S.card := by
  obtain ⟨j,hj,hc⟩ := phase_average (fun j v => phase32 j v) S 6 1 (by decide)
    (fun v _ => le_of_eq (phase32_each v))
  exact ⟨j,hj,by simpa [phaseFilter,phaseSet] using hc⟩
end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.phase_average
#print axioms TruncatedSquare.Proof.Rect.phase_average32_reuse
