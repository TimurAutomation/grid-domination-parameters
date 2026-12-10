import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! The directed credit transport, independent of coordinate representation.
A receiver slot maps to its unique source slot under the bridge involution.
This proves the finite global step rather than assuming a summed budget. -/
namespace TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators

theorem directed_transport {V : Type*} [DecidableEq V]
    (R S : Finset V) (b : V → V) (hb : Function.Injective b)
    (w : V → Nat) (hS : ∀ v ∈ R, b v ∈ S) :
    (∑ v ∈ R, w (b v)) ≤ ∑ v ∈ S, w v := by
  classical
  have hs : R.image b ⊆ S := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact hS v hv
  calc
    (∑ v ∈ R, w (b v)) = ∑ x ∈ R.image b, w x := by
      rw [Finset.sum_image (fun a _ c _ h => hb h)]
    _ ≤ ∑ x ∈ S, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

theorem local_to_global {C V : Type*} [DecidableEq C] [DecidableEq V]
    (E B : Finset C) (slots : C → Finset V) (b : V → V)
    (hb : Function.Injective b) (w : V → Nat) (k : C → Nat)
    (hdisj : ∀ c ∈ E, ∀ d ∈ E, c ≠ d → Disjoint (slots c) (slots d))
    (hlocal : ∀ c ∈ E, 2 ≤ ∑ v ∈ slots c, w (b v))
    (hreach : ∀ c ∈ E, ∀ v ∈ slots c, b v ∈ B.biUnion slots)
    (hemit : ∀ c ∈ B, (∑ v ∈ slots c, w v) ≤ k c + 2*(k c-1))
    (hBdisj : ∀ c ∈ B, ∀ d ∈ B, c ≠ d → Disjoint (slots c) (slots d)) :
    2 * E.card ≤ ∑ c ∈ B, (k c + 2*(k c-1)) := by
  classical
  calc
    2 * E.card = ∑ _c ∈ E, (2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ E, ∑ v ∈ slots c, w (b v) := Finset.sum_le_sum hlocal
    _ = ∑ v ∈ E.biUnion slots, w (b v) := by
      rw [Finset.sum_biUnion hdisj]
    _ ≤ ∑ v ∈ B.biUnion slots, w v := by
      apply directed_transport _ _ b hb w
      intro v hv
      obtain ⟨c,hc,hv⟩ := Finset.mem_biUnion.mp hv
      exact hreach c hc v hv
    _ = ∑ c ∈ B, ∑ v ∈ slots c, w v := by
      rw [Finset.sum_biUnion hBdisj]
    _ ≤ ∑ c ∈ B, (k c + 2*(k c-1)) := Finset.sum_le_sum hemit

theorem annulus_budget {C : Type*} [DecidableEq C]
    (A B : Finset C) (k : C → Nat) (hab : A ⊆ B)
    (hk : ∀ c ∈ B, k c ≤ 4) :
    (∑ c ∈ B, (k c + 2*(k c-1))) ≤
      (∑ c ∈ A, (k c + 2*(k c-1))) + 10*(B.card-A.card) := by
  classical
  let f : C → Nat := fun c => k c + 2*(k c-1)
  have hc : (B \ A).card = B.card - A.card := Finset.card_sdiff_of_subset hab
  have hbound : (∑ c ∈ B \ A, f c) ≤ ∑ _c ∈ B \ A, (10 : Nat) := by
    apply Finset.sum_le_sum
    intro c hc
    have hh := hk c (Finset.mem_sdiff.mp hc).1
    dsimp [f]
    omega
  have hsplit : (∑ c ∈ B \ A, f c) + ∑ c ∈ A, f c = ∑ c ∈ B, f c :=
    Finset.sum_sdiff hab
  have hconst : (∑ _c ∈ B \ A, (10 : Nat)) = 10*(B.card-A.card) := by
    simp [hc,Nat.mul_comm]
  change (∑ c ∈ B, f c) ≤ (∑ c ∈ A, f c) + _
  omega

end TruncatedSquare.Proof.DensityThreeTwo
#print axioms TruncatedSquare.Proof.DensityThreeTwo.directed_transport
#print axioms TruncatedSquare.Proof.DensityThreeTwo.local_to_global
#print axioms TruncatedSquare.Proof.DensityThreeTwo.annulus_budget
