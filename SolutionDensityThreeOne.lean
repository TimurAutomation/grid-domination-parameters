import DensityThreeOneSpec
import DensityThreeOneExact
namespace TruncatedSquare.DensityThreeOneSpec
open TruncatedSquare.Geometry
open TruncatedSquare.DensityThreeTwoSpec (rawSignal sourceFaces selected)
open scoped BigOperators

theorem clipping_equiv (T : V → Bool) :
    broadcast T ↔ TruncatedSquare.Proof.DensityThreeOne.dominates T := by
  constructor
  · intro h u
    by_cases hs : T u = true
    · have h1 : u ∈ ball u 1 := by simp [ball]
      have hsum : (T u).toNat ≤ ∑ v ∈ ball u 1, (T v).toNat :=
        Finset.single_le_sum (f := fun v => (T v).toNat) (fun _ _ => Nat.zero_le _) h1
      simp [hs] at hsum
      unfold TruncatedSquare.Construction.DensityThreeTwo.reception
      omega
    · have hf : T u = false := by cases h' : T u <;> simp_all
      have hh := h u
      simpa [rawSignal,TruncatedSquare.Construction.DensityThreeTwo.reception,hf] using hh
  · intro h u
    have hh := h u
    unfold rawSignal
    unfold TruncatedSquare.Construction.DensityThreeTwo.reception at hh
    omega

theorem main :
    (∀ T : V → Bool, broadcast T →
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        q*(sourceFaces (n+1)).card ≤ 8*(q+1)*selected T (sourceFaces (n+1))) ∧
    (∃ T : V → Bool, broadcast T ∧
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        8*(q+1)*selected T (sourceFaces (n+1)) ≤ (q+2)*(sourceFaces (n+1)).card) := by
  obtain ⟨hl,hu⟩ := TruncatedSquare.Proof.DensityThreeOne.exact_density_one_eighth
  constructor
  · intro T h
    exact hl T ((clipping_equiv T).mp h)
  · obtain ⟨T,hd,hup⟩ := hu
    exact ⟨T,(clipping_equiv T).mpr hd,hup⟩

end TruncatedSquare.DensityThreeOneSpec
#print axioms TruncatedSquare.DensityThreeOneSpec.clipping_equiv
#print axioms TruncatedSquare.DensityThreeOneSpec.main
