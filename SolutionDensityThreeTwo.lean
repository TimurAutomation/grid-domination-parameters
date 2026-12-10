import DensityThreeTwoSpec
import DensityThreeTwoExact
namespace TruncatedSquare.DensityThreeTwoSpec
open TruncatedSquare.Geometry
open scoped BigOperators

theorem clipping_equiv (T : V → Bool) :
    broadcast T ↔ (∀ u, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T u) := by
  constructor
  · intro h u
    by_cases hs : T u = true
    · have h1 : u ∈ ball u 1 := by simp [ball]
      have h2 : u ∈ ball u 2 := by
        change u ∈ ball u 1 ∪ (ball u 1).biUnion nbr
        exact Finset.mem_union.mpr (Or.inl h1)
      have hs1 : (T u).toNat ≤ ∑ v ∈ ball u 1, (T v).toNat :=
        Finset.single_le_sum (f := fun v => (T v).toNat) (fun _ _ => Nat.zero_le _) h1
      have hs2 : (T u).toNat ≤ ∑ v ∈ ball u 2, (T v).toNat :=
        Finset.single_le_sum (f := fun v => (T v).toNat) (fun _ _ => Nat.zero_le _) h2
      simp [hs] at hs1 hs2
      unfold TruncatedSquare.Construction.DensityThreeTwo.reception
      omega
    · have hfalse : T u = false := by cases h' : T u <;> simp_all
      have hh := h u
      simpa [rawSignal,TruncatedSquare.Construction.DensityThreeTwo.reception,hfalse] using hh
  · intro h u
    have hh := h u
    unfold rawSignal
    unfold TruncatedSquare.Construction.DensityThreeTwo.reception at hh
    omega

theorem main :
    (∀ T : V → Bool, broadcast T →
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        q*(sourceFaces (n+1)).card ≤ 6*(q+1)*selected T (sourceFaces (n+1))) ∧
    (∃ T : V → Bool, broadcast T ∧
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        6*(q+1)*selected T (sourceFaces (n+1)) ≤ (q+2)*(sourceFaces (n+1)).card) := by
  obtain ⟨hl,hu⟩ := TruncatedSquare.Proof.DensityThreeTwo.exact_density_one_sixth
  constructor
  · intro T h
    exact hl T ((clipping_equiv T).mp h)
  · obtain ⟨T,hd,hup⟩ := hu
    exact ⟨T,(clipping_equiv T).mpr hd,hup⟩

end TruncatedSquare.DensityThreeTwoSpec
#print axioms TruncatedSquare.DensityThreeTwoSpec.clipping_equiv
#print axioms TruncatedSquare.DensityThreeTwoSpec.main
