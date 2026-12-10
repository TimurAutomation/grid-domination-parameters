import DensityThreeTwoSpec
namespace TruncatedSquare.DensityThreeTwoSpec
open TruncatedSquare.Geometry
theorem main :
    (∀ T : V → Bool, broadcast T →
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        q*(sourceFaces (n+1)).card ≤ 6*(q+1)*selected T (sourceFaces (n+1))) ∧
    (∃ T : V → Bool, broadcast T ∧
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        6*(q+1)*selected T (sourceFaces (n+1)) ≤ (q+2)*(sourceFaces (n+1)).card) := by
  sorry -- intentional statement oracle; never imported into Solution
end TruncatedSquare.DensityThreeTwoSpec
