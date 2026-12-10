import DensityThreeOneSpec
namespace TruncatedSquare.DensityThreeOneSpec
open TruncatedSquare.Geometry
open TruncatedSquare.DensityThreeTwoSpec (sourceFaces selected)
-- Original unrestricted (3,1) broadcast density is exactly one eighth.
-- Independent statement oracle; Solution does not import this file.
theorem main :
    (∀ T : V → Bool, broadcast T →
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        q*(sourceFaces (n+1)).card ≤ 8*(q+1)*selected T (sourceFaces (n+1))) ∧
    (∃ T : V → Bool, broadcast T ∧
      ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
        8*(q+1)*selected T (sourceFaces (n+1)) ≤ (q+3)*(sourceFaces (n+1)).card) := by
  sorry
end TruncatedSquare.DensityThreeOneSpec
