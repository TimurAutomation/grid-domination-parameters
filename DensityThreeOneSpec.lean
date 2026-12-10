import DensityThreeTwoSpec
namespace TruncatedSquare.DensityThreeOneSpec
open TruncatedSquare.Geometry
open TruncatedSquare.DensityThreeTwoSpec

/-- Original (3,1) broadcast: raw signal at each vertex at least one.
The source face windows and tower counts are shared with density (3,2). -/
def broadcast (T : V → Bool) : Prop := ∀ u, 1 ≤ rawSignal T u

end TruncatedSquare.DensityThreeOneSpec
