import PortGraphGeometry
namespace TruncatedSquare.DensityThreeTwoSpec
open TruncatedSquare.Geometry
open scoped BigOperators

-- A tower contributes 3 at its own vertex, 2 at distance one and
-- 1 at distance two. The nested graph balls count these levels.
def rawSignal (T : V → Bool) (u : V) : Nat :=
  (∑ v ∈ ball u 1, (T v).toNat) + (∑ v ∈ ball u 2, (T v).toNat) + (T u).toNat
def broadcast (T : V → Bool) : Prop := ∀ u, 2 ≤ rawSignal T u

def sourceCells (n : Nat) : Finset (Int × Int) :=
  ((Finset.range (2*n+1)).product (Finset.range (2*n+1))).image
    (fun p : Nat × Nat => ((p.1:Int)-n,(p.2:Int)-n))
def sourcePorts (c : Int × Int) : Finset V :=
  {⟨c.1,c.2,.N⟩,⟨c.1,c.2,.E⟩,⟨c.1,c.2,.S⟩,⟨c.1,c.2,.W⟩}
def sourceFaces (n : Nat) : Finset V :=
  ((sourceCells n).biUnion sourcePorts).filter
    (fun v => ((bridge v).x,(bridge v).y) ∈ sourceCells n)
def selected (T : V → Bool) (S : Finset V) : Nat :=
  (S.filter (fun v => T v = true)).card

-- The cofinal rational bounds q/(6(q+1)), (q+2)/(6(q+1))
-- characterize the optimum liminf and attainment of density 1/6.
-- n+1 avoids the degenerate zero-face window.
end TruncatedSquare.DensityThreeTwoSpec
