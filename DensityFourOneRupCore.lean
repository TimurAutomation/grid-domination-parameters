import Mathlib.Data.List.Basic
namespace TruncatedSquare.Proof.DensityFourOneRup

def literal (a : Nat → Bool) (x : Nat × Bool) : Prop :=
  a x.1 = x.2
def clause (a : Nat → Bool) : List (Nat × Bool) → Prop
  | [] => False
  | x :: xs => literal a x ∨ clause a xs

end TruncatedSquare.Proof.DensityFourOneRup
