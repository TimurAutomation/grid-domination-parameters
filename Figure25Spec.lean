import Figure25Density
namespace TruncatedSquare.Proof.Tile
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Fig25

def faceApprox (T : V → Bool) (w h M : Nat) : Prop :=
  ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
    q*(4*w*h)*towerCount T (octagonVertices (n+1)) ≤
      q*M*(octagonVertices (n+1)).card+(octagonVertices (n+1)).card ∧
    q*M*(octagonVertices (n+1)).card ≤
      q*(4*w*h)*towerCount T (octagonVertices (n+1))+(octagonVertices (n+1)).card

theorem face_approx (T : V → Bool) (w h M : Nat) (hw : 0<w) (hh : 0<h)
    (hT : ∀ x y, rectSum T x y w h=M) : faceApprox T w h M := by
  intro q
  let C := 32*M+48*w*h*(w+h)
  refine ⟨q*C,?_⟩
  intro n hn
  have he := source_face_error T w h M hw hh hT n
  have hc := face_card_lower n
  have hsmall := Nat.mul_le_mul_right (n+1) hn
  have hnn : n*(n+1) ≤ 4*(2*n+1)^2 := by
    nlinarith
  have hb : q*C*(n+1) ≤ (octagonVertices (n+1)).card :=
    le_trans hsmall (le_trans hnn hc)
  have h1 := Nat.mul_le_mul_left q he.1
  have h2 := Nat.mul_le_mul_left q he.2
  change q*(32*M+48*w*h*(w+h))*(n+1) ≤ (octagonVertices (n+1)).card at hb
  constructor <;> nlinarith only [h1,h2,hb]

theorem P5_42_main :
    periodicCertificate 5 4 (-1) mask2 2 9 ∧
      faceApprox (selected 5 4 (-1) mask2) 5 4 9 :=
  ⟨P5_42_exact,face_approx _ _ _ _ (by decide) (by decide) tile2⟩
theorem P5_43_main :
    periodicCertificate 14 1 (-4) mask3 3 8 ∧
      faceApprox (selected 14 1 (-4) mask3) 14 1 8 :=
  ⟨P5_43_exact,face_approx _ _ _ _ (by decide) (by decide) tile3⟩
theorem P5_44_main :
    periodicCertificate 18 3 3 mask4 4 36 ∧
      faceApprox (selected 18 3 3 mask4) 18 3 36 :=
  ⟨P5_44_exact,face_approx _ _ _ _ (by decide) (by decide) tile4⟩
end TruncatedSquare.Proof.Tile
#print axioms TruncatedSquare.Proof.Tile.P5_42_main
#print axioms TruncatedSquare.Proof.Tile.P5_43_main
#print axioms TruncatedSquare.Proof.Tile.P5_44_main
