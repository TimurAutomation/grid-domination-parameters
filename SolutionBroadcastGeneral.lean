import RadiusSpec
import CapacityTargets
import CapacitySpec
import Figure25Spec
import DensityTwoTwoExact
import RectangleStrengthTwoDemandOne
import RectangleC2
import RectangleStrengthThreeDemandTwo
import RectangleC3
import InfiniteBroadcastDensity
import RectangleBudget
import InfiniteDensity

namespace TruncatedSquare.Proof.IndependentGeneral
open scoped BigOperators
section
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric TruncatedSquare.Proof.Rect TruncatedSquare.Proof.Radius
theorem rectangleRadiusSingleton (m n t r : Nat) (hm : 0<m) (hmn : m≤n) (hr : 0<r) :
    (∃ u∈rectangle m n,∀ v∈rectangle m n,(distance u v:Int)≤radiusValue m n) ∧
    (∀ u∈rectangle m n,∃ v∈rectangle m n,radiusValue m n≤(distance u v:Int)) ∧
    ((∃ T : Finset V,Covers (rectangle m n) T t r ∧ T.card=1) ↔
      (r:Int)+radiusValue m n≤(t:Int)) ∧ ¬Covers (rectangle m n) ∅ t r := by
  exact TruncatedSquare.Proof.Radius.P2_main m n t r hm hmn hr
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Capacity
theorem rectangleShellAndBallCounts (m n : Nat) (hm : 0<m) (hn : 0<n) :
    let N := 4*m*n+2*m+2*n
    (∀ k r T, Covers (rectangle m n) T (k+1) (r+1) →
      ⌈((r+1:Nat):ℚ)*N/cap (k+1) (r+1)⌉≤(T.card:Int)) ∧
    (∀ k s, (N:ℚ)/ballCount (k+1)<((s+2:Nat):ℚ)*N/cap (k+2) (s+2)) ∧
    (∀ k s, N*((s+2)*ballCount (k+1)-cap (k+2) (s+2))≥cap (k+2) (s+2)*ballCount (k+1) →
      ⌈(N:ℚ)/ballCount (k+1)⌉<⌈((s+2:Nat):ℚ)*N/cap (k+2) (s+2)⌉) := by
  exact TruncatedSquare.Proof.Capacity.Q3_original m n hm hn
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Metric TruncatedSquare.Proof.Capacity
theorem clippedReceptionCapacity (m n k r : Nat) (hm : 0<m) (hn : 0<n) :
    (∀ v, (ball v k).card=(4*k*k+4*k+5)/3) ∧
    (∀ v, budget v (k+1) (r+1)=cap (k+1) (r+1)) ∧
    (∀ T, Covers (rectangle m n) T (k+1) (r+1) ↔
      T⊆rectangle m n ∧ ∀ u∈rectangle m n,r+1≤∑ v∈T,intrinsicSignal m n v u (k+1)) ∧
    (∀ T, Covers (rectangle m n) T (k+1) (r+1) →
      ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/cap (k+1) (r+1)⌉
        ≤ ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/K (rectangle m n) (k+1) (r+1)⌉ ∧
      ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/K (rectangle m n) (k+1) (r+1)⌉≤(T.card:Int)) ∧
    (2*k+2≤m → 2*k+2≤n → K (rectangle m n) (k+1) (r+1)=cap (k+1) (r+1)) := by
  exact TruncatedSquare.Proof.Capacity.Q4_main m n k r hm hn
end

section
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Fig25 TruncatedSquare.Proof.Tile
theorem periodicFourTwo : periodicCertificate 5 4 (-1) mask2 2 9 ∧ faceApprox (selected 5 4 (-1) mask2) 5 4 9 := by
  exact TruncatedSquare.Proof.Tile.P5_42_main
end

section
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Fig25 TruncatedSquare.Proof.Tile
theorem periodicFourThree : periodicCertificate 14 1 (-4) mask3 3 8 ∧ faceApprox (selected 14 1 (-4) mask3) 14 1 8 := by
  exact TruncatedSquare.Proof.Tile.P5_43_main
end

section
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Fig25 TruncatedSquare.Proof.Tile
theorem periodicFourFour : periodicCertificate 18 3 (3) mask4 4 36 ∧ faceApprox (selected 18 3 (3) mask4) 18 3 36 := by
  exact TruncatedSquare.Proof.Tile.P5_44_main
end

section
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo
theorem DensityTwoTwo : (∀ T : V → Bool, (∀ u,2≤(T u).toNat+∑ v∈ball u 1,(T v).toNat) → ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
      q*(TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1)).card ≤
      2*(q+1)*TruncatedSquare.DensityThreeTwoSpec.selected T (TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1))) ∧
    (∃ T : V → Bool, (∀ u,2≤(T u).toNat+∑ v∈ball u 1,(T v).toNat) ∧ ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N,
      2*(q+1)*TruncatedSquare.DensityThreeTwoSpec.selected T (TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1)) ≤
      (q+2)*(TruncatedSquare.DensityThreeTwoSpec.sourceFaces (n+1)).card) := by
  exact TruncatedSquare.DensityTwoTwo.main
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect
theorem rectangleTwoOneUpper (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V, T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 2) ∧ T.card=m*n+m+n := by
  exact TruncatedSquare.Proof.Rect.P7_21_main m n hm hn
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect
theorem rectangleThreeOneUpper (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      8*T.card≤4*m*n+2*m+2*n+2*(2*(m+n+2))) ∧
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      2*T.card≤(m+1)*(n+1)) := by
  exact TruncatedSquare.Proof.Rect.P7_31_main m n hm hn
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect
theorem rectangleThreeTwoUpper (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,2≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      6*T.card≤4*m*n+2*m+2*n+2*(2*(m+n+2))) ∧
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,2≤∑ v∈T,intrinsicSignal m n v u 3) ∧ T.card=m*n+m+n) ∧
    (4<m*n → 4*m*n+2*m+2*n+2*(2*(m+n+2))<6*(m*n+m+n)) := by
  exact TruncatedSquare.Proof.Rect.P7_32_main m n hm hn
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect
theorem rectangleFourOneUpper (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 4) ∧
      12*T.card≤4*m*n+2*m+2*n+4*(2*(m+n+2))) ∧
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 4) ∧
      T.card≤min ((n/2+1)*((m+1)/2+1)) ((m/2+1)*((n+1)/2+1))) := by
  exact TruncatedSquare.Proof.Rect.P7_41_main m n hm hn
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Metric TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Capacity TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Tile TruncatedSquare.Proof.Infinite
theorem infiniteDensityBounds : (∀ k T, covers T k 1 → ∀ q, ∃ N, ∀ n≥N,
      q*(octagonVertices (n+1)).card≤
      (q+1)*ballCount k*towerCount T (octagonVertices (n+1))) ∧
    (∃ T, covers T 1 1 ∧ faceApprox T 1 1 1) := by
  exact TruncatedSquare.Proof.Infinite.P8_main
end

section
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Packing TruncatedSquare.Proof.Rect
theorem finiteRectangleFeasibility (m n : Nat) (hm : 0<m) (hn : 0<n) (k r : Nat) :
    (∀ T, Covers (rectangle m n) T (k+1) r ↔
      T⊆rectangle m n ∧ ∀ u∈rectangle m n,r≤∑ v∈T,intrinsicSignal m n v u (k+1)) ∧
    (∀ v, v∈removable (rectangle m n) (k+1) r ↔ v∈rectangle m n ∧
      ∀ u∈rectangle m n,r≤(∑ z∈rectangle m n,signal z u (k+1))-signal v u (k+1)) ∧
    (let A := rectangle m n
     let N := 4*m*n+2*m+2*n
     let t := k+1
     let L := removable A t r
     ((∃ T,Covers A T t r) ↔ ∀ u∈A,r≤∑ v∈A,signal v u t) ∧
     (∀ T,Covers A T t r → r*N≤K A t r*T.card) ∧
     (L=∅ → ∀ T,Covers A T t r → T=A) ∧
     ((∀ u∈A,r≤∑ v∈A,signal v u t) →
       ∃ T,Covers A T t r ∧ L.card≤conflictSize L k*(N-T.card)) ∧
     (L.Nonempty → 0<conflictSize L k)) := by
  exact TruncatedSquare.Proof.Rect.P9_original m n hm hn k r
end

section
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Capacity TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Infinite
theorem infiniteCapacityFeasibility (k r : Nat) :
    ((∃ T, covers T k r) ↔ r≤cap (k+1) (k+1)) ∧
    (∀ T, covers T k r → ∀ q, ∃ N, ∀ n≥N,
      q*r*(octagonVertices (n+1)).card ≤
      (q+1)*cap (k+1) r*towerCount T (octagonVertices (n+1))) ∧
    (∀ s j, (1:ℚ)/ballCount (s+1)<((j+2:Nat):ℚ)/cap (s+2) (j+2)) ∧
    ((∃ T, covers T 0 r) ↔ r≤1) := by
  exact TruncatedSquare.Proof.Infinite.P10_main k r
end
end TruncatedSquare.Proof.IndependentGeneral
#print axioms TruncatedSquare.Proof.IndependentGeneral.rectangleRadiusSingleton
#print axioms TruncatedSquare.Proof.IndependentGeneral.rectangleShellAndBallCounts
#print axioms TruncatedSquare.Proof.IndependentGeneral.clippedReceptionCapacity
#print axioms TruncatedSquare.Proof.IndependentGeneral.periodicFourTwo
#print axioms TruncatedSquare.Proof.IndependentGeneral.periodicFourThree
#print axioms TruncatedSquare.Proof.IndependentGeneral.periodicFourFour
#print axioms TruncatedSquare.Proof.IndependentGeneral.DensityTwoTwo
#print axioms TruncatedSquare.Proof.IndependentGeneral.rectangleTwoOneUpper
#print axioms TruncatedSquare.Proof.IndependentGeneral.rectangleThreeOneUpper
#print axioms TruncatedSquare.Proof.IndependentGeneral.rectangleThreeTwoUpper
#print axioms TruncatedSquare.Proof.IndependentGeneral.rectangleFourOneUpper
#print axioms TruncatedSquare.Proof.IndependentGeneral.infiniteDensityBounds
#print axioms TruncatedSquare.Proof.IndependentGeneral.finiteRectangleFeasibility
#print axioms TruncatedSquare.Proof.IndependentGeneral.infiniteCapacityFeasibility
