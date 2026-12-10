import InfiniteDensity
import Figure25Spec
namespace TruncatedSquare.Proof.Infinite
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Metric TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Capacity TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Tile
open scoped BigOperators

def north (v : V) : Bool := decide (v.a=.N)
def witness (v : V) : V :=
  match v.a with
  | .N => v
  | .E => right v
  | .W => left v
  | .S => bridge v

theorem witness_selected (v : V) : north (witness v)=true := by
  rcases v with ⟨x,y,a⟩
  cases a <;> rfl

theorem witness_reach (v : V) : witness v∈ball v 1 := by
  rw [mem_ball]
  rcases v with ⟨x,y,a⟩
  cases a
  · exact Or.inl rfl
  · exact Or.inr ⟨_,rfl,Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨_,rfl,Or.inr (Or.inr rfl)⟩
  · exact Or.inr ⟨_,rfl,Or.inl rfl⟩

theorem north_covers : covers north 1 1 := by
  intro u
  unfold reception
  have hw := witness_reach u
  have hs : witness u∈(ball u 1).filter (fun v => north v=true) :=
    Finset.mem_filter.mpr ⟨hw,witness_selected u⟩
  have hb := Finset.single_le_sum (f:=fun v => signal v u (1+1)) (fun v _ => Nat.zero_le _) hs
  have hd := (distance_reach _ _ _).mp ((mem_ball _ _ _).mp hw)
  rw [signal_symm (witness u) u,distance_signal] at hb
  omega

theorem north_tile (x y : Int) : rectSum north x y 1 1=1 := by
  simp [rectSum,k,north,TruncatedSquare.Construction.DensityThreeTwo.count,TruncatedSquare.Construction.DensityThreeTwo.bit]

theorem cap_one (k : Nat) : cap (k+1) 1=ballCount k := by
  rw [cap_succ,cap_zero_right]
  simp

theorem P8_main :
    (∀ k T, covers T k 1 → ∀ q, ∃ N, ∀ n≥N,
      q*(octagonVertices (n+1)).card≤
      (q+1)*ballCount k*towerCount T (octagonVertices (n+1))) ∧
    (∃ T, covers T 1 1 ∧ faceApprox T 1 1 1) := by
  constructor
  · intro k T hT q
    refine ⟨16*(q+1)*(k+1),?_⟩
    intro n hn
    have hh := density_lower T k 1 hT q n hn
    simpa [cap_one] using hh
  · exact ⟨north,north_covers,face_approx north 1 1 1 (by decide) (by decide) north_tile⟩

end TruncatedSquare.Proof.Infinite
#print axioms TruncatedSquare.Proof.Infinite.P8_main
