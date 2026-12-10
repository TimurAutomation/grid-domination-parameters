import RectangleC2
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget
open scoped BigOperators

def transposePort : Port → Port
  | .N => .E | .E => .N | .S => .W | .W => .S
def c3mask (x y : Int) (a : Port) : Bool :=
  decide ((x=0 ∧ y=0 ∧ a=.E) ∨ (x=1 ∧ y=2 ∧ a=.W))
def c3 (swap : Bool) (a b : Int) (v : V) : Bool :=
  if swap then c3mask ((v.y+a)%2) ((v.x+b)%4) (transposePort v.a)
  else c3mask ((v.x+a)%2) ((v.y+b)%4) v.a
def phase41 (j : Nat) (v : V) : Bool :=
  c3 (decide (8≤j)) (j%2:Nat) (j/2%4:Nat) v

theorem c3_translate (swap : Bool) (x y a b : Int) (v : V) :
    c3 swap a b (shift x y v)=
    c3 swap (((if swap then y else x)+a)%2) (((if swap then x else y)+b)%4) v := by
  cases swap <;> simp only [c3, Bool.false_eq_true,if_false,if_true,shift]
  all_goals congr 1 <;> omega

theorem c3_cover (swap : Bool) (a b : Int) (u : V) : 1≤receive (c3 swap a b) u 3 := by
  rcases u with ⟨x,y,p⟩
  have he : shift x y ⟨0,0,p⟩=⟨x,y,p⟩ := by simp [shift]
  rw [←he,receive_shift]
  let X := ((if swap then y else x)+a)%2
  let Y := ((if swap then x else y)+b)%4
  have hf : (fun v => c3 swap a b (shift x y v))=c3 swap X Y :=
    funext (c3_translate swap x y a b)
  rw [hf]
  have hx : X=0 ∨ X=1 := by dsimp [X]; omega
  have hy : Y=0 ∨ Y=1 ∨ Y=2 ∨ Y=3 := by dsimp [Y]; omega
  rcases hx with hx|hx <;> rcases hy with hy|hy|hy|hy <;> rw [hx,hy] <;> cases swap <;> cases p <;> decide +kernel

theorem phase41_each (v : V) :
    (∑ j∈Finset.range 16,(phase41 j v).toNat)=1 := by
  rcases v with ⟨x,y,a⟩
  have he (j : Nat) : phase41 j ⟨x,y,a⟩=
      phase41 j ⟨x%4,y%4,a⟩ := by
    unfold phase41 c3
    split_ifs <;> congr 1 <;> dsimp <;> omega
  simp only [he]
  have hx : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  have hy : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases hx with hx|hx|hx|hx <;> rcases hy with hy|hy|hy|hy <;> rw [hx,hy] <;> cases a <;> decide +kernel

theorem P7_41_phase_bound (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 4) ∧
      16*T.card≤4*m*n+2*m+2*n+4*(2*(m+n+2)) := by
  obtain ⟨j,hj,hc⟩ := phase_average phase41 (extension3 m n) 16 1 (by decide)
    (fun v _ => le_of_eq (phase41_each v))
  let A := phaseFilter phase41 (extension3 m n) j
  let T := A.image (project m n)
  have hA : ∀ u∈rectangle m n,1≤∑ v∈A,signal v u 4 := by
    intro u hu
    have h : 1≤receive (phase41 j) u 3 := c3_cover _ _ _ _
    rw [receive_restrict (phase41 j) (extension3 m n) u 3 (ball_three_ext m n u hu)] at h
    exact h
  obtain ⟨hC,hT⟩ := project_cover_one m n hm hn A 4 hA
  have he := (covers_intrinsic m n hm hn T 4 1).mp hC
  refine ⟨T,he.1,he.2,?_⟩
  have hB := ext3_card m n
  rw [rectangle_card] at hB
  have hmul := Nat.mul_le_mul_left 16 hT
  exact le_trans hmul (le_trans hc (by simpa [boundaryCount] using hB))

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.c3_cover
#print axioms TruncatedSquare.Proof.Rect.phase41_each
#print axioms TruncatedSquare.Proof.Rect.P7_41_phase_bound
