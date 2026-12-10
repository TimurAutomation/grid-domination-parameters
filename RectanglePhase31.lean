import PhaseAverage
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Metric
open scoped BigOperators

-- Exact prior C2 mask and its half-turn, not a new periodic construction.
def c2mask (rev : Bool) (x y : Int) (a : Port) : Bool :=
  if rev then decide ((x=0 ∧ y=1 ∧ a=.W) ∨ (x=1 ∧ y=0 ∧ a=.S))
  else decide ((x=0 ∧ y=1 ∧ a=.E) ∨ (x=1 ∧ y=0 ∧ a=.N))
def c2 (rev : Bool) (x y : Int) (v : V) : Bool :=
  c2mask rev ((v.x+x)%2) ((v.y+y)%2) v.a
def phase31 (j : Nat) (v : V) : Bool :=
  c2 (decide (4≤j)) (j%2:Nat) (j/2%2:Nat) v

theorem c2_translate (rev : Bool) (x y a b : Int) (v : V) :
    c2 rev a b (shift x y v)=c2 rev ((x+a)%2) ((y+b)%2) v := by
  unfold c2
  simp only [shift]
  have hx : (v.x+x+a)%2=(v.x+(x+a)%2)%2 := by omega
  have hy : (v.y+y+b)%2=(v.y+(y+b)%2)%2 := by omega
  rw [hx,hy]

theorem c2_cover (rev : Bool) (a b : Int) (u : V) : 1≤receive (c2 rev a b) u 2 := by
  rcases u with ⟨x,y,p⟩
  have he : shift x y ⟨0,0,p⟩=⟨x,y,p⟩ := by simp [shift]
  rw [←he,receive_shift]
  have hf : (fun v => c2 rev a b (shift x y v))=c2 rev ((x+a)%2) ((y+b)%2) :=
    funext (c2_translate rev x y a b)
  rw [hf]
  have hx : (x+a)%2=0 ∨ (x+a)%2=1 := by omega
  have hy : (y+b)%2=0 ∨ (y+b)%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] <;> cases rev <;> cases p <;> decide +kernel

theorem phase31_each (v : V) :
    (∑ j∈Finset.range 8,(phase31 j v).toNat)=1 := by
  rcases v with ⟨x,y,a⟩
  have he (j : Nat) : phase31 j ⟨x,y,a⟩=
      c2mask (decide (4≤j)) (((x%2)+(j%2:Nat))%2) (((y%2)+(j/2%2:Nat))%2) a := by
    unfold phase31 c2
    congr 1 <;> dsimp <;> omega
  simp only [he,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] <;> cases a <;> decide +kernel

theorem P7_31_phase_bound (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      8*T.card≤4*m*n+2*m+2*n+2*(2*(m+n+2)) := by
  obtain ⟨j,hj,hc⟩ := phase_average phase31 (extension2 m n) 8 1 (by decide)
    (fun v _ => le_of_eq (phase31_each v))
  let A := phaseFilter phase31 (extension2 m n) j
  let T := A.image (project m n)
  have hA : ∀ u∈rectangle m n,1≤∑ v∈A,signal v u 3 := by
    intro u hu
    have h : 1≤receive (phase31 j) u 2 := c2_cover _ _ _ _
    rw [receive_restrict (phase31 j) (extension2 m n) u 2 (ball_two_ext m n u hu)] at h
    exact h
  obtain ⟨hC,hT⟩ := project_cover_one m n hm hn A 3 hA
  have he := (covers_intrinsic m n hm hn T 3 1).mp hC
  refine ⟨T,he.1,he.2,?_⟩
  have hB := ext2_card m n
  rw [rectangle_card] at hB
  have hmul := Nat.mul_le_mul_left 8 hT
  exact le_trans hmul (le_trans hc (by simpa [boundaryCount] using hB))

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.c2_cover
#print axioms TruncatedSquare.Proof.Rect.phase31_each
#print axioms TruncatedSquare.Proof.Rect.P7_31_phase_bound
