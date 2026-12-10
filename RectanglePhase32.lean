import RectangleCollar
import MetricTransport
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Metric TruncatedSquare.Proof.Packing
open scoped BigOperators

def phase32 (j : Int) (v : V) : Bool := periodic (shift 0 j v)

theorem phase32_residue (j : Int) (v : V) :
    phase32 j v=residuePort ((v.y-v.x+j)%6) v.a := by
  unfold phase32 periodic
  simp only [shift,Int.add_zero]
  congr 1
  omega

theorem signal_shift (x y : Int) (v u : V) (t : Nat) :
    signal (shift x y v) (shift x y u) t=signal v u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : shift x y u∈ball (shift x y v) t ↔ u∈ball v t :=
      (mem_ball _ _ _).trans ((shift_equiv v u x y t).trans (mem_ball _ _ _).symm)
    change signal (shift x y v) (shift x y u) t+
      (if shift x y u∈ball (shift x y v) t then 1 else 0)=
      signal v u t+(if u∈ball v t then 1 else 0)
    rw [ih]
    by_cases h : u∈ball v t
    · simp [h,he.mpr h]
    · have h' : shift x y u∉ball (shift x y v) t := fun h'' => h (he.mp h'')
      simp [h,h']

def receive (T : V → Bool) (u : V) (k : Nat) : Nat :=
  ∑ v∈ball u k, if T v then signal v u (k+1) else 0

theorem receive_shift (T : V → Bool) (x y : Int) (u : V) (k : Nat) :
    receive T (shift x y u) k=receive (fun v => T (shift x y v)) u k := by
  unfold receive
  rw [ball_shift,Finset.sum_image]
  · simp only [signal_shift]
  · exact fun a _ b _ h => shift_injective x y h

theorem phase_translate (j x y : Int) (v : V) :
    phase32 j (shift x y v)=phase32 ((y-x+j)%6) v := by
  rw [phase32_residue,phase32_residue]
  simp only [shift]
  congr 1
  omega

theorem phase32_cover (j : Int) (u : V) : 2≤receive (phase32 j) u 2 := by
  rcases u with ⟨x,y,a⟩
  have he : shift x y ⟨0,0,a⟩=⟨x,y,a⟩ := by simp [shift]
  rw [←he,receive_shift]
  have hf : (fun v => phase32 j (shift x y v))=phase32 ((y-x+j)%6) :=
    funext (phase_translate j x y)
  rw [hf]
  have h : (y-x+j)%6=0 ∨ (y-x+j)%6=1 ∨ (y-x+j)%6=2 ∨
      (y-x+j)%6=3 ∨ (y-x+j)%6=4 ∨ (y-x+j)%6=5 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> cases a <;> decide +kernel

def phaseSet (A : Finset V) (j : Int) : Finset V := A.filter (fun v => phase32 j v=true)

theorem phase32_each (v : V) :
    (∑ j∈Finset.range 6,(phase32 j v).toNat)=1 := by
  rcases v with ⟨x,y,a⟩
  have he (j : Nat) : phase32 j ⟨x,y,a⟩=residuePort (((y-x)%6+(j:Int))%6) a := by
    rw [phase32_residue]
    congr 1
    change (y-x+(j:Int))%6=((y-x)%6+(j:Int))%6
    omega
  simp only [he,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  have h : (y-x)%6=0 ∨ (y-x)%6=1 ∨ (y-x)%6=2 ∨
      (y-x)%6=3 ∨ (y-x)%6=4 ∨ (y-x)%6=5 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> cases a <;> decide +kernel

theorem phase_card_sum (A : Finset V) (j : Int) :
    (phaseSet A j).card=∑ v∈A,(phase32 j v).toNat := by
  symm
  calc
    _ = ∑ v∈A,if phase32 j v=true then (1:Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      cases h : phase32 j v <;> simp [h]
    _ = _ := by rw [←Finset.sum_filter]; simp [phaseSet]

theorem phase_average32 (A : Finset V) :
    ∃ j∈Finset.range 6,6*(phaseSet A j).card≤A.card := by
  have ht : (∑ j∈Finset.range 6,(phaseSet A j).card)=A.card := by
    simp only [phase_card_sum]
    rw [Finset.sum_comm]
    simp [phase32_each]
  by_contra hn
  have hh : ∀ j∈Finset.range 6,A.card+1≤6*(phaseSet A j).card := by
    intro j hj
    by_contra h
    exact hn ⟨j,hj,by omega⟩
  have hs := Finset.sum_le_sum hh
  rw [←Finset.mul_sum,ht] at hs
  simp at hs <;> omega

theorem receive_restrict (T : V → Bool) (A : Finset V) (u : V) (k : Nat)
    (hA : ball u k⊆A) :
    receive T u k=∑ v∈A.filter (fun v => T v=true),signal v u (k+1) := by
  unfold receive
  have he : (∑ v∈A.filter (fun v => T v=true),signal v u (k+1)) =
      ∑ v∈A,if T v then signal v u (k+1) else 0 := by
    rw [Finset.sum_filter]
  rw [he]
  apply Finset.sum_subset hA
  intro v hv hn
  have hn' : u∉ball v k := fun h => hn (ball_symmetric v u k h)
  have hz : signal v u (k+1)=0 := by
    have hh := signal_support v u k
    by_contra h
    exact hn' (hh.mp (Nat.pos_of_ne_zero h))
  simp [hz]

theorem phase32_finite (m n : Nat) (j : Int) :
    ∀ u∈rectangle m n,2≤∑ v∈phaseSet (extension2 m n) j,signal v u 3 := by
  intro u hu
  have h := phase32_cover j u
  rw [receive_restrict (phase32 j) (extension2 m n) u 2 (ball_two_ext m n u hu)] at h
  exact h

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.phase32_cover
#print axioms TruncatedSquare.Proof.Rect.phase_average32
#print axioms TruncatedSquare.Proof.Rect.phase32_finite
