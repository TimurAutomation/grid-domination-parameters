import BallTransport
namespace TruncatedSquare.Proof.Capacity
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect TruncatedSquare.Proof.Shell
open scoped BigOperators

def cap (t r : Nat) : Nat :=
  ∑ s∈Finset.range t,if t-r≤s then ballCount s else 0

theorem cap_zero_left (r : Nat) : cap 0 r=0 := by simp [cap]
theorem cap_zero_right (t : Nat) : cap t 0=0 := by
  unfold cap
  apply Finset.sum_eq_zero
  intro s hs
  have h := Finset.mem_range.mp hs
  simp [show ¬t≤s by omega]

theorem cap_succ (t r : Nat) : cap (t+1) (r+1)=cap t r+ballCount t := by
  unfold cap
  rw [Finset.sum_range_succ]
  simp [Nat.sub_le]

theorem budget_exact (v : V) (t r : Nat) : budget v t r=cap t r := by
  induction t generalizing r with
  | zero => simp [budget,cap_zero_left]
  | succ t ih =>
    cases r with
    | zero => simp [budget,cap_zero_right]
    | succ r =>
      rw [budget,cap_succ,ih,all_ball_count,ball_closed_formula]

theorem finite_max_le (A : Finset V) (t r : Nat) : K A t r≤cap t r := by
  unfold K
  apply Finset.sup_le
  intro v hv
  rw [←budget_exact v]
  exact finite_budget_le A v t r

theorem cap_bound (t r : Nat) : cap (t+1) r≤r*ballCount t := by
  induction t generalizing r with
  | zero =>
    cases r with
    | zero => simp [cap_zero_right]
    | succ r =>
      rw [cap_succ,cap_zero_left,Nat.add_mul,Nat.one_mul]
      omega
  | succ t ih =>
    cases r with
    | zero => simp [cap_zero_right]
    | succ r =>
      rw [cap_succ,Nat.add_mul,Nat.one_mul]
      have h := ih r
      have hh := Nat.mul_le_mul_left r (le_of_lt (count_strict t))
      omega

theorem cap_strict (k s : Nat) : cap (k+2) (s+2)<(s+2)*ballCount (k+1) := by
  rw [show k+2=k+1+1 by omega,show s+2=s+1+1 by omega,cap_succ,Nat.add_mul,Nat.one_mul]
  have h := cap_bound k (s+1)
  have hh := Nat.mul_lt_mul_of_pos_left (count_strict k) (show 0<s+1 by omega)
  omega

theorem finite_budget_full (A : Finset V) (v : V) (t r : Nat)
    (h : ball v (t-1)⊆A) : finiteBudget A v t r=cap t r := by
  induction t generalizing r with
  | zero => simp [finiteBudget,cap_zero_left]
  | succ t ih =>
    cases r with
    | zero => simp [finiteBudget,cap_zero_right]
    | succ r =>
      have ht : ball v t⊆A := by simpa using h
      have hs := (ball_mono v (t-1) t (by omega)).trans ht
      rw [finiteBudget,cap_succ,ih r hs,Finset.inter_eq_right.mpr ht,all_ball_count,ball_closed_formula]

theorem finite_product_bounds (m n : Nat) (T : Finset V) (t r : Nat)
    (h : Covers (rectangle m n) T t r) :
    r*(4*m*n+2*m+2*n)≤K (rectangle m n) t r*T.card ∧
    K (rectangle m n) t r*T.card≤cap t r*T.card := by
  have hh := finite_lower (rectangle m n) T t r h
  rw [rectangle_card] at hh
  exact ⟨hh,Nat.mul_le_mul_right _ (finite_max_le _ _ _)⟩

end TruncatedSquare.Proof.Capacity
#print axioms TruncatedSquare.Proof.Capacity.budget_exact
#print axioms TruncatedSquare.Proof.Capacity.cap_strict
#print axioms TruncatedSquare.Proof.Capacity.finite_budget_full
#print axioms TruncatedSquare.Proof.Capacity.finite_product_bounds
