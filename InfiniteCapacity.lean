import CapacitySpec
import DensityThreeTwoExact
namespace TruncatedSquare.Proof.Infinite
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Packing TruncatedSquare.Proof.Capacity TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Metric TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators

def reception (T : V → Bool) (u : V) (k : Nat) : Nat :=
  ∑ v∈(ball u k).filter (fun v => T v=true),signal v u (k+1)

def covers (T : V → Bool) (k r : Nat) : Prop := ∀ u, r≤reception T u k

theorem signal_symm (u v : V) (t : Nat) : signal u v t=signal v u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : v∈ball u t ↔ u∈ball v t :=
      ⟨ball_symmetric _ _ _,ball_symmetric _ _ _⟩
    simp [signal,ih,h]

theorem reception_le_full (T : V → Bool) (u : V) (k : Nat) :
    reception T u k≤cap (k+1) (k+1) := by
  unfold reception
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun v => T v=true) (ball u k))
    (fun v _ _ => Nat.zero_le (signal v u (k+1)))
  apply le_trans h
  have he : (∑ v∈ball u k,signal v u (k+1)) =
      ∑ v∈ball u k,min (k+1) (signal u v (k+1)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [signal_symm v u, distance_signal]
    omega
  have hf := finite_budget_full (ball u k) u (k+1) (k+1) (by simp)
  rw [he]
  exact le_of_eq ((TruncatedSquare.Proof.Rect.finite_budget_eq (ball u k) u (k+1) (k+1)).symm.trans hf)

theorem full_reception (u : V) (k : Nat) :
    reception (fun _ => true) u k=cap (k+1) (k+1) := by
  unfold reception
  simp only [Finset.filter_true]
  have he : (∑ v∈ball u k,signal v u (k+1)) =
      ∑ v∈ball u k,min (k+1) (signal u v (k+1)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [signal_symm v u,distance_signal]
    omega
  have hf := finite_budget_full (ball u k) u (k+1) (k+1) (by simp)
  rw [he]
  exact (TruncatedSquare.Proof.Rect.finite_budget_eq (ball u k) u (k+1) (k+1)).symm.trans hf

theorem feasible_iff (k r : Nat) :
    (∃ T, covers T k r) ↔ r≤cap (k+1) (k+1) := by
  constructor
  · rintro ⟨T,hT⟩
    exact (hT TruncatedSquare.Proof.Metric.root).trans (reception_le_full _ _ _)
  · intro h
    exact ⟨fun _ => true,fun u => by rw [full_reception]; exact h⟩

theorem mem_vertices (v : V) (n : Nat) : v∈vertices n ↔
    -(n:Int)≤v.x ∧ v.x≤n ∧ -(n:Int)≤v.y ∧ v.y≤n := by
  unfold vertices
  simp only [Finset.mem_biUnion,mem_slots]
  constructor
  · rintro ⟨c,hc,he⟩
    rw [←he] at hc
    exact (mem_window n (cell v)).mp hc
  · intro h
    exact ⟨cell v,(mem_window n (cell v)).mpr h,rfl⟩

theorem window_ball (u : V) (n k : Nat) (hu : u∈vertices n) :
    ball u k⊆vertices (n+k) := by
  intro v hv
  have h := reach_box u v k ((mem_ball _ _ _).mp hv)
  have hh := (mem_vertices u n).mp hu
  apply (mem_vertices v (n+k)).mpr
  push_cast
  omega

theorem reception_restrict (T : V → Bool) (u : V) (k : Nat) (A : Finset V)
    (h : ball u k⊆A) :
    reception T u k=∑ v∈A.filter (fun v => T v=true),signal v u (k+1) := by
  unfold reception
  apply Finset.sum_subset
  · intro v hv
    obtain ⟨hv,ht⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨h hv,ht⟩
  · intro v hv hn
    have ht := (Finset.mem_filter.mp hv).2
    have hb : v∉ball u k := fun hv => hn (Finset.mem_filter.mpr ⟨hv,ht⟩)
    rw [signal_symm v u, distance_signal]
    have hd : ¬distance u v≤k := fun hd => hb ((mem_ball _ _ _).mpr ((distance_reach _ _ _).mpr hd))
    omega

theorem finite_window_bound (T : V → Bool) (k r n : Nat) (hT : covers T k r) :
    r*(4*(2*n+1)^2)≤cap (k+1) r*towerCount T (vertices (n+k)) := by
  rw [←vertices_card]
  apply finite_graph_bound (T:=(vertices (n+k)).filter (fun v => T v=true)) (V0:=vertices n)
  · intro u hu
    rw [←reception_restrict T u k _ (window_ball u n k hu)]
    exact hT u
  · intro v hv
    exact le_of_eq (budget_exact v _ _)

end TruncatedSquare.Proof.Infinite
#print axioms TruncatedSquare.Proof.Infinite.feasible_iff
#print axioms TruncatedSquare.Proof.Infinite.finite_window_bound
