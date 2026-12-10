import MetricBridgeE
import MetricBridgeN
import MetricDescentE
import MetricDescentW
import MetricDescentN
import MetricDescentS
import FinitePacking
import PortGraphBudget
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry TruncatedSquare.Proof.Packing TruncatedSquare.GraphBudget

theorem bridge_lipschitz (v : V) :
    D v≤D (bridge v)+1 ∧ D (bridge v)≤D v+1 := by
  rcases v with ⟨x,y,a⟩
  cases a
  · exact bridgeN x y
  · exact bridgeE x y
  · have h := bridgeN x (y-1)
    have he : y-1+1=y := by omega
    rw [he] at h
    exact ⟨h.2,h.1⟩
  · have h := bridgeE (x-1) y
    have he : x-1+1=x := by omega
    rw [he] at h
    exact ⟨h.2,h.1⟩

theorem adj_lipschitz (v u : V) (h : Adj v u) : D u≤D v+1 := by
  rcases h with rfl|rfl|rfl
  · exact (left_lipschitz _).2
  · exact (right_lipschitz _).2
  · exact (bridge_lipschitz _).2

theorem descent (v : V) :
    v=root ∨ ∃ w, Adj v w ∧ D w+1=D v := by
  have hl (h : D (left v)+1=D v) : v=root ∨ ∃ w, Adj v w ∧ D w+1=D v :=
    Or.inr ⟨left v,Or.inl rfl,h⟩
  have hr (h : D (right v)+1=D v) : v=root ∨ ∃ w, Adj v w ∧ D w+1=D v :=
    Or.inr ⟨right v,Or.inr (Or.inl rfl),h⟩
  have hb (h : D (bridge v)+1=D v) : v=root ∨ ∃ w, Adj v w ∧ D w+1=D v :=
    Or.inr ⟨bridge v,Or.inr (Or.inr rfl),h⟩
  rcases v with ⟨x,y,a⟩
  cases a
  · rcases descentN x y with h|h|h|h
    · exact Or.inl h
    · exact hl h
    · exact hr h
    · exact hb h
  · rcases descentE x y with h|h|h|h
    · exact Or.inl h
    · exact hl h
    · exact hr h
    · exact hb h
  · rcases descentS x y with h|h|h|h
    · exact Or.inl h
    · exact hl h
    · exact hr h
    · exact hb h
  · rcases descentW x y with h|h|h|h
    · exact Or.inl h
    · exact hl h
    · exact hr h
    · exact hb h

theorem reach_lower (v : V) (k : Nat) (h : Reach root k v) : D v≤k := by
  induction k generalizing v with
  | zero =>
    change root=v at h
    subst v
    simpa [root_distance]
  | succ k ih =>
    rcases h with h|⟨z,hz,hv⟩
    · have hh := ih v h
      omega
    · have hh := ih z hz
      have hb := adj_lipschitz z v hv
      omega

theorem reach_upper (v : V) (k : Nat) (h : D v≤k) : Reach root k v := by
  induction k generalizing v with
  | zero =>
    have h0 := distance_nonnegative v
    have he := distance_zero v (by omega)
    subst v
    rfl
  | succ k ih =>
    by_cases hk : D v≤k
    · exact Or.inl (ih v hk)
    · rcases descent v with he|⟨w,hw,hd⟩
      · rw [he,root_distance] at hk
        omega
      · have hW := ih w (by omega)
        have hs := step_symm v w (Or.inr hw)
        exact reach_join root w v k 1 hW (reach_step _ _ hs)

theorem exact_reach (v : V) (k : Nat) : Reach root k v ↔ D v≤k :=
  ⟨reach_lower v k,reach_upper v k⟩

theorem exact_ball (v : V) (k : Nat) : v∈ball root k ↔ D v≤k :=
  (mem_ball _ _ _).trans (exact_reach _ _)

theorem exact_signal (v : V) (t : Nat) :
    signal root v t=t-(D v).toNat := by
  apply signal_of_first_radius
  intro k
  rw [exact_ball]
  have h := distance_nonnegative v
  omega

end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.exact_reach
#print axioms TruncatedSquare.Proof.Metric.exact_ball
#print axioms TruncatedSquare.Proof.Metric.exact_signal
