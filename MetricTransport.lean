import MetricExact
import RectangleBudget
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect

def rot (v : V) : V := ⟨v.y,-v.x,cw v.a⟩

theorem rot_four (v : V) : rot (rot (rot (rot v)))=v := by
  rcases v with ⟨x,y,a⟩
  cases a <;> simp [rot,cw]

theorem rot_adj (u v : V) (h : Adj u v) : Adj (rot u) (rot v) := by
  rcases h with rfl|rfl|rfl
  · exact Or.inl rfl
  · apply Or.inr
    apply Or.inl
    rcases u with ⟨x,y,a⟩
    cases a <;> rfl
  · apply Or.inr
    apply Or.inr
    rcases u with ⟨x,y,a⟩
    cases a <;> simp [rot,bridge,cw] <;> omega

theorem reach_rot (u v : V) (k : Nat) (h : Reach u k v) :
    Reach (rot u) k (rot v) := by
  induction k generalizing v with
  | zero => exact congrArg rot h
  | succ k ih =>
    rcases h with h|⟨z,hz,hv⟩
    · exact Or.inl (ih v h)
    · exact Or.inr ⟨rot z,ih z hz,rot_adj z v hv⟩

theorem rot_equiv (u v : V) (k : Nat) :
    Reach (rot u) k (rot v) ↔ Reach u k v := by
  constructor
  · intro h
    have h' := reach_rot _ _ _ (reach_rot _ _ _ (reach_rot _ _ _ h))
    simpa only [rot_four] using h'
  · exact reach_rot u v k

theorem shift_equiv (u v : V) (x y : Int) (k : Nat) :
    Reach (shift x y u) k (shift x y v) ↔ Reach u k v := by
  constructor
  · intro h
    have h' := reach_shift (-x) (-y) _ _ _ h
    have h1 : shift (-x) (-y) (shift x y u)=u := by cases u; simp [shift]
    have h2 : shift (-x) (-y) (shift x y v)=v := by cases v; simp [shift]
    simpa only [h1,h2] using h'
  · exact reach_shift x y u v k

def normalize (u v : V) : V :=
  let w := shift (-u.x) (-u.y) v
  match u.a with
  | .N => w
  | .E => rot (rot (rot w))
  | .S => rot (rot w)
  | .W => rot w

theorem normalize_root (u : V) : normalize u u=root := by
  rcases u with ⟨x,y,a⟩
  cases a <;> simp [normalize,shift,rot,cw,root]

theorem normalize_reach (u v : V) (k : Nat) :
    Reach (normalize u u) k (normalize u v) ↔ Reach u k v := by
  rcases u with ⟨x,y,a⟩
  cases a <;> simp only [normalize,rot_equiv,shift_equiv]

def distance (u v : V) : Nat := (D (normalize u v)).toNat

theorem distance_reach (u v : V) (k : Nat) : Reach u k v ↔ distance u v≤k := by
  rw [←normalize_reach u v k,normalize_root,exact_reach]
  unfold distance
  have hn := distance_nonnegative (normalize u v)
  omega

theorem distance_signal (u v : V) (t : Nat) :
    signal u v t=t-distance u v := by
  apply signal_of_first_radius
  intro k
  exact (mem_ball _ _ _).trans (distance_reach _ _ _)

theorem rectangle_distance (m n : Nat) (hm : 0<m) (hn : 0<n) (u v : V)
    (hu : u∈rectangle m n) (hv : v∈rectangle m n) (k : Nat) :
    InReach m n u k v ↔ distance u v≤k :=
  (reach_equiv (m:Int) (n:Int) (by omega) (by omega) u v k
    ((rectangle_inside _ _ _).mp hu) ((rectangle_inside _ _ _).mp hv)).symm.trans
      (distance_reach u v k)

theorem rectangle_signal (m n : Nat) (hm : 0<m) (hn : 0<n) (u v : V)
    (hu : u∈rectangle m n) (hv : v∈rectangle m n) (t : Nat) :
    intrinsicSignal m n u v t=t-distance u v := by
  rw [intrinsic_signal_eq m n hm hn u v hu hv,distance_signal]

end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.distance_reach
#print axioms TruncatedSquare.Proof.Metric.distance_signal
#print axioms TruncatedSquare.Proof.Metric.rectangle_distance
#print axioms TruncatedSquare.Proof.Metric.rectangle_signal
