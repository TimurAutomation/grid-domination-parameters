import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-! Exact 4.8.8 port graph. Coordinates and projection match B01 §2.
No quotient graph is used for reception; repeated walks are deduplicated. -/
namespace TruncatedSquare.Geometry
open scoped BigOperators

inductive Port where
  | N | E | S | W
  deriving DecidableEq, Repr

structure V where
  x : Int
  y : Int
  a : Port
  deriving DecidableEq, Repr

def cw : Port → Port
  | .N => .E | .E => .S | .S => .W | .W => .N
def ccw : Port → Port
  | .N => .W | .W => .S | .S => .E | .E => .N
def left (v : V) : V := ⟨v.x,v.y,cw v.a⟩
def right (v : V) : V := ⟨v.x,v.y,ccw v.a⟩
def bridge (v : V) : V :=
  match v.a with
  | .N => ⟨v.x,v.y+1,.S⟩
  | .E => ⟨v.x+1,v.y,.W⟩
  | .S => ⟨v.x,v.y-1,.N⟩
  | .W => ⟨v.x-1,v.y,.E⟩

def Adj (u v : V) : Prop := v = left u ∨ v = right u ∨ v = bridge u
def Step (u v : V) : Prop := u = v ∨ Adj u v
def nbr (v : V) : Finset V := {left v,right v,bridge v}

theorem mem_nbr (u v : V) : v ∈ nbr u ↔ Adj u v := by simp [nbr,Adj]

def clamp (n x : Int) : Int := if x < 0 then 0 else if n < x then n else x
def projX (n : Int) (v : V) : V :=
  let x := clamp n v.x
  ⟨x,v.y,match v.a with
   | .W => if x = 0 then .E else .W
   | .E => if x = n then .W else .E
   | .N => .N
   | .S => .S⟩
def projY (m : Int) (v : V) : V :=
  let y := clamp m v.y
  ⟨v.x,y,match v.a with
   | .S => if y = 0 then .N else .S
   | .N => if y = m then .S else .N
   | .E => .E
   | .W => .W⟩
def project (m n : Int) (v : V) := projY m (projX n v)

theorem clamp_range (n x : Int) (hn : 0 < n) :
    0 ≤ clamp n x ∧ clamp n x ≤ n := by
  unfold clamp
  split_ifs <;> omega

theorem clamp_succ_cases (n x : Int) (hn : 0 < n) :
    (clamp n x = 0 ∧ clamp n (x+1) = 0) ∨
    (clamp n x = n ∧ clamp n (x+1) = n) ∨
    (clamp n (x+1) = clamp n x + 1 ∧ clamp n x < n ∧ 0 < clamp n (x+1)) := by
  unfold clamp
  split_ifs <;> omega

theorem projX_bridgeE (n x y : Int) (hn : 0 < n) :
    Step (projX n ⟨x,y,.E⟩) (projX n ⟨x+1,y,.W⟩) := by
  rcases clamp_succ_cases n x hn with h | h | h
  · rcases h with ⟨h1,h2⟩
    exact Or.inl (by simp [projX,h1,h2,show 0 ≠ n by omega])
  · rcases h with ⟨h1,h2⟩
    exact Or.inl (by simp [projX,h1,h2,show n ≠ 0 by omega])
  · rcases h with ⟨h1,h2,h3⟩
    exact Or.inr (Or.inr (Or.inr (by simp [projX,bridge,h1,show clamp n x ≠ n by omega,show clamp n x + 1 ≠ 0 by omega])))

theorem step_symm (u v : V) : Step u v → Step v u := by
  intro h
  rcases h with rfl | h
  · exact Or.inl rfl
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (by cases u with | mk x y a => cases a <;> rfl)))
  · exact Or.inr (Or.inl (by cases u with | mk x y a => cases a <;> rfl))
  · exact Or.inr (Or.inr (Or.inr (by cases u with | mk x y a => cases a <;> simp [bridge])))

theorem projX_edge (n : Int) (hn : 0 < n) (u v : V) (h : Step u v) :
    Step (projX n u) (projX n v) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  rcases h with rfl | rfl | rfl
  · rcases u with ⟨x,y,a⟩
    cases a <;> simp [Step,Adj,projX,left,right,bridge,cw,ccw] <;> split_ifs <;> simp_all
  · rcases u with ⟨x,y,a⟩
    cases a <;> simp [Step,Adj,projX,left,right,bridge,cw,ccw] <;> split_ifs <;> simp_all
  · rcases u with ⟨x,y,a⟩
    cases a
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact projX_bridgeE n x y hn
    · exact Or.inr (Or.inr (Or.inr rfl))
    · apply step_symm
      simpa [bridge] using projX_bridgeE n (x-1) y hn

theorem projY_bridgeN (m x y : Int) (hm : 0 < m) :
    Step (projY m ⟨x,y,.N⟩) (projY m ⟨x,y+1,.S⟩) := by
  rcases clamp_succ_cases m y hm with h | h | h
  · rcases h with ⟨h1,h2⟩
    exact Or.inl (by simp [projY,h1,h2,show 0 ≠ m by omega])
  · rcases h with ⟨h1,h2⟩
    exact Or.inl (by simp [projY,h1,h2,show m ≠ 0 by omega])
  · rcases h with ⟨h1,h2,h3⟩
    exact Or.inr (Or.inr (Or.inr (by simp [projY,bridge,h1,show clamp m y ≠ m by omega,show clamp m y + 1 ≠ 0 by omega])))

theorem projY_edge (m : Int) (hm : 0 < m) (u v : V) (h : Step u v) :
    Step (projY m u) (projY m v) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  rcases h with rfl | rfl | rfl
  · rcases u with ⟨x,y,a⟩
    cases a <;> simp [Step,Adj,projY,left,right,bridge,cw,ccw] <;> split_ifs <;> simp_all
  · rcases u with ⟨x,y,a⟩
    cases a <;> simp [Step,Adj,projY,left,right,bridge,cw,ccw] <;> split_ifs <;> simp_all
  · rcases u with ⟨x,y,a⟩
    cases a
    · exact projY_bridgeN m x y hm
    · exact Or.inr (Or.inr (Or.inr rfl))
    · apply step_symm
      simpa [bridge] using projY_bridgeN m x (y-1) hm
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem project_edge (m n : Int) (hm : 0 < m) (hn : 0 < n) (u v : V) (h : Step u v) :
    Step (project m n u) (project m n v) :=
  projY_edge m hm _ _ (projX_edge n hn _ _ h)

def Inside (m n : Int) (v : V) : Prop :=
  0 ≤ v.x ∧ v.x ≤ n ∧ 0 ≤ v.y ∧ v.y ≤ m ∧
  (match v.a with | .N => v.y < m | .E => v.x < n | .S => 0 < v.y | .W => 0 < v.x)

theorem project_inside (m n : Int) (hm : 0 < m) (hn : 0 < n) (v : V) :
    Inside m n (project m n v) := by
  rcases v with ⟨x,y,a⟩
  have hx := clamp_range n x hn
  have hy := clamp_range m y hm
  cases a <;> simp [project,projX,projY,Inside]
  all_goals split_ifs <;> simp_all <;> omega

theorem clamp_fixes (n x : Int) (h0 : 0 ≤ x) (h1 : x ≤ n) :
    clamp n x = x := by
  simp [clamp,show ¬ x < 0 by omega,show ¬ n < x by omega]

theorem project_fixes (m n : Int) (v : V) (h : Inside m n v) :
    project m n v = v := by
  rcases v with ⟨x,y,a⟩
  rcases h with ⟨hx0,hx1,hy0,hy1,ha⟩
  have hx := clamp_fixes n x hx0 hx1
  have hy := clamp_fixes m y hy0 hy1
  cases a
  · have hh : y < m := ha
    simp [project,projX,projY,hx,hy,show y ≠ m by omega]
  · have hh : x < n := ha
    simp [project,projX,projY,hx,hy,show x ≠ n by omega]
  · have hh : 0 < y := ha
    simp [project,projX,projY,hx,hy,show y ≠ 0 by omega]
  · have hh : 0 < x := ha
    simp [project,projX,projY,hx,hy,show x ≠ 0 by omega]

def Reach (u : V) : Nat → V → Prop
  | 0,v => u = v
  | k+1,v => Reach u k v ∨ ∃ z, Reach u k z ∧ Adj z v

def ball (u : V) : Nat → Finset V
  | 0 => {u}
  | k+1 => ball u k ∪ (ball u k).biUnion nbr

theorem mem_ball (u v : V) (k : Nat) : v ∈ ball u k ↔ Reach u k v := by
  induction k generalizing v with
  | zero => simp [ball,Reach,eq_comm]
  | succ k ih => simp only [ball,Reach,Finset.mem_union,Finset.mem_biUnion,mem_nbr,ih]

def InReach (m n : Int) (u : V) : Nat → V → Prop
  | 0,v => u = v ∧ Inside m n v
  | k+1,v => InReach m n u k v ∨ ∃ z, InReach m n u k z ∧ Adj z v ∧ Inside m n v

theorem project_walk (m n : Int) (hm : 0 < m) (hn : 0 < n) (u v : V) (k : Nat)
    (h : Reach u k v) : InReach m n (project m n u) k (project m n v) := by
  induction k generalizing v with
  | zero =>
    simp [Reach] at h
    exact ⟨congrArg (project m n) h,project_inside m n hm hn v⟩
  | succ k ih =>
    rcases h with h | ⟨z,hz,hzv⟩
    · exact Or.inl (ih v h)
    · have hp := project_edge m n hm hn z v (Or.inr hzv)
      rcases hp with he | ha
      · exact Or.inl (he ▸ ih z hz)
      · exact Or.inr ⟨project m n z,ih z hz,ha,project_inside m n hm hn v⟩

theorem inReach_reach (m n : Int) (u v : V) (k : Nat)
    (h : InReach m n u k v) : Reach u k v := by
  induction k generalizing v with
  | zero => exact h.1
  | succ k ih =>
    rcases h with h | ⟨z,hz,hzv,_⟩
    · exact Or.inl (ih v h)
    · exact Or.inr ⟨z,ih z hz,hzv⟩

theorem reach_equiv (m n : Int) (hm : 0 < m) (hn : 0 < n) (u v : V) (k : Nat)
    (hu : Inside m n u) (hv : Inside m n v) :
    Reach u k v ↔ InReach m n u k v := by
  constructor
  · intro h
    simpa only [project_fixes m n u hu,project_fixes m n v hv] using
      project_walk m n hm hn u v k h
  · exact inReach_reach m n u v k

theorem single_cover_transfer (m n : Int) (hm : 0 < m) (hn : 0 < n)
    (T : Set V) (k : Nat)
    (coverage : ∀ u, Inside m n u → ∃ v ∈ T, Reach v k u) :
    ∀ u, Inside m n u → ∃ v ∈ project m n '' T, InReach m n v k u := by
  intro u hu
  obtain ⟨v,hv,hr⟩ := coverage u hu
  refine ⟨project m n v,⟨v,hv,rfl⟩,?_⟩
  simpa only [project_fixes m n u hu] using project_walk m n hm hn v u k hr

def shift (x y : Int) (v : V) : V := ⟨v.x+x,v.y+y,v.a⟩

theorem shift_injective (x y : Int) : Function.Injective (shift x y) := by
  intro u v h
  rcases u with ⟨ux,uy,ua⟩
  rcases v with ⟨vx,vy,va⟩
  simp [shift] at h
  obtain ⟨hx,hy,ha⟩ := h
  have ex : ux = vx := by omega
  have ey : uy = vy := by omega
  simp [ex,ey,ha]

theorem shift_undo (x y : Int) (v : V) : shift x y (shift (-x) (-y) v) = v := by
  cases v
  simp [shift]

theorem shift_adj (x y : Int) (u v : V) (h : Adj u v) :
    Adj (shift x y u) (shift x y v) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · apply Or.inr
    apply Or.inr
    rcases u with ⟨a,b,c⟩
    cases c <;> simp [shift,bridge] <;> omega

theorem reach_shift (x y : Int) (u v : V) (k : Nat) (h : Reach u k v) :
    Reach (shift x y u) k (shift x y v) := by
  induction k generalizing v with
  | zero => exact congrArg (shift x y) h
  | succ k ih =>
    rcases h with h | ⟨z,hz,hzv⟩
    · exact Or.inl (ih v h)
    · exact Or.inr ⟨shift x y z,ih z hz,shift_adj x y z v hzv⟩

theorem ball_shift (x y : Int) (u : V) (k : Nat) :
    ball (shift x y u) k = (ball u k).image (shift x y) := by
  ext v
  simp only [mem_ball,Finset.mem_image]
  constructor
  · intro h
    refine ⟨shift (-x) (-y) v,?_,shift_undo x y v⟩
    have hh := reach_shift (-x) (-y) (shift x y u) v k h
    have he : shift (-x) (-y) (shift x y u) = u := by
      cases u
      simp [shift]
    simpa only [he] using hh
  · rintro ⟨z,hz,rfl⟩
    exact reach_shift x y u z k hz

theorem small_ball_origin (a : Port) :
    (ball ⟨0,0,a⟩ 0).card = 1 ∧ (ball ⟨0,0,a⟩ 1).card = 4 ∧
    (ball ⟨0,0,a⟩ 2).card = 9 ∧ (ball ⟨0,0,a⟩ 3).card = 17 := by
  cases a <;> decide

theorem small_ball_counts (v : V) :
    (ball v 0).card = 1 ∧ (ball v 1).card = 4 ∧
    (ball v 2).card = 9 ∧ (ball v 3).card = 17 := by
  rcases v with ⟨x,y,a⟩
  have hs : shift x y ⟨0,0,a⟩ = ⟨x,y,a⟩ := by simp [shift]
  have hc (k : Nat) : (ball ⟨x,y,a⟩ k).card = (ball ⟨0,0,a⟩ k).card := by
    rw [← hs,ball_shift,Finset.card_image_of_injective _ (shift_injective x y)]
  simpa only [hc] using small_ball_origin a

end TruncatedSquare.Geometry

#print axioms TruncatedSquare.Geometry.project_edge
#print axioms TruncatedSquare.Geometry.project_inside
#print axioms TruncatedSquare.Geometry.project_fixes
#print axioms TruncatedSquare.Geometry.mem_ball
#print axioms TruncatedSquare.Geometry.project_walk

#print axioms TruncatedSquare.Geometry.reach_equiv
#print axioms TruncatedSquare.Geometry.single_cover_transfer

#print axioms TruncatedSquare.Geometry.ball_shift
#print axioms TruncatedSquare.Geometry.small_ball_counts
