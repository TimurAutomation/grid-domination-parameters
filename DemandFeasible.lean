import DemandMonoid
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
namespace IntegerDemand.Demand
open AddSubmonoid
open scoped BigOperators
variable {V : Type} [Fintype V]
abbrev Coord (V : Type) := Option (Sum V V)
abbrev Vec (V : Type) := Coord V → Nat
def demand (x : Vec V) : Nat := x none
def weight (x : Vec V) (v : V) : Nat := x (some (Sum.inl v))
def slack (x : Vec V) (v : V) : Nat := x (some (Sum.inr v))
def recv (R : V → V → Bool) (x : Vec V) (u : V) : Nat :=
  ∑ v, if R u v then weight x v else 0
theorem recv_add (R : V → V → Bool) (x y : Vec V) (u : V) :
    recv R (x+y) u=recv R x u+recv R y u := by
  unfold recv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  cases h : R u v <;> simp [h,weight]

def solutions (R : V → V → Bool) : AddSubmonoid (Vec V) where
  carrier := {x | ∀ u, recv R x u=demand x+slack x u}
  zero_mem' := by
    intro u
    simp [recv,demand,slack,weight]
  add_mem' := by
    intro x y hx hy u
    change (∀ u, recv R x u=demand x+slack x u) at hx
    change (∀ u, recv R y u=demand y+slack y u) at hy
    rw [recv_add,hx u,hy u]
    simp [demand,slack,add_assoc,add_left_comm,add_comm]

theorem solution_sub (R : V → V → Bool) (x y : Vec V)
    (hx : x∈solutions R) (hy : y∈solutions R) (hle : y≤x) :
    x-y∈solutions R := by
  have he : x-y+y=x := by
    funext i
    exact Nat.sub_add_cancel (hle i)
  intro u
  change recv R (x-y) u=demand (x-y)+slack (x-y) u
  have h1 : recv R x u=demand x+slack x u := hx u
  have h2 : recv R y u=demand y+slack y u := hy u
  have h3 := recv_add R (x-y) y u
  rw [he] at h3
  have h4 : demand (x-y)+demand y=demand x := congrFun he none
  have h5 : slack (x-y) u+slack y u=slack x u := congrFun he (some (Sum.inr u))
  omega

def score : Vec V →+ (Nat×Nat) where
  toFun x := (demand x, ∑ v, weight x v)
  map_zero' := by simp [demand,weight]
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp [weight,Finset.sum_add_distrib]

def points (R : V → V → Bool) : Set (Nat×Nat) :=
  {z | ∃ f : V → Nat, (∀ u, z.1 ≤ ∑ v, if R u v then f v else 0) ∧ z.2=∑ v, f v}

theorem point_map (R : V → V → Bool) :
    (↑((solutions R).map score) : Set (Nat×Nat))=points R := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨weight x,?_,rfl⟩
    intro u
    have hh : recv R x u=demand x+slack x u := hx u
    change demand x≤recv R x u
    omega
  · rintro ⟨f,hf,hw⟩
    let x : Vec V := fun i =>
      match i with
      | none => z.1
      | some (Sum.inl v) => f v
      | some (Sum.inr u) => (∑ v, if R u v then f v else 0)-z.1
    refine ⟨x,?_,?_⟩
    · intro u
      change recv R x u=demand x+slack x u
      unfold recv weight demand slack x
      exact (Nat.add_sub_of_le (hf u)).symm
    · apply Prod.ext
      · rfl
      · exact hw.symm

theorem point_generators (R : V → V → Bool) :
    ∃ G : Finset (Nat×Nat), (↑(closure (↑G : Set (Nat×Nat))) : Set (Nat×Nat))=points R := by
  classical
  obtain ⟨G,hG⟩ := finite_generators (solutions R) (fun x hx y hy => solution_sub R x y hx hy)
  refine ⟨G.image score,?_⟩
  rw [Finset.coe_image]
  have he : (closure (↑G : Set (Vec V))).map score = closure (score '' (↑G : Set (Vec V))) := by
    apply le_antisymm
    · rintro z ⟨x,hx,rfl⟩
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx => exact subset_closure ⟨x,hx,rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    · apply closure_le.mpr
      rintro z ⟨x,hx,rfl⟩
      exact ⟨x,subset_closure hx,rfl⟩
  rw [← he,hG]
  exact point_map R

end IntegerDemand.Demand
#print axioms IntegerDemand.Demand.point_generators
