import BallCount
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

theorem shift_left_inverse (x y : Int) (v : V) :
    shift (-x) (-y) (shift x y v)=v := by cases v; simp [shift]

theorem rot_injective : Function.Injective rot :=
  fun _ _ h => (rot_four _).symm.trans ((congrArg (fun v => rot (rot (rot v))) h).trans (rot_four _))

theorem rot_surjective : Function.Surjective rot :=
  fun v => ⟨rot (rot (rot v)),rot_four v⟩

theorem shift_injective (x y : Int) : Function.Injective (shift x y) :=
  fun _ _ h => (shift_left_inverse x y _).symm.trans ((congrArg (shift (-x) (-y)) h).trans (shift_left_inverse x y _))

theorem shift_surjective (x y : Int) : Function.Surjective (shift x y) := by
  intro v
  refine ⟨shift (-x) (-y) v,?_⟩
  have h := shift_left_inverse (-x) (-y) v
  simpa using h

theorem normalize_bijective (u : V) : Function.Bijective (normalize u) := by
  rcases u with ⟨x,y,a⟩
  have hs : Function.Bijective (shift (-x) (-y)) := ⟨shift_injective _ _,shift_surjective _ _⟩
  have hr : Function.Bijective rot := ⟨rot_injective,rot_surjective⟩
  cases a
  · exact hs
  · exact hr.comp (hr.comp (hr.comp hs))
  · exact hr.comp (hr.comp hs)
  · exact hr.comp hs

theorem normalize_ball (u : V) (k : Nat) :
    (ball u k).image (normalize u)=ball root k := by
  ext v
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    rw [mem_ball,←normalize_root u,normalize_reach]
    exact (mem_ball _ _ _).mp hw
  · intro h
    obtain ⟨w,rfl⟩ := (normalize_bijective u).2 v
    apply Finset.mem_image.mpr
    refine ⟨w,?_,rfl⟩
    rw [mem_ball,←normalize_reach,normalize_root]
    exact (mem_ball _ _ _).mp h

theorem all_ball_count (u : V) (k : Nat) :
    (ball u k).card=(4*k*k+4*k+5)/3 := by
  have h := congrArg Finset.card (normalize_ball u k)
  rw [Finset.card_image_of_injective _ (normalize_bijective u).1,root_ball_count,ball_closed_formula] at h
  exact h

theorem count_strict (k : Nat) : ballCount k<ballCount (k+1) := by
  rw [ballCount_succ]
  have h : 0<shellCount (k+1) := by
    unfold shellCount
    have hn : k+1≠0 := by omega
    rw [if_neg hn]
    split_ifs <;> omega
  omega

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.all_ball_count
#print axioms TruncatedSquare.Proof.Shell.count_strict
