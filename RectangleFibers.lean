import RectangleCollar
import MetricTransport
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

def flip (v : V) : V := ⟨v.x,v.y,opposite v.a⟩
theorem flip_involutive : Function.Involutive flip := by
  rintro ⟨x,y,a⟩
  cases a <;> rfl

theorem outward_project (m n : Nat) (hm : 0<m) (hn : 0<n) (v : V)
    (hv : v∈outward m n) :
    project m n v=flip v ∧ project m n (bridge v)=flip v := by
  have hh := Finset.mem_sdiff.mp hv
  have hbox := (box_mem m n v).mp hh.1
  have ho : ¬Inside m n v := fun h => hh.2 ((rectangle_inside _ _ _).mpr h)
  rcases v with ⟨x,y,a⟩
  rcases hbox with ⟨hx,hxn,hy,hym⟩
  change 0≤x at hx
  change x≤(n:Int) at hxn
  change 0≤y at hy
  change y≤(m:Int) at hym
  have hcx := clamp_fixes n x hx hxn
  have hcy := clamp_fixes m y hy hym
  cases a
  · have he : y=m := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change y<(m:Int); omega⟩
    subst y
    have hc : clamp (m:Int) (m+1)=m := by simp [clamp]; omega
    simp [project,projX,projY,flip,opposite,bridge,hcx,hcy,hc,Nat.ne_of_gt hm,show (0:Int)≠(m:Int) by omega]
  · have he : x=n := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change x<(n:Int); omega⟩
    subst x
    have hc : clamp (n:Int) (n+1)=n := by simp [clamp]; omega
    simp [project,projX,projY,flip,opposite,bridge,hcx,hcy,hc,Nat.ne_of_gt hn,show (0:Int)≠(n:Int) by omega]
  · have he : y=0 := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change (0:Int)<y; omega⟩
    subst y
    have hc : clamp (m:Int) (-1)=0 := by simp [clamp]
    simp [project,projX,projY,flip,opposite,bridge,hcx,hcy,hc,Nat.ne_of_gt hm,show (0:Int)≠(m:Int) by omega]
  · have he : x=0 := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change (0:Int)<x; omega⟩
    subst x
    have hc : clamp (n:Int) (-1)=0 := by simp [clamp]
    simp [project,projX,projY,flip,opposite,bridge,hcx,hcy,hc,Nat.ne_of_gt hn,show (0:Int)≠(n:Int) by omega]

theorem extension2_fiber (m n : Nat) (hm : 0<m) (hn : 0<n)
    (v : V) (hv : v∈extension2 m n) :
    let p := project m n v
    v=p ∨ v=flip p ∨ v=bridge (flip p) := by
  dsimp only
  rcases Finset.mem_union.mp hv with hB|hP
  · by_cases hr : v∈rectangle m n
    · exact Or.inl (project_fixes _ _ _ ((rectangle_inside _ _ _).mp hr)).symm
    · have he := (outward_project m n hm hn v (Finset.mem_sdiff.mpr ⟨hB,hr⟩)).1
      exact Or.inr (Or.inl (by rw [he,flip_involutive]))
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hP
    have he := (outward_project m n hm hn z hz).2
    exact Or.inr (Or.inr (by rw [he,flip_involutive]))

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.outward_project
#print axioms TruncatedSquare.Proof.Rect.extension2_fiber
