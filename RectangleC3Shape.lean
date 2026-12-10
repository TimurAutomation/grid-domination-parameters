import RectanglePhase41
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry

def CollarShape (m n : Nat) (v : V) : Prop :=
  (0≤v.x ∧ v.x≤n ∧ 0≤v.y ∧ v.y≤m) ∨
  (v.x=(-1) ∧ 0≤v.y ∧ v.y≤m ∧ v.a≠.W) ∨
  (v.x=(n:Int)+1 ∧ 0≤v.y ∧ v.y≤m ∧ v.a≠.E) ∨
  (v.y=(-1) ∧ 0≤v.x ∧ v.x≤n ∧ v.a≠.S) ∨
  (v.y=(m:Int)+1 ∧ 0≤v.x ∧ v.x≤n ∧ v.a≠.N)

theorem outward_shape (m n : Nat) (z : V) (hz : z∈outward m n) :
    CollarShape m n (bridge z) ∧
    CollarShape m n (left (bridge z)) ∧ CollarShape m n (right (bridge z)) := by
  obtain ⟨hb,hr⟩ := Finset.mem_sdiff.mp hz
  have hb' := (box_mem m n z).mp hb
  have ho : ¬Inside m n z := fun h => hr ((rectangle_inside _ _ _).mpr h)
  rcases z with ⟨x,y,a⟩
  rcases hb' with ⟨hx,hxn,hy,hym⟩
  change 0≤x at hx
  change x≤(n:Int) at hxn
  change 0≤y at hy
  change y≤(m:Int) at hym
  cases a
  · have he : y=m := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change y<(m:Int); omega⟩
    subst y
    simp [CollarShape,bridge,left,right,cw,ccw,hx,hxn]
  · have he : x=n := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change x<(n:Int); omega⟩
    subst x
    simp [CollarShape,bridge,left,right,cw,ccw,hy,hym]
  · have he : y=0 := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change (0:Int)<y; omega⟩
    subst y
    simp [CollarShape,bridge,left,right,cw,ccw,hx,hxn]
  · have he : x=0 := by
      by_contra h
      exact ho ⟨hx,hxn,hy,hym,by change (0:Int)<x; omega⟩
    subst x
    simp [CollarShape,bridge,left,right,cw,ccw,hy,hym]

theorem extension3_shape (m n : Nat) (v : V) (hv : v∈extension3 m n) :
    CollarShape m n v := by
  rcases Finset.mem_union.mp hv with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with hb|hp
      · exact Or.inl ((box_mem _ _ _).mp hb)
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
        exact (outward_shape m n z hz).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      exact (outward_shape m n z hz).2.1
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (outward_shape m n z hz).2.2

def transposeV (v : V) : V := ⟨v.y,v.x,transposePort v.a⟩
theorem transpose_involutive : Function.Involutive transposeV := by
  rintro ⟨x,y,a⟩
  cases a <;> rfl

theorem shape_transpose (m n : Nat) (v : V) (h : CollarShape m n v) :
    CollarShape n m (transposeV v) := by
  rcases v with ⟨x,y,a⟩
  cases a <;> simp [CollarShape,transposeV,transposePort] at h ⊢ <;> tauto

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.extension3_shape
#print axioms TruncatedSquare.Proof.Rect.shape_transpose
