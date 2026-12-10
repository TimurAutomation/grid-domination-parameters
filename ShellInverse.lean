import ShellShift
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

theorem shrink_mag (x h : Int) (hh : 0≤h) (hx : h<mag x) :
    mag (grow x (-h))=mag x-h := by
  unfold mag grow at *
  split_ifs at hx ⊢ <;> omega

theorem shrink_grow (x h : Int) (hh : 0≤h) (hx : h<mag x) :
    grow (grow x (-h)) h=x := by
  unfold mag at hx
  unfold grow
  split_ifs at hx ⊢ <;> omega

def expandable (v : V) : Prop :=
  (mag v.y+4<mag v.x) ∨ (mag v.x+4<mag v.y) ∨
    (mag v.x=mag v.y ∧ 3<mag v.x)

theorem expand_valid (v : V) (hne : ¬(mag v.x=0 ∧ mag v.y=0)) :
    expandable (expand v) := by
  rcases v with ⟨x,y,a⟩
  change ¬(mag x=0 ∧ mag y=0) at hne
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  by_cases hxy : mag y<mag x
  · simp only [expand,hxy,ite_true,expandable,grow_mag x 4 (by decide)]
    omega
  · by_cases hyx : mag x<mag y
    · simp only [expand,hxy,hyx,ite_false,ite_true,expandable,grow_mag y 4 (by decide)]
      omega
    · simp only [expand,hxy,hyx,ite_false,expandable,grow_mag x 3 (by decide),grow_mag y 3 (by decide)]
      omega

theorem shrink_valid (v : V) (h : expandable v) :
    ¬(mag (shrink v).x=0 ∧ mag (shrink v).y=0) ∧ expand (shrink v)=v := by
  rcases v with ⟨x,y,a⟩
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  change mag y+4<mag x ∨ mag x+4<mag y ∨ (mag x=mag y ∧ 3<mag x) at h
  rcases h with h|h|⟨he,h⟩
  · have hxy : mag y<mag x := by omega
    have hg : 4<mag x := by omega
    have hm := shrink_mag x 4 (by decide) hg
    have hp : mag y<mag (grow x (-4)) := by omega
    have hz : ¬(mag (grow x (-4))=0 ∧ mag y=0) := by omega
    simp only [shrink,hxy,ite_true,expand,hp,shrink_grow x 4 (by decide) hg]
    exact ⟨hz,True.intro⟩
  · have hxy : ¬mag y<mag x := by omega
    have hyx : mag x<mag y := by omega
    have hg : 4<mag y := by omega
    have hm := shrink_mag y 4 (by decide) hg
    have hp : mag x<mag (grow y (-4)) := by omega
    have hn : ¬mag (grow y (-4))<mag x := by omega
    have hz : ¬(mag x=0 ∧ mag (grow y (-4))=0) := by omega
    simp only [shrink,hxy,hyx,ite_false,ite_true,expand,hn,hp,shrink_grow y 4 (by decide) hg]
    exact ⟨hz,True.intro⟩
  · have hxy : ¬mag y<mag x := by omega
    have hyx : ¬mag x<mag y := by omega
    have h' : 3<mag y := by omega
    have hm := shrink_mag x 3 (by decide) h
    have hm' := shrink_mag y 3 (by decide) h'
    have hp : ¬mag (grow x (-3))<mag (grow y (-3)) := by omega
    have hn : ¬mag (grow y (-3))<mag (grow x (-3)) := by omega
    have hz : ¬(mag (grow x (-3))=0 ∧ mag (grow y (-3))=0) := by omega
    simp only [shrink,hxy,hyx,ite_false,expand,hn,hp,shrink_grow x 3 (by decide) h,shrink_grow y 3 (by decide) h']
    exact ⟨hz,True.intro⟩

theorem cost_upper (a b : Port) : cost a b≤2 := by cases a <;> cases b <;> decide

theorem origin_upper (v : V) (h : mag v.x=0 ∧ mag v.y=0) : D v≤2 := by
  unfold D
  rw [if_pos h]
  exact cost_upper _ _

def residual (v : V) : Prop :=
  0<mag v.x ∧ 0<mag v.y ∧
  ((mag v.y<mag v.x ∧ mag v.x≤mag v.y+4) ∨
   (mag v.x<mag v.y ∧ mag v.y≤mag v.x+4))

theorem residual_exact (v : V) (hd : 18≤D v) :
    ¬expandable v ↔ residual v := by
  rcases v with ⟨x,y,a⟩
  change 18≤D ⟨x,y,a⟩ at hd
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  have h1 := cost_upper .N (horizontal x)
  have h2 := cost_upper (opposite (horizontal x)) a
  have h3 := cost_upper .N (vertical y)
  have h4 := cost_upper (opposite (vertical y)) a
  have h5 := cost_upper (opposite (vertical y)) a
  have h6 := cost_upper (opposite (horizontal x)) a
  have h0 : ¬(mag x=0 ∧ mag y=0) := by
    intro h
    have h' := origin_upper ⟨x,y,a⟩ h
    omega
  simp only [expandable,residual]
  change ¬(mag y+4<mag x ∨ mag x+4<mag y ∨ (mag x=mag y ∧ 3<mag x)) ↔
    0<mag x ∧ 0<mag y ∧ ((mag y<mag x ∧ mag x≤mag y+4) ∨ (mag x<mag y ∧ mag y≤mag x+4))
  simp only [D,h0,ite_false] at hd
  split_ifs at hd with hxy hyx <;> omega

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.expand_valid
#print axioms TruncatedSquare.Proof.Shell.shrink_valid
#print axioms TruncatedSquare.Proof.Shell.residual_exact
