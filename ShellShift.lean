import MetricFormula
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

def grow (x h : Int) : Int := if 0≤x then x+h else x-h

theorem grow_mag (x h : Int) (hh : 0≤h) : mag (grow x h)=mag x+h := by
  unfold grow mag
  by_cases hx : 0≤x
  · have h' : 0≤x+h := by omega
    simp [hx,h']
  · have h' : ¬0≤x-h := by omega
    simp [hx,h']
    omega

theorem grow_horizontal (x h : Int) (hh : 0≤h) : horizontal (grow x h)=horizontal x := by
  unfold grow horizontal
  by_cases hx : 0≤x
  · have h' : 0≤x+h := by omega
    simp [hx,h']
  · have h' : ¬0≤x-h := by omega
    simp [hx,h'] <;> omega

theorem grow_vertical (x h : Int) (hh : 0≤h) : vertical (grow x h)=vertical x := by
  unfold grow vertical
  by_cases hx : 0≤x
  · have h' : 0≤x+h := by omega
    simp [hx,h']
  · have h' : ¬0≤x-h := by omega
    simp [hx,h'] <;> omega

theorem grow_inverse (x h : Int) (hh : 0≤h) : grow (grow x h) (-h)=x := by
  unfold grow
  by_cases hx : 0≤x
  · have h' : 0≤x+h := by omega
    simp [hx,h']
  · have h' : ¬0≤x-h := by omega
    simp [hx,h'] <;> omega

def expand (v : V) : V :=
  if mag v.y<mag v.x then ⟨grow v.x 4,v.y,v.a⟩
  else if mag v.x<mag v.y then ⟨v.x,grow v.y 4,v.a⟩
  else ⟨grow v.x 3,grow v.y 3,v.a⟩

def shrink (v : V) : V :=
  if mag v.y<mag v.x then ⟨grow v.x (-4),v.y,v.a⟩
  else if mag v.x<mag v.y then ⟨v.x,grow v.y (-4),v.a⟩
  else ⟨grow v.x (-3),grow v.y (-3),v.a⟩

theorem expand_dist (v : V) (hne : ¬(mag v.x=0 ∧ mag v.y=0)) :
    D (expand v)=D v+12 := by
  rcases v with ⟨x,y,a⟩
  change ¬(mag x=0 ∧ mag y=0) at hne
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  by_cases hxy : mag y<mag x
  · have hn : ¬(mag (grow x 4)=0 ∧ mag y=0) := by rw [grow_mag x 4 (by decide)]; omega
    have hc : mag y<mag (grow x 4) := by rw [grow_mag x 4 (by decide)]; omega
    have hn0 : ¬(mag x+4=0 ∧ mag y=0) := by omega
    have hc0 : mag y<mag x+4 := by omega
    simp only [expand,hxy,ite_true,D,grow_mag x 4 (by decide),grow_horizontal x 4 (by decide)]
    simp only [hne,hn0,hxy,hc0,ite_false,ite_true]
    omega
  · by_cases hyx : mag x<mag y
    · have hn : ¬(mag x=0 ∧ mag (grow y 4)=0) := by rw [grow_mag y 4 (by decide)]; omega
      have hc : mag x<mag (grow y 4) := by rw [grow_mag y 4 (by decide)]; omega
      have hd : ¬mag (grow y 4)<mag x := by omega
      simp only [expand,hxy,hyx,ite_false,ite_true,D,hn,hne,hc,hd,grow_mag y 4 (by decide),grow_vertical y 4 (by decide)]
      omega
    · have he : mag x=mag y := by omega
      have hn : ¬(mag (grow x 3)=0 ∧ mag (grow y 3)=0) := by rw [grow_mag x 3 (by decide),grow_mag y 3 (by decide)]; omega
      have hc : ¬mag (grow y 3)<mag (grow x 3) := by rw [grow_mag x 3 (by decide),grow_mag y 3 (by decide)]; omega
      have hd : ¬mag (grow x 3)<mag (grow y 3) := by rw [grow_mag x 3 (by decide),grow_mag y 3 (by decide)]; omega
      simp only [expand,hxy,hyx,ite_false,D,hn,hne,hc,hd,grow_mag x 3 (by decide),grow_mag y 3 (by decide),grow_horizontal x 3 (by decide),grow_vertical y 3 (by decide)]
      omega

theorem shrink_expand (v : V) : shrink (expand v)=v := by
  rcases v with ⟨x,y,a⟩
  by_cases hxy : mag y<mag x
  · have hc : mag y<mag (grow x 4) := by rw [grow_mag x 4 (by decide)]; omega
    simp only [expand,hxy,ite_true,shrink,hc,grow_inverse x 4 (by decide)]
  · by_cases hyx : mag x<mag y
    · have hc : mag x<mag (grow y 4) := by rw [grow_mag y 4 (by decide)]; omega
      have hd : ¬mag (grow y 4)<mag x := by omega
      simp only [expand,hxy,hyx,ite_false,ite_true,shrink,hc,hd,grow_inverse y 4 (by decide)]
    · have hc : ¬mag (grow y 3)<mag (grow x 3) := by rw [grow_mag x 3 (by decide),grow_mag y 3 (by decide)]; omega
      have hd : ¬mag (grow x 3)<mag (grow y 3) := by rw [grow_mag x 3 (by decide),grow_mag y 3 (by decide)]; omega
      simp only [expand,hxy,hyx,ite_false,shrink,hc,hd,grow_inverse x 3 (by decide),grow_inverse y 3 (by decide)]

theorem expand_injective : Function.Injective expand :=
  fun _ _ h => (shrink_expand _).symm.trans ((congrArg shrink h).trans (shrink_expand _))

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.expand_dist
#print axioms TruncatedSquare.Proof.Shell.expand_injective
