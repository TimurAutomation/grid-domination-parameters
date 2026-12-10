import RadiusCorner
namespace TruncatedSquare.Proof.Radius
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric TruncatedSquare.Proof.Rect

def radiusValue (m n : Int) : Int :=
  let A := (n+1)/2
  let B := (m+1)/2
  if B<A then 3*A+B-n%2
  else 4*A+(if n%2=0 ∧ m%2=0 then 1 else 0)

def farSide (x n : Int) (tie : Bool) : Bool :=
  if 2*x<n then true else if n<2*x then false else tie
def farLen (e : Bool) (x n : Int) : Int := if e then n-x else x

theorem far_side_spec (x n : Int) (hx : 0≤x) (hxn : x≤n) (hn : 0<n) (tie : Bool) :
    let e := farSide x n tie
    let a := farLen e x n
    0<a ∧ (n+1)/2≤a ∧ endpoint e n-x=signed e a ∧
    (n%2=0 → a=(n+1)/2 → e=tie) := by
  dsimp only
  unfold farSide
  split_ifs with h1 h2
  · simp [farLen,endpoint,signed]
    omega
  · simp [farLen,endpoint,signed]
    omega
  · cases tie <;> simp [farLen,endpoint,signed] <;> omega

theorem away_H (s : Port) : H (decide (s≠.E))≠s := by cases s <;> decide
theorem away_J (s : Port) : J (decide (s≠.N))≠s := by cases s <;> decide
theorem cost_ne_pos (s a : Port) (h : a≠s) : 1≤cost s a := by
  cases s <;> cases a <;> simp [cost] at h ⊢

theorem corner_lower_arithmetic (m n a b : Int) (s : Port) (e f : Bool)
    (hm : 0<m) (hmn : m≤n)
    (ha : (n+1)/2≤a) (hb : (m+1)/2≤b)
    (he : n%2=0 → a=(n+1)/2 → H e≠s)
    (hf : m%2=0 → b=(m+1)/2 → J f≠s) :
    radiusValue m n≤cornerCost s e f a b := by
  have hh := cost_nonneg s (H e)
  have hj := cost_nonneg s (J f)
  have hA : (m+1)/2≤(n+1)/2 := by omega
  unfold radiusValue cornerCost
  dsimp only
  by_cases hn : n%2=0
  · by_cases hm' : m%2=0
    · by_cases ha' : a=(n+1)/2
      · have hH := he hn ha'
        have hH' := cost_ne_pos s (H e) hH
        by_cases hb' : b=(m+1)/2
        · have hJ := hf hm' hb'
          have hJ' := cost_ne_pos s (J f) hJ
          simp [hn,hm',Ne.symm hH,Ne.symm hJ]
          split_ifs <;> omega
        · simp [hn,hm',Ne.symm hH]
          split_ifs <;> omega
      · simp [hn,hm']
        split_ifs <;> omega
    · by_cases ha' : a=(n+1)/2
      · have hH := he hn ha'
        have hH' := cost_ne_pos s (H e) hH
        simp [hn,hm',Ne.symm hH]
        split_ifs <;> omega
      · simp [hn,hm']
        split_ifs <;> omega
  · simp [hn]
    split_ifs <;> omega

theorem radius_lower (m n : Nat) (hm : 0<m) (hmn : m≤n) (u : V) (hu : u∈rectangle m n) :
    ∃ v∈rectangle m n, radiusValue m n≤(distance u v:Int) := by
  have hn : 0<n := by omega
  obtain ⟨hx,hxn,hy,hym,_⟩ := (rectangle_inside m n u).mp hu
  let e := farSide u.x n (decide (u.a≠.E))
  let f := farSide u.y m (decide (u.a≠.N))
  let a := farLen e u.x n
  let b := farLen f u.y m
  have he : 0<a ∧ ((n:Int)+1)/2≤a ∧ endpoint e n-u.x=signed e a ∧
      ((n:Int)%2=0 → a=((n:Int)+1)/2 → e=decide (u.a≠.E)) :=
    far_side_spec u.x n hx hxn (by omega) _
  have hf : 0<b ∧ ((m:Int)+1)/2≤b ∧ endpoint f m-u.y=signed f b ∧
      ((m:Int)%2=0 → b=((m:Int)+1)/2 → f=decide (u.a≠.N)) :=
    far_side_spec u.y m hy hym (by omega) _
  have hc := corner_lower_arithmetic (m:Int) (n:Int) a b u.a e f (by omega) (by omega)
    he.2.1 hf.2.1
    (fun h h' => by rw [he.2.2.2 h h']; exact away_H _)
    (fun h h' => by rw [hf.2.2.2 h h']; exact away_J _)
  have hD := corner_distance m n u e f a b he.1 hf.1 he.2.2.1 hf.2.2.1
  have hv := corner_vertices m n hm hn e f
  rw [←hD] at hc
  by_cases h : radiusValue m n≤(distance u ⟨endpoint e n,endpoint f m,opposite (H e)⟩:Int)
  · exact ⟨_,hv.1,h⟩
  · exact ⟨_,hv.2,by rw [max_def] at hc; split_ifs at hc <;> omega⟩

end TruncatedSquare.Proof.Radius
#print axioms TruncatedSquare.Proof.Radius.radius_lower
