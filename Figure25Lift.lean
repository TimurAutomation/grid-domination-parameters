import DensityThreeTwoExact
namespace TruncatedSquare.Proof.Fig25
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators

def reception (T : V → Bool) (u : V) : Nat :=
  (T u).toNat + (∑ v ∈ ball u 1,(T v).toNat) +
  (∑ v ∈ ball u 2,(T v).toNat) + ∑ v ∈ ball u 3,(T v).toNat

theorem reception_shift (T : V → Bool) (x y : Int) (a : Port) :
    reception T ⟨x,y,a⟩=reception (fun v => T (shift x y v)) ⟨0,0,a⟩ := by
  have hs : shift x y ⟨0,0,a⟩=⟨x,y,a⟩ := by simp [shift]
  rw [←hs]
  simp only [reception,ball_shift,Finset.sum_image (fun _ _ _ _ h => shift_injective x y h)]

-- Source Figure25 uses y down. Port identities are retained; only y is reflected.
def reduce (w h s : Int) (v : V) : V :=
  ⟨(v.x-((-v.y)/h)*s)%w,(-v.y)%h,v.a⟩
def selected (w h s : Int) (mask : Finset V) (v : V) : Bool :=
  decide (reduce w h s v ∈ mask)

theorem reduce_shift (w h s x y : Int) (hw : 0<w) (hh : 0<h) (v : V) :
    reduce w h s (shift x y v)=
    reduce w h s (shift ((x-((-y)/h)*s)%w) (-((-y)%h)) v) := by
  rcases v with ⟨i,j,a⟩
  let q := (-y)/h
  let r := (-y)%h
  let z := (x-q*s)%w
  have hy : -y=h*q+r := by dsimp [q,r]; have H := Int.emod_add_mul_ediv (-y) h; omega
  have hx : x-q*s=w*((x-q*s)/w)+z := by dsimp [z]; have H := Int.emod_add_mul_ediv (x-q*s) w; omega
  have he : -(j+y)=(-j+r)+h*q := by omega
  have hd : (-(j+y))/h=(-j+r)/h+q := by
    rw [he, mul_comm h q,Int.add_mul_ediv_right _ _ (ne_of_gt hh)]
  have hm : (-(j+y))%h=(-j+r)%h := by
    rw [he,Int.add_emod]; simp
  change V.mk ((i+x-(-(j+y)/h)*s)%w) ((-(j+y))%h) a =
    V.mk ((i+z-(-(j-r)/h)*s)%w) ((-(j-r))%h) a
  have ht : -(j-r)= -j+r := by omega
  rw [ht,hd,hm]
  have hxx : i+x-((-j+r)/h+q)*s=(i+z-((-j+r)/h)*s)+w*((x-q*s)/w) := by linarith only [hx, mul_add ((-j+r)/h) q s]
  rw [hxx,Int.add_emod]
  simp

def mask2 : Finset V :=
  {⟨0,0,.N⟩,⟨0,3,.E⟩,⟨1,1,.S⟩,⟨2,0,.N⟩,⟨2,3,.E⟩,⟨3,1,.N⟩,⟨3,2,.W⟩,⟨4,1,.N⟩,⟨4,2,.E⟩}
def mask3 : Finset V :=
  {⟨1,0,.N⟩,⟨2,0,.E⟩,⟨4,0,.W⟩,⟨5,0,.S⟩,⟨7,0,.W⟩,⟨8,0,.S⟩,⟨10,0,.W⟩,⟨13,0,.E⟩}
def mask4 : Finset V :=
  {⟨0,0,.W⟩,⟨0,1,.N⟩,⟨0,2,.W⟩,⟨1,0,.N⟩,⟨1,1,.E⟩,⟨1,2,.N⟩,⟨2,0,.E⟩,⟨2,2,.E⟩,⟨3,1,.W⟩,⟨4,0,.W⟩,⟨4,1,.S⟩,⟨5,0,.N⟩,⟨5,1,.E⟩,⟨6,0,.E⟩,⟨6,2,.W⟩,⟨7,1,.W⟩,⟨7,2,.N⟩,⟨8,1,.N⟩,⟨8,2,.E⟩,⟨9,1,.E⟩,⟨10,0,.W⟩,⟨10,2,.W⟩,⟨11,0,.N⟩,⟨11,1,.W⟩,⟨11,2,.S⟩,⟨12,0,.E⟩,⟨12,1,.N⟩,⟨12,2,.E⟩,⟨13,1,.E⟩,⟨14,0,.W⟩,⟨14,2,.W⟩,⟨15,0,.S⟩,⟨15,2,.N⟩,⟨16,0,.E⟩,⟨16,2,.E⟩,⟨17,1,.W⟩}

def portOf : Fin 4 → Port := fun a => if a.val=0 then .N else if a.val=1 then .E else if a.val=2 then .S else .W
theorem lift_cover (w h : Nat) (s : Int) (M : Finset V) (r : Nat) (hw : 0<w) (hh : 0<h)
    (hc : ∀ i : Fin w, ∀ j : Fin h, ∀ a : Fin 4,
      r≤reception (selected w h s M) ⟨i.val,-(j.val:Int),portOf a⟩) :
    ∀ u, r≤reception (selected w h s M) u := by
  rintro ⟨x,y,a⟩
  let z := (x-((-y)/(h:Int))*s)%(w:Int)
  let t := (-y)%(h:Int)
  have hz0 : 0≤z := Int.emod_nonneg _ (by omega)
  have hzw : z<w := Int.emod_lt_of_pos _ (by omega)
  have ht0 : 0≤t := Int.emod_nonneg _ (by omega)
  have hth : t<h := Int.emod_lt_of_pos _ (by omega)
  let i : Fin w := ⟨z.toNat,by omega⟩
  let j : Fin h := ⟨t.toNat,by omega⟩
  have he : ∃ k : Fin 4, portOf k=a := by
    cases a
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨k,hk⟩ := he
  have hcover := hc i j k
  have hi : (i.val:Int)=z := by dsimp [i]; omega
  have hj : (j.val:Int)=t := by dsimp [j]; omega
  rw [hi,hj,hk,reception_shift] at hcover
  rw [reception_shift]
  have hf : (fun v => selected w h s M (shift x y v)) =
      (fun v => selected w h s M (shift z (-t) v)) := by
    funext v
    unfold selected
    rw [reduce_shift _ _ _ x y (by omega) (by omega)]
  rw [hf]
  exact hcover

end TruncatedSquare.Proof.Fig25
#print axioms TruncatedSquare.Proof.Fig25.lift_cover
