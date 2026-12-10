import Figure25Quotient
namespace TruncatedSquare.Proof.Tile
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators

def rectSum (T : V → Bool) (x y : Int) (a b : Nat) : Nat :=
  ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, k T (x+(i:Int),y+(j:Int))

theorem rect_shift (T U : V → Bool) (x y z t : Int) (a b : Nat)
    (h : ∀ v, T (shift x y v)=U (shift z t v)) :
    rectSum T x y a b=rectSum U z t a b := by
  unfold rectSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold k TruncatedSquare.Construction.DensityThreeTwo.count
  have hn := h ⟨(i:Int),(j:Int),.N⟩
  have he := h ⟨(i:Int),(j:Int),.E⟩
  have hs := h ⟨(i:Int),(j:Int),.S⟩
  have hw := h ⟨(i:Int),(j:Int),.W⟩
  simp only [shift] at hn he hs hw
  simp [add_comm x,add_comm y,add_comm z,add_comm t,hn,he,hs,hw]

theorem rect_x_add (T : V → Bool) (x y : Int) (a b c : Nat) :
    rectSum T x y (a+b) c = rectSum T x y a c+rectSum T (x+a) y b c := by
  unfold rectSum
  rw [Finset.sum_range_add]
  simp [Nat.cast_add,add_assoc]

theorem rect_y_add (T : V → Bool) (x y : Int) (a b c : Nat) :
    rectSum T x y a (b+c)=rectSum T x y a b+rectSum T x (y+b) a c := by
  unfold rectSum
  simp only [Finset.sum_range_add,Nat.cast_add,add_assoc,Finset.sum_add_distrib]

theorem rect_le (T : V → Bool) (x y : Int) (a b : Nat) :
    rectSum T x y a b≤4*a*b := by
  unfold rectSum
  calc
    _ ≤ ∑ _i ∈ Finset.range a, ∑ _j ∈ Finset.range b, (4:Nat) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => k_le_four _ _))
    _ = _ := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem tile_multiple (T : V → Bool) (w h M : Nat)
    (hT : ∀ x y, rectSum T x y w h=M) (x y : Int) (a b : Nat) :
    rectSum T x y (a*w) (b*h)=a*b*M := by
  have hy : ∀ x y b, rectSum T x y w (b*h)=b*M := by
    intro x y b
    induction b with
    | zero => simp [rectSum]
    | succ b ih =>
      rw [Nat.succ_mul,rect_y_add,ih,hT]
      ring
  induction a with
  | zero => simp [rectSum]
  | succ a ih =>
    rw [Nat.succ_mul,rect_x_add,ih,hy]
    ring

theorem rect_monotone (T : V → Bool) (x y : Int) {a b c d : Nat} (ha : a≤c) (hb : b≤d) :
    rectSum T x y a b≤rectSum T x y c d := by
  have h1 : c=a+(c-a) := by omega
  have h2 : d=b+(d-b) := by omega
  rw [h1,h2,rect_x_add,rect_y_add]
  omega

theorem rect_error (T : V → Bool) (w h M : Nat) (hw : 0<w) (hh : 0<h)
    (hT : ∀ x y, rectSum T x y w h=M) (x y : Int) (n : Nat) :
    w*h*rectSum T x y n n≤M*n*n+4*w*h*(w+h)*n ∧
    M*n*n≤w*h*rectSum T x y n n+4*w*h*(w+h)*n := by
  let a := (n/w)*w
  let b := (n/h)*h
  have ha : a≤n := Nat.div_mul_le_self n w
  have hb : b≤n := Nat.div_mul_le_self n h
  have ha' : n-a<w := by
    have H := Nat.mod_add_div n w
    have K := Nat.mod_lt n hw
    dsimp [a]
    rw [Nat.mul_comm (n/w)]
    omega
  have hb' : n-b<h := by
    have H := Nat.mod_add_div n h
    have K := Nat.mod_lt n hh
    dsimp [b]
    rw [Nat.mul_comm (n/h)]
    omega
  have hmass : w*h*rectSum T x y a b=M*a*b := by
    dsimp [a,b]
    rw [tile_multiple T w h M hT]
    ring
  have hM : M≤4*w*h := by rw [← hT x y]; exact rect_le T x y w h
  have hmon := rect_monotone T x y ha hb
  have hx : n=a+(n-a) := by omega
  have hy : n=b+(n-b) := by omega
  have hu : rectSum T x y n n ≤ rectSum T x y a b+4*a*(n-b)+4*(n-a)*n := by
    calc
      _ = rectSum T x y a b + rectSum T x (y+b) a (n-b) +
          rectSum T (x+a) y (n-a) n := by
        conv_lhs => rw [show n=a+(n-a) by omega]
        -- avoid rewriting the second dimension: use explicit splitting equalities
        simp only [←hx]
        have h1 := rect_x_add T x y a (n-a) n
        rw [←hx] at h1
        have h2 := rect_y_add T x y a b (n-b)
        rw [←hy] at h2
        omega
      _ ≤ _ := by
        have h1 := rect_le T x (y+b) a (n-b)
        have h2 := rect_le T (x+a) y (n-a) n
        omega
  have hdiff : n*n-a*b≤(w+h)*n := by
    have h1 := Nat.mul_le_mul (show n-a≤w by omega) (le_refl n)
    have h2 := Nat.mul_le_mul ha (show n-b≤h by omega)
    have h3 : n*n=a*b+a*(n-b)+(n-a)*n := by
      calc
        n*n = (a+(n-a))*n := congrArg (fun z : Nat => z*n) hx
        _ = a*n+(n-a)*n := by ring
        _ = a*(b+(n-b))+(n-a)*n := congrArg (fun z : Nat => a*z+(n-a)*n) hy
        _ = _ := by ring
    have hs : a*(n-b)+(n-a)*n ≤ (w+h)*n := by nlinarith only [h1,h2]
    omega
  have hnn : a*b≤n*n := Nat.mul_le_mul ha hb
  have hcost : 4*a*(n-b)+4*(n-a)*n≤4*(w+h)*n := by
    have h1 := Nat.mul_le_mul ha (show n-b≤h by omega)
    have h2 := Nat.mul_le_mul (show n-a≤w by omega) (le_refl n)
    nlinarith only [h1,h2]
  have hu' := Nat.mul_le_mul_left (w*h) hu
  have hmon' := Nat.mul_le_mul_left (w*h) hmon
  have h1 := Nat.mul_le_mul_left (w*h) hcost
  have h2 := Nat.mul_le_mul_left M hnn
  have h3 := Nat.mul_le_mul_left M hdiff
  have h4 := Nat.mul_le_mul_right ((w+h)*n) hM
  have hs : n*n=a*b+(n*n-a*b) := by omega
  constructor
  · nlinarith only [hu',hmass,h1,h2]
  · nlinarith only [hmon',hmass,h3,h4,congrArg (fun z => M*z) hs]
end TruncatedSquare.Proof.Tile
#print axioms TruncatedSquare.Proof.Tile.tile_multiple
#print axioms TruncatedSquare.Proof.Tile.rect_error
