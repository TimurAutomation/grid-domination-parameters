import RectDualGeometry
namespace IntegerDemand.Profile
open IntegerDemand.Rect IntegerDemand.Dual
open scoped BigOperators

def F : Nat → ℚ
  | 0 => 0
  | 1 => 1
  | n+2 => F n + F (n+1)
theorem F_rec (n : Nat) : F (n+2) = F n+F (n+1) := rfl
theorem F_nonneg (n : Nat) : 0 ≤ F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => norm_num [F]
    | succ n =>
      cases n with
      | zero => norm_num [F]
      | succ n =>
        change 0 ≤ F (n+2)
        rw [F_rec]
        exact add_nonneg (ih n (by omega)) (ih (n+1) (by omega))
theorem F_mono (n : Nat) : F n ≤ F (n+1) := by
  cases n with
  | zero => norm_num [F]
  | succ n =>
    rw [show n.succ+1=n+2 by omega,F_rec]
    linarith [F_nonneg n]
theorem F_pos (n : Nat) : 0 < F (n+1) := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    rw [show n.succ+1=n+2 by omega,F_rec]
    linarith [F_nonneg n]

theorem F_add_pair (p r : Nat) :
    F (p+r+1)=F p*F r+F (p+1)*F (r+1) ∧
    F (p+r)=F p*F (r+1)+F (p+1)*F r-F p*F r := by
  induction p with
  | zero => simp [F]
  | succ p ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [show p.succ+r+1=p+r+2 by omega,F_rec, h1,h2]
    rw [show p.succ+r=p+r+1 by omega,h1,F_rec p]
    constructor <;> ring

def D (k : Nat) : ℚ := 3*F k+F (k-1)
def a (k : Nat) (i : ℤ) : ℚ :=
    F i.toNat * F ((k:Int)+1-i).toNat / D k

theorem D_pos (k : Nat) (hk : 1 ≤ k) : 0 < D k := by
  have he : k=(k-1)+1 := by omega
  have hp := F_pos (k-1)
  rw [← he] at hp
  unfold D
  linarith [F_nonneg (k-1)]
theorem left_zero (k : Nat) : a k 0=0 := by simp [a,F]
theorem right_zero (k : Nat) : a k ((k:Int)+1)=0 := by simp [a,F]

theorem denominator_pair (p r : Nat) :
    D (p+r+1)=3*F (p+1)*F (r+1)+2*F p*F r+
      F p*F (r+1)+F (p+1)*F r := by
  obtain ⟨h1,h2⟩ := F_add_pair p r
  unfold D
  rw [h1,show p+r+1-1=p+r by omega,h2]
  ring

theorem interior_indices (k : Nat) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    ∃ p r : Nat, k=p+r+1 ∧ i.toNat=p+1 ∧ (i-1).toNat=p ∧
      (i+1).toNat=p+2 ∧ ((k:Int)+1-i).toNat=r+1 ∧
      ((k:Int)+1-(i-1)).toNat=r+2 ∧ ((k:Int)+1-(i+1)).toNat=r := by
  refine ⟨(i-1).toNat,((k:Int)-i).toNat,?_⟩
  omega

theorem recurrence (k : Nat) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    3*a k i+a k (i-1)+a k (i+1)=1 := by
  obtain ⟨p,r,hk,hi,hl,hr,hj,hjl,hjr⟩ := interior_indices k i h1 h2
  have hd := D_pos k (by omega)
  have he : D k=3*F (p+1)*F (r+1)+2*F p*F r+
      F p*F (r+1)+F (p+1)*F r := by rw [hk,denominator_pair]
  simp only [a,hi,hl,hr,hj,hjl,hjr,F_rec]
  rw [← mul_div_assoc, ← add_div, ← add_div]
  apply (div_eq_iff (ne_of_gt hd)).mpr
  linarith only [he]

theorem interior_bound (k : Nat) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    1/8 ≤ a k i := by
  obtain ⟨p,r,hk,hi,hl,hr,hj,hjl,hjr⟩ := interior_indices k i h1 h2
  have hd := D_pos k (by omega)
  have he : D k=3*F (p+1)*F (r+1)+2*F p*F r+
      F p*F (r+1)+F (p+1)*F r := by rw [hk,denominator_pair]
  have hP := F_pos p
  have hR := F_pos r
  have h3 := mul_le_mul_of_nonneg_right (F_mono p) (F_nonneg r)
  have h4 := mul_le_mul_of_nonneg_left (F_mono r) (le_of_lt hP)
  have h5 := mul_le_mul_of_nonneg_right (F_mono p) (le_of_lt hR)
  simp only [a,hi,hj]
  apply (le_div_iff₀ hd).mpr
  nlinarith only [he,h3,h4,h5, mul_pos hP hR]

theorem ratio_low (k : Nat) (hk : 3 ≤ k) : 3*F (k-1) ≤ 2*F k := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
  rw [show j+3-1=j+2 by omega,show j+3=(j+1)+2 by omega,F_rec (j+1)]
  rw [F_rec j]
  linarith [F_mono j]
theorem ratio_high (k : Nat) (hk : 3 ≤ k) : F k ≤ 2*F (k-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  rw [show j+2-1=j+1 by omega,F_rec]
  linarith [F_mono j]

theorem endpoint_bound (k : Nat) (hk : 3 ≤ k) (i : ℤ)
    (hi : i=1 ∨ i=k) : 3/11 ≤ a k i := by
  have hd := D_pos k (by omega)
  have hr := ratio_low k hk
  rcases hi with rfl|rfl
  · have hidx : ((k:Int)+1-1).toNat=k := by omega
    simp only [a,show (1:ℤ).toNat=1 by rfl,F,hidx,one_mul]
    apply (le_div_iff₀ hd).mpr
    unfold D
    linarith
  · have hidx : ((k:Int)+1-(k:Int)).toNat=1 := by omega
    simp only [a,Int.toNat_natCast,hidx,F,mul_one]
    apply (le_div_iff₀ hd).mpr
    unfold D
    linarith

theorem second_bound (k : Nat) (hk : 3 ≤ k) : a k 2 ≤ 2/11 := by
  have hd := D_pos k (by omega)
  have hr := ratio_low k hk
  have hidx : ((k:Int)+1-2).toNat=k-1 := by omega
  simp only [a,show (2:ℤ).toNat=2 by rfl,hidx,F,zero_add,one_mul]
  apply (div_le_iff₀ hd).mpr
  unfold D
  linarith

/-- All profiles in the original explicit Fibonacci formula are now discharged
in the grid packing theorem, no assumed recurrence or positivity. -/
theorem grid_bound (m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (f : Cell → ℚ) (q : ℚ)
    (hf : ∀ u ∈ grid m n, 0 ≤ f u)
    (cover : ∀ u ∈ grid m n, q ≤ ∑ v ∈ grid m n, A u v * f v) :
    q * (∑ u ∈ grid m n, y m n (a m) (a n) u) ≤ ∑ v ∈ grid m n, f v := by
  apply original_grid_bound _ _ (a m) (a n) f q (by omega) (by omega)
  · exact left_zero _
  · exact right_zero _
  · exact left_zero _
  · exact right_zero _
  · exact recurrence m
  · exact recurrence n
  · exact interior_bound m
  · exact interior_bound n
  · exact endpoint_bound m hm
  · exact endpoint_bound n hn
  · exact hf
  · exact cover
end IntegerDemand.Profile
#print axioms IntegerDemand.Profile.recurrence
#print axioms IntegerDemand.Profile.interior_bound
#print axioms IntegerDemand.Profile.endpoint_bound
#print axioms IntegerDemand.Profile.second_bound
#print axioms IntegerDemand.Profile.grid_bound
