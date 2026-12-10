import RectMass
namespace IntegerDemand.Profile
open IntegerDemand.Rect IntegerDemand.Dual
open scoped BigOperators

theorem interval_range (k : Nat) (g : ℤ → ℚ) :
    (∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), g i) =
      ∑ j ∈ Finset.range k, g ((j:ℤ)+1) := by
  have he : (Finset.range k).image (fun j : Nat => (j:ℤ)+1) =
      Finset.Icc (1:ℤ) (k:ℤ) := by
    ext i
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨j,hj,rfl⟩
      omega
    · rintro ⟨h1,h2⟩
      exact ⟨(i-1).toNat,by omega,by omega⟩
  rw [← he, Finset.sum_image]
  intro x hx y hy h
  change (x:ℤ)+1=(y:ℤ)+1 at h
  omega

theorem neighbor_sum (k : Nat) (g : ℤ → ℚ) :
    (∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), (g (i-1)+g (i+1))) =
      2*(∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), g i)+g 0+g ((k:ℤ)+1)-g 1-g k := by
  rw [interval_range,interval_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    have h1 : (k:ℤ)+1-1=k := by omega
    rw [h1,ih]
    ring

theorem endpoint_equal (k : Nat) (hk : 3 ≤ k) : a k k = a k 1 := by
  have h1 : ((k:ℤ)+1-(k:ℤ)).toNat=1 := by omega
  have h2 : ((k:ℤ)+1-1).toNat=k := by omega
  simp only [a,h1,h2,Int.toNat_natCast,show (1:ℤ).toNat=1 by rfl]
  ring

theorem C_identity (k : Nat) (hk : 3 ≤ k) : C k=(k:ℚ)/5+2*a k 1/5 := by
  have hsum : (∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), (3*a k i+(a k (i-1)+a k (i+1)))) =
    (k:ℚ) := by
    calc
      _ = ∑ _i ∈ Finset.Icc (1:ℤ) (k:ℤ), (1:ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := Finset.mem_Icc.mp hi
        linarith [recurrence k i h.1 h.2]
      _ = _ := by simp [count_interval]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,neighbor_sum] at hsum
  rw [left_zero,right_zero,endpoint_equal k hk] at hsum
  unfold C
  linarith

theorem pos_three (x z w : ℚ) (h : 3*x+z+w=0) :
    3*positivePart x ≤ positivePart (-z)+positivePart (-w) := by
  by_cases hx : x≤0
  · have h1 := pos_nonneg (-z)
    have h2 := pos_nonneg (-w)
    simp only [positivePart,max_eq_left hx]
    unfold positivePart at h1 h2
    linarith
  · have h1 := le_pos (-z)
    have h2 := le_pos (-w)
    unfold positivePart at *
    rw [max_eq_right (le_of_lt (lt_of_not_ge hx))]
    linarith

def err (k : Nat) (i : ℤ) : ℚ := 1/5-a k i
def N (k : Nat) : ℚ := ∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), positivePart (-err k i)

theorem err_rec (k : Nat) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    3*err k i+err k (i-1)+err k (i+1)=0 := by
  unfold err
  linarith [recurrence k i h1 h2]

theorem S_bound (k : Nat) (hk : 3 ≤ k) : S k ≤ 4/55 := by
  let I := Finset.Icc (1:ℤ) (k:ℤ)
  have hP : (3:ℚ)*S k ≤ ∑ i ∈ I, (positivePart (-err k (i-1))+positivePart (-err k (i+1))) := by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_Icc.mp hi
    exact pos_three _ _ _ (err_rec k i h.1 h.2)
  have hN : (3:ℚ)*N k ≤ ∑ i ∈ I, (positivePart (err k (i-1))+positivePart (err k (i+1))) := by
    unfold N
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_Icc.mp hi
    have h' : 3*(-err k i)+(-err k (i-1))+(-err k (i+1))=0 := by
      linarith [err_rec k i h.1 h.2]
    simpa only [neg_neg] using pos_three _ _ _ h'
  change 3*S k ≤ ∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), (positivePart (-err k (i-1))+positivePart (-err k (i+1))) at hP
  change 3*N k ≤ ∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), (positivePart (err k (i-1))+positivePart (err k (i+1))) at hN
  rw [neighbor_sum k (fun i => positivePart (-err k i))] at hP
  rw [neighbor_sum k (fun i => positivePart (err k i))] at hN
  have h0 : err k 0=1/5 := by simp [err,left_zero]
  have hK : err k ((k:ℤ)+1)=1/5 := by simp [err,right_zero]
  simp only [h0,hK] at hP hN
  norm_num [positivePart] at hP hN
  have h1 := endpoint_bound k hk 1 (Or.inl rfl)
  have h2 := endpoint_bound k hk k (Or.inr rfl)
  have h3 := le_pos (-err k 1)
  have h4 := le_pos (-err k k)
  have h5 := pos_nonneg (err k 1)
  have h6 := pos_nonneg (err k k)
  unfold S N err positivePart at *
  linarith

theorem strict_S (k : Nat) (hk : 3 ≤ k) : S k < 2/25 := by
  linarith [S_bound k hk]

def H (m n : Nat) : ℚ := (n:ℚ)*C m+4*a m 2

theorem difference (m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    L m n-H m n = 2*(m:ℚ)*a n 1/5-2*S m-2*S n-4*a m 2 := by
  unfold L H
  rw [C_identity n hn]
  ring

theorem strict_original (m n : Nat) (hm : 11 ≤ m) (hn : m ≤ n) :
    42/275 < L m n-H m n := by
  rw [difference m n (by omega) (by omega)]
  exact strict_gain m (a n 1) (S m) (S n) (a m 2)
    (by exact_mod_cast hm) (endpoint_bound n (by omega) 1 (Or.inl rfl))
    (strict_S m (by omega)) (strict_S n (by omega)) (second_bound m (by omega))

theorem rounded_original (m n : Nat) (hm : 15 ≤ m) (hn : m ≤ n) :
    1/2 < L m n-H m n := by
  rw [difference m n (by omega) (by omega)]
  exact rounded_gain m (a n 1) (S m) (S n) (a m 2)
    (by exact_mod_cast hm) (endpoint_bound n (by omega) 1 (Or.inl rfl))
    (strict_S m (by omega)) (strict_S n (by omega)) (second_bound m (by omega))

end IntegerDemand.Profile
#print axioms IntegerDemand.Profile.C_identity
#print axioms IntegerDemand.Profile.S_bound
#print axioms IntegerDemand.Profile.strict_original
#print axioms IntegerDemand.Profile.rounded_original
