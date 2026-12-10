import RectProfiles
namespace IntegerDemand.Profile
open IntegerDemand.Rect IntegerDemand.Dual
open scoped BigOperators

def C (k : Nat) : ℚ := ∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), a k i
def S (k : Nat) : ℚ := ∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), positivePart (1/5-a k i)
def L (m n : Nat) : ℚ := (n:ℚ)*C m+(m:ℚ)*C n-(m:ℚ)*(n:ℚ)/5-2*S m-2*S n

theorem boundary_filter (k : Nat) (hk : 3 ≤ k) :
    ((Finset.Icc (1:ℤ) (k:ℤ)).filter (fun i => boundary k i = true)) =
      {1,(k:ℤ)} := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_Icc,boundary,decide_eq_true_eq,
    Finset.mem_insert,Finset.mem_singleton]
  omega

theorem count_interval (k : Nat) :
    (Finset.Icc (1:ℤ) (k:ℤ)).card=k := by
  rw [Int.card_Icc]
  omega

theorem deficit_sum (k : Nat) (hk : 3 ≤ k) (b : ℚ) :
    (∑ i ∈ Finset.Icc (1:ℤ) (k:ℤ), deficit (boundary k i) b) =
      2*positivePart (1/5-b) := by
  unfold deficit
  rw [← Finset.sum_filter, boundary_filter k hk]
  simp [Finset.sum_insert, show (1:ℤ) ≠ k by omega]

theorem mass (m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (∑ u ∈ grid m n, y m n (a m) (a n) u) = L m n := by
  unfold grid
  have hp := Finset.sum_product (Finset.Icc (1:ℤ) (m:ℤ)) (Finset.Icc (1:ℤ) (n:ℤ)) (y m n (a m) (a n))
  refine hp.trans ?_
  simp only [y,base,correction,Prod.fst,Prod.snd,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, count_interval]
  -- First expand all separated row/column sums.
  have hc : (∑ i ∈ Finset.Icc (1:ℤ) (m:ℤ),
      (n:ℚ)*a m i) = (n:ℚ)*C m := by rw [C,Finset.mul_sum]
  have hd : (∑ i ∈ Finset.Icc (1:ℤ) (m:ℤ),
      ∑ j ∈ Finset.Icc (1:ℤ) (n:ℤ), deficit (boundary m i) (a n j)) =
      2*S n := by
    rw [Finset.sum_comm]
    simp only [deficit_sum m hm, S,Finset.mul_sum]
  have he : (∑ i ∈ Finset.Icc (1:ℤ) (m:ℤ),
      ∑ j ∈ Finset.Icc (1:ℤ) (n:ℤ), deficit (boundary n j) (a m i)) =
      2*S m := by simp only [deficit_sum n hn, S,Finset.mul_sum]
  rw [hc,hd,he]
  simp [L,C,count_interval]
  ring

theorem lower_all (m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (f : Cell → ℚ) (q : ℚ)
    (hf : ∀ u ∈ grid m n, 0 ≤ f u)
    (cover : ∀ u ∈ grid m n, q ≤ ∑ v ∈ grid m n, A u v * f v) :
    q*L m n ≤ ∑ v ∈ grid m n, f v := by
  have h := grid_bound m n hm hn f q hf cover
  rw [mass m n hm hn] at h
  exact h
end IntegerDemand.Profile
#print axioms IntegerDemand.Profile.mass
#print axioms IntegerDemand.Profile.lower_all
