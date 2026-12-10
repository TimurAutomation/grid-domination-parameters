import RectDualCore
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
namespace IntegerDemand.Rect
open IntegerDemand.Dual
open scoped BigOperators
abbrev Cell := ℤ × ℤ
def grid (m n : ℤ) : Finset Cell :=
  (Finset.Icc 1 m).product (Finset.Icc 1 n)
theorem mem_grid (m n : ℤ) (u : Cell) :
    u ∈ grid m n ↔ 1 ≤ u.1 ∧ u.1 ≤ m ∧ 1 ≤ u.2 ∧ u.2 ≤ n := by
  simp [grid, and_assoc]
def cross (u : Cell) : Finset Cell :=
  {u, (u.1-1,u.2), (u.1+1,u.2), (u.1,u.2-1), (u.1,u.2+1)}
def A (u v : Cell) : ℚ := if v ∈ cross u then 1 else 0
theorem cross_sym (u v : Cell) : v ∈ cross u ↔ u ∈ cross v := by
  obtain ⟨x,y⟩ := u
  obtain ⟨s,t⟩ := v
  simp only [cross, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor <;> intro h <;> rcases h with h|h|h|h|h
  all_goals rcases h with ⟨h1,h2⟩
  all_goals first | (left; constructor <;> omega) | (right; left; constructor <;> omega) | (right; right; left; constructor <;> omega) | (right; right; right; left; constructor <;> omega) | (right; right; right; right; constructor <;> omega)
theorem A_sym (u v : Cell) : A u v = A v u := by
  simp only [A, cross_sym u v]
def extend (m n : ℤ) (y : Cell → ℚ) (u : Cell) : ℚ :=
  if u ∈ grid m n then y u else 0
theorem cross_sum (u : Cell) (g : Cell → ℚ) :
    (∑ v ∈ cross u, g v) =
      g u+g (u.1-1,u.2)+g (u.1+1,u.2)+g (u.1,u.2-1)+g (u.1,u.2+1) := by
  obtain ⟨x,y⟩ := u
  simp [cross, Finset.sum_insert, Prod.mk.injEq, show x - 1 ≠ x by omega,
    show x + 1 ≠ x by omega, show x ≠ x - 1 by omega, show x ≠ x + 1 by omega,
    show x - 1 ≠ x + 1 by omega, show x + 1 ≠ x - 1 by omega,
    show y - 1 ≠ y by omega, show y + 1 ≠ y by omega, show y ≠ y - 1 by omega,
    show y ≠ y + 1 by omega, show y - 1 ≠ y + 1 by omega]
  <;> ring
theorem incidence_sum (m n : ℤ) (u : Cell) (g : Cell → ℚ) :
    (∑ v ∈ grid m n, A u v * g v) =
      ∑ v ∈ cross u, extend m n g v := by
  classical
  calc
    _ = ∑ v ∈ (grid m n).filter (· ∈ cross u), g v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : v ∈ cross u <;> simp [A,h]
    _ = ∑ v ∈ (cross u).filter (· ∈ grid m n), g v := by
      congr 1
      ext v
      simp [and_comm]
    _ = _ := by rw [Finset.sum_filter]; rfl

def boundary (m i : ℤ) : Bool := decide (i=1 ∨ i=m)
def base (a b : ℤ → ℚ) (u : Cell) : ℚ := a u.1 + b u.2 - 1/5
def correction (m n : ℤ) (a b : ℤ → ℚ) (u : Cell) : ℚ :=
  deficit (boundary m u.1) (b u.2) + deficit (boundary n u.2) (a u.1)
def y (m n : ℤ) (a b : ℤ → ℚ) (u : Cell) : ℚ :=
  base a b u - correction m n a b u

theorem correction_nonneg (m n : ℤ) (a b : ℤ → ℚ) (u : Cell) :
    0 ≤ correction m n a b u :=
  add_nonneg (deficit_nonneg ..) (deficit_nonneg ..)

theorem y_nonneg (m n : ℤ) (a b : ℤ → ℚ)
    (ha : ∀ i, 1 ≤ i → i ≤ m → 1/8 ≤ a i)
    (hb : ∀ j, 1 ≤ j → j ≤ n → 1/8 ≤ b j)
    (hae : ∀ i, i=1 ∨ i=m → 3/11 ≤ a i)
    (hbe : ∀ j, j=1 ∨ j=n → 3/11 ≤ b j)
    (u : Cell) (hu : u ∈ grid m n) :
    0 ≤ y m n a b u := by
  obtain ⟨h1,h2,h3,h4⟩ := (mem_grid m n u).mp hu
  have hh := weight_nonneg (a u.1) (b u.2) (boundary m u.1) (boundary n u.2)
    (ha _ h1 h2) (hb _ h3 h4)
    (fun h => hae _ (by simpa [boundary] using h))
    (fun h => hbe _ (by simpa [boundary] using h))
  unfold y base correction weight at *
  linarith

theorem boundary_step (m : ℤ) (a : ℤ → ℚ) (i : ℤ)
    (hm : 3 ≤ m) (h1 : 1 ≤ i) (h2 : i ≤ m)
    (a0 : a 0=0) (am : a (m+1)=0) (b : ℚ) :
    (if 1 ≤ i-1 ∧ i-1 ≤ m then a (i-1)+b-1/5 else 0) +
    (if 1 ≤ i+1 ∧ i+1 ≤ m then a (i+1)+b-1/5 else 0) =
    (a (i-1)+b-1/5)+(a (i+1)+b-1/5)-ghost (boundary m i) b := by
  by_cases hl : i=1
  · subst i
    have h : 1 ≤ (1:ℤ)+1 ∧ (1:ℤ)+1 ≤ m := by omega
    simp [boundary,ghost,a0,show (2:ℤ) ≤ m by omega]
  · by_cases hr : i=m
    · subst i
      have h : 1 ≤ m-1 ∧ m-1 ≤ m := by omega
      have h' : ¬ (1 ≤ m+1 ∧ m+1 ≤ m) := by omega
      simp [boundary,ghost,am,h,h']
    · have h : 1 ≤ i-1 ∧ i-1 ≤ m := by omega
      have h' : 1 ≤ i+1 ∧ i+1 ≤ m := by omega
      simp [boundary,ghost,hl,hr,h,h']

theorem base_sum (m n : ℤ) (a b : ℤ → ℚ)
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (a0 : a 0=0) (am : a (m+1)=0)
    (b0 : b 0=0) (bn : b (n+1)=0)
    (ha : ∀ i, 1 ≤ i → i ≤ m → 3*a i+a (i-1)+a (i+1)=1)
    (hb : ∀ j, 1 ≤ j → j ≤ n → 3*b j+b (j-1)+b (j+1)=1)
    (u : Cell) (hu : u ∈ grid m n) :
    (∑ v ∈ cross u, extend m n (base a b) v) =
      1-ghost (boundary m u.1) (b u.2)-ghost (boundary n u.2) (a u.1) := by
  obtain ⟨i,j⟩ := u
  obtain ⟨h1,h2,h3,h4⟩ := (mem_grid m n (i,j)).mp hu
  change 1 ≤ i at h1
  change i ≤ m at h2
  change 1 ≤ j at h3
  change j ≤ n at h4
  rw [cross_sum]
  simp only [extend, mem_grid, base]
  simp only [Prod.fst, Prod.snd, h1,h2,h3,h4,and_true,true_and,ite_true]
  have hx := boundary_step m a i hm h1 h2 a0 am (b j)
  have hz := boundary_step n b j hn h3 h4 b0 bn (a i)
  have H := ha i h1 h2
  have K := hb j h3 h4
  -- exchange order of a and b in the y-axis terms
  have e1 : (if 1 ≤ j-1 ∧ j-1 ≤ n then a i+b (j-1)-1/5 else 0) =
      (if 1 ≤ j-1 ∧ j-1 ≤ n then b (j-1)+a i-1/5 else 0) := by split <;> ring
  have e2 : (if 1 ≤ j+1 ∧ j+1 ≤ n then a i+b (j+1)-1/5 else 0) =
      (if 1 ≤ j+1 ∧ j+1 ≤ n then b (j+1)+a i-1/5 else 0) := by split <;> ring
  rw [e1,e2]
  linarith

theorem pack (m n : ℤ) (a b : ℤ → ℚ)
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (a0 : a 0=0) (am : a (m+1)=0)
    (b0 : b 0=0) (bn : b (n+1)=0)
    (ha : ∀ i, 1 ≤ i → i ≤ m → 3*a i+a (i-1)+a (i+1)=1)
    (hb : ∀ j, 1 ≤ j → j ≤ n → 3*b j+b (j-1)+b (j+1)=1)
    (u : Cell) (hu : u ∈ grid m n) :
    (∑ v ∈ grid m n, A u v * y m n a b v) ≤ 1 := by
  rw [incidence_sum]
  have he : ∀ v, extend m n (y m n a b) v =
    extend m n (base a b) v - extend m n (correction m n a b) v := by
    intro v
    by_cases h : v ∈ grid m n <;> simp [extend,y,h]
  simp only [he,Finset.sum_sub_distrib]
  rw [base_sum m n a b hm hn a0 am b0 bn ha hb u hu]
  have hc : correction m n a b u ≤ ∑ v ∈ cross u, extend m n (correction m n a b) v := by
    have hh := Finset.single_le_sum (f := extend m n (correction m n a b))
      (s := cross u) (fun v _ => by
        by_cases h : v ∈ grid m n <;> simp [extend,h,correction_nonneg]) (show u ∈ cross u by simp [cross])
    simpa [extend,hu] using hh
  have h1 := ghost_deficit_nonneg (boundary m u.1) (b u.2)
  have h2 := ghost_deficit_nonneg (boundary n u.2) (a u.1)
  change deficit (boundary m u.1) (b u.2) + deficit (boundary n u.2) (a u.1) ≤ ∑ v ∈ cross u, extend m n (correction m n a b) v at hc
  linarith

theorem original_grid_bound (m n : ℤ) (a b : ℤ → ℚ) (f : Cell → ℚ) (q : ℚ)
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (a0 : a 0=0) (am : a (m+1)=0) (b0 : b 0=0) (bn : b (n+1)=0)
    (har : ∀ i, 1 ≤ i → i ≤ m → 3*a i+a (i-1)+a (i+1)=1)
    (hbr : ∀ j, 1 ≤ j → j ≤ n → 3*b j+b (j-1)+b (j+1)=1)
    (ha : ∀ i, 1 ≤ i → i ≤ m → 1/8 ≤ a i)
    (hb : ∀ j, 1 ≤ j → j ≤ n → 1/8 ≤ b j)
    (hae : ∀ i, i=1 ∨ i=m → 3/11 ≤ a i)
    (hbe : ∀ j, j=1 ∨ j=n → 3/11 ≤ b j)
    (hf : ∀ u ∈ grid m n, 0 ≤ f u)
    (cover : ∀ u ∈ grid m n, q ≤ ∑ v ∈ grid m n, A u v * f v) :
    q * (∑ u ∈ grid m n, y m n a b u) ≤ ∑ v ∈ grid m n, f v :=
  weak_dual _ A f _ q A_sym hf (y_nonneg m n a b ha hb hae hbe) cover
    (pack m n a b hm hn a0 am b0 bn har hbr)
end IntegerDemand.Rect
#print axioms IntegerDemand.Rect.cross_sym
#print axioms IntegerDemand.Rect.base_sum
#print axioms IntegerDemand.Rect.pack
#print axioms IntegerDemand.Rect.original_grid_bound
