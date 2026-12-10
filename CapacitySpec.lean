import CapacityExact
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
namespace TruncatedSquare.Proof.Capacity
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Rect TruncatedSquare.Proof.Shell TruncatedSquare.Proof.Metric
open scoped BigOperators

theorem reach_box (u v : V) (k : Nat) (h : Reach u k v) :
    u.x-k≤v.x ∧ v.x≤u.x+k ∧ u.y-k≤v.y ∧ v.y≤u.y+k := by
  induction k generalizing v with
  | zero =>
    change u=v at h
    subst v
    simp
  | succ k ih =>
    rcases h with h|⟨w,hw,hv⟩
    · obtain ⟨h1,h2,h3,h4⟩ := ih v h
      push_cast
      omega
    · obtain ⟨h1,h2,h3,h4⟩ := ih w hw
      rcases hv with rfl|rfl|rfl
      · simp [left]; omega
      · simp [right]; omega
      · rcases w with ⟨x,y,a⟩
        cases a <;> simp [bridge] at * <;> omega

theorem central_full_ball (m n k : Nat) (hm : 2*k+2≤m) (hn : 2*k+2≤n) :
    let u : V := ⟨(k:Int)+1,(k:Int)+1,.N⟩
    u∈rectangle m n ∧ ball u k⊆rectangle m n := by
  dsimp only
  constructor
  · rw [rectangle_inside]
    simp [Inside]
    omega
  · intro v hv
    have h := reach_box _ v k ((mem_ball _ _ _).mp hv)
    rw [rectangle_inside]
    rcases v with ⟨x,y,a⟩
    cases a <;> simp [Inside] at * <;> omega

theorem sharp_capacity (m n k r : Nat) (hm : 2*k+2≤m) (hn : 2*k+2≤n) :
    K (rectangle m n) (k+1) r=cap (k+1) r := by
  let u : V := ⟨(k:Int)+1,(k:Int)+1,.N⟩
  have h := central_full_ball m n k hm hn
  have he := finite_budget_full (rectangle m n) u (k+1) r (by simpa using h.2)
  apply le_antisymm (finite_max_le _ _ _)
  rw [←he]
  exact Finset.le_sup (f:=fun v => finiteBudget (rectangle m n) v (k+1) r) h.1

theorem ballCount_pos (k : Nat) : 0<ballCount k := by
  unfold ballCount
  split_ifs <;> positivity

theorem cap_pos (k r : Nat) : 0<cap (k+1) (r+1) := by
  rw [cap_succ]
  have h := ballCount_pos k
  omega

theorem finite_K_pos (m n k r : Nat) (hm : 0<m) (hn : 0<n) :
    0<K (rectangle m n) (k+1) (r+1) := by
  let u : V := ⟨0,0,.N⟩
  have hu : u∈rectangle m n := by rw [rectangle_inside]; simp [u,Inside]; omega
  have hv : u∈rectangle m n∩ball u k := Finset.mem_inter.mpr ⟨hu,TruncatedSquare.Proof.Packing.ball_reflexive _ _⟩
  have hcard : 0<(rectangle m n∩ball u k).card := Finset.card_pos.mpr ⟨u,hv⟩
  have hh := Finset.le_sup (f:=fun v => finiteBudget (rectangle m n) v (k+1) (r+1)) hu
  change finiteBudget (rectangle m n) u (k+1) (r+1)≤K (rectangle m n) (k+1) (r+1) at hh
  rw [finiteBudget] at hh
  omega

theorem finite_ceil_bounds (m n k r : Nat) (hm : 0<m) (hn : 0<n) (T : Finset V)
    (h : Covers (rectangle m n) T (k+1) (r+1)) :
    ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/cap (k+1) (r+1)⌉
      ≤ ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/K (rectangle m n) (k+1) (r+1)⌉ ∧
    ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/K (rectangle m n) (k+1) (r+1)⌉≤(T.card:Int) := by
  have hp : (0:ℚ)<cap (k+1) (r+1) := by exact_mod_cast cap_pos k r
  have hq : (0:ℚ)<K (rectangle m n) (k+1) (r+1) := by exact_mod_cast finite_K_pos m n k r hm hn
  have hK : (K (rectangle m n) (k+1) (r+1):ℚ)≤cap (k+1) (r+1) := by exact_mod_cast finite_max_le (rectangle m n) (k+1) (r+1)
  have hh := (finite_product_bounds m n T (k+1) (r+1) h).1
  constructor
  · apply Int.ceil_mono
    apply (div_le_div_iff₀ hp hq).mpr
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  · apply Int.ceil_le.mpr
    apply (div_le_iff₀ hq).mpr
    exact_mod_cast (show (r+1)*(4*m*n+2*m+2*n)≤T.card*K (rectangle m n) (k+1) (r+1) by simpa [Nat.mul_comm] using hh)

theorem strict_real_bound (N k s : Nat) (hN : 0<N) :
    (N:ℚ)/ballCount (k+1)<((s+2:Nat):ℚ)*N/cap (k+2) (s+2) := by
  have hB : (0:ℚ)<ballCount (k+1) := by exact_mod_cast ballCount_pos (k+1)
  have hC : (0:ℚ)<cap (k+2) (s+2) := by exact_mod_cast cap_pos (k+1) (s+1)
  have h : (cap (k+2) (s+2):ℚ)<((s+2:Nat):ℚ)*ballCount (k+1) := by exact_mod_cast cap_strict k s
  apply (div_lt_div_iff₀ hB hC).mpr
  calc
    (N:ℚ)*cap (k+2) (s+2)<(N:ℚ)*(((s+2:Nat):ℚ)*ballCount (k+1)) :=
      mul_lt_mul_of_pos_left h (by exact_mod_cast hN)
    _ = _ := by ring

theorem strict_integer_bound (N k s : Nat)
    (h : N*((s+2)*ballCount (k+1)-cap (k+2) (s+2))≥cap (k+2) (s+2)*ballCount (k+1)) :
    ⌈(N:ℚ)/ballCount (k+1)⌉<⌈((s+2:Nat):ℚ)*N/cap (k+2) (s+2)⌉ := by
  have hB : (0:ℚ)<ballCount (k+1) := by exact_mod_cast ballCount_pos (k+1)
  have hC : (0:ℚ)<cap (k+2) (s+2) := by exact_mod_cast cap_pos (k+1) (s+1)
  have h0 := le_of_lt (cap_strict k s)
  have hh : (cap (k+2) (s+2):ℚ)*(ballCount (k+1):ℚ) ≤
      (N:ℚ)*(((s+2:Nat):ℚ)*ballCount (k+1)-cap (k+2) (s+2)) := by
    exact_mod_cast (show cap (k+2) (s+2)*ballCount (k+1)≤N*((s+2)*ballCount (k+1)-cap (k+2) (s+2)) from h)
  have he : (N:ℚ)/ballCount (k+1)+1≤((s+2:Nat):ℚ)*N/cap (k+2) (s+2) := by
    apply (le_div_iff₀ hC).mpr
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    apply (le_of_sub_nonneg ?_)
    field_simp [ne_of_gt hB]
    nlinarith only [hh]
  have hc := Int.ceil_mono he
  rw [Int.ceil_add_one] at hc
  omega

theorem Q4_main (m n k r : Nat) (hm : 0<m) (hn : 0<n) :
    (∀ v, (ball v k).card=(4*k*k+4*k+5)/3) ∧
    (∀ v, budget v (k+1) (r+1)=cap (k+1) (r+1)) ∧
    (∀ T, Covers (rectangle m n) T (k+1) (r+1) ↔
      T⊆rectangle m n ∧ ∀ u∈rectangle m n,r+1≤∑ v∈T,intrinsicSignal m n v u (k+1)) ∧
    (∀ T, Covers (rectangle m n) T (k+1) (r+1) →
      ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/cap (k+1) (r+1)⌉
        ≤ ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/K (rectangle m n) (k+1) (r+1)⌉ ∧
      ⌈((r+1:Nat):ℚ)*(4*m*n+2*m+2*n:Nat)/K (rectangle m n) (k+1) (r+1)⌉≤(T.card:Int)) ∧
    (2*k+2≤m → 2*k+2≤n → K (rectangle m n) (k+1) (r+1)=cap (k+1) (r+1)) :=
  ⟨fun v => all_ball_count v k,fun v => budget_exact v _ _,
    fun T => covers_intrinsic m n hm hn T _ _,
    fun T => finite_ceil_bounds m n k r hm hn T,sharp_capacity m n k (r+1)⟩

theorem Q3_main (m n k s : Nat) (hm : 0<m) (hn : 0<n) :
    let N := 4*m*n+2*m+2*n
    (N:ℚ)/ballCount (k+1)<((s+2:Nat):ℚ)*N/cap (k+2) (s+2) ∧
    (N*((s+2)*ballCount (k+1)-cap (k+2) (s+2))≥cap (k+2) (s+2)*ballCount (k+1) →
      ⌈(N:ℚ)/ballCount (k+1)⌉<⌈((s+2:Nat):ℚ)*N/cap (k+2) (s+2)⌉) ∧
    (∀ T, Covers (rectangle m n) T (k+2) (s+2) →
      ⌈((s+2:Nat):ℚ)*N/cap (k+2) (s+2)⌉≤(T.card:Int)) := by
  dsimp only
  have hN : 0<4*m*n+2*m+2*n := by omega
  refine ⟨strict_real_bound _ k s hN,strict_integer_bound _ k s,?_⟩
  intro T h
  have hh := finite_ceil_bounds m n (k+1) (s+1) hm hn T h
  exact hh.1.trans hh.2

end TruncatedSquare.Proof.Capacity
#print axioms TruncatedSquare.Proof.Capacity.Q3_main
#print axioms TruncatedSquare.Proof.Capacity.Q4_main
