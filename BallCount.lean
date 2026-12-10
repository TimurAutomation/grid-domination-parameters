import ShellBaseCheck0
import ShellBaseCheck1
import ShellBaseCheck2
import MetricTransport
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

theorem shell_base (k : Nat) (hk : k<18) : (shell k).card=shellCount k := by
  rw [base_shell_exact k hk,Finset.card_map]
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base_0
  · exact base_1
  · exact base_2
  · exact base_3
  · exact base_4
  · exact base_5
  · exact base_6
  · exact base_7
  · exact base_8
  · exact base_9
  · exact base_10
  · exact base_11
  · exact base_12
  · exact base_13
  · exact base_14
  · exact base_15
  · exact base_16
  · exact base_17

theorem shell_exact_count (k : Nat) : (shell k).card=shellCount k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k<18
    · exact shell_base k hk
    · have h1 : 6≤k-12 := by omega
      have h2 : k-12<k := by omega
      have he : k-12+12=k := by omega
      have h3 := shell_recurrence (k-12) h1
      have h4 := shellCount_shift (k-12) (by omega)
      rw [ih _ h2,he] at h3
      rw [he] at h4
      omega

theorem ball_split (k : Nat) : ball root (k+1)=ball root k ∪ shell (k+1) := by
  ext v
  simp only [Finset.mem_union,exact_ball,mem_shell]
  omega

theorem ball_disjoint (k : Nat) : Disjoint (ball root k) (shell (k+1)) := by
  rw [Finset.disjoint_left]
  intro v hv hs
  have h1 := (exact_ball v k).mp hv
  have h2 := (mem_shell v (k+1)).mp hs
  omega

def ballCount (k : Nat) : Nat :=
  let q := k/3
  if k%3=0 then 12*q*q+4*q+1
  else if k%3=1 then 12*q*q+12*q+4
  else 12*q*q+20*q+9

theorem ballCount_succ (k : Nat) : ballCount (k+1)=ballCount k+shellCount (k+1) := by
  let q := k/3
  have hq : k=3*q+k%3 := by dsimp [q]; omega
  have hr : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  have hn : k+1≠0 := by omega
  rcases hr with h|h|h
  · have h1 : (k+1)/3=q := by omega
    have h2 : (k+1)%3=1 := by omega
    simp [ballCount,shellCount,h,h1,h2,hn,q]
    ring
  · have h1 : (k+1)/3=q := by omega
    have h2 : (k+1)%3=2 := by omega
    simp [ballCount,shellCount,h,h1,h2,hn,q]
    ring
  · have h1 : (k+1)/3=q+1 := by omega
    have h2 : (k+1)%3=0 := by omega
    simp [ballCount,shellCount,h,h1,h2,hn,q]
    ring

theorem ball_closed_formula (k : Nat) : ballCount k=(4*k*k+4*k+5)/3 := by
  let q := k/3
  have hq : k=3*q+k%3 := by dsimp [q]; omega
  have hr : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases hr with h|h|h
  · have he : k=3*q := by omega
    have hnum : 4*k*k+4*k+5=3*(12*q*q+4*q+1)+2 := by rw [he]; ring
    simp only [ballCount,h,ite_true]
    change 12*q*q+4*q+1=_
    rw [hnum]
    omega
  · have he : k=3*q+1 := by omega
    have hnum : 4*k*k+4*k+5=3*(12*q*q+12*q+4)+1 := by rw [he]; ring
    simp [ballCount,h]
    change 12*q*q+12*q+4=_
    rw [hnum]
    omega
  · have he : k=3*q+2 := by omega
    have hnum : 4*k*k+4*k+5=3*(12*q*q+20*q+9)+2 := by rw [he]; ring
    simp [ballCount,h]
    change 12*q*q+20*q+9=_
    rw [hnum]
    omega

theorem root_ball_count (k : Nat) : (ball root k).card=ballCount k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [ball_split k,Finset.card_union_of_disjoint (ball_disjoint k),ih,shell_exact_count,ballCount_succ]

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.shell_exact_count
#print axioms TruncatedSquare.Proof.Shell.root_ball_count
#print axioms TruncatedSquare.Proof.Shell.ball_closed_formula
