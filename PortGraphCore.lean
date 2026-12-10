import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! TruncatedSquare B01 reusable formal core. The finite weighted relation is abstract.
The geometric capacity/finite graph bridge and infinite density passage are separate
analytic obligations, not conclusions of this file alone. -/
namespace TruncatedSquare
open scoped BigOperators

theorem clip_reception {ι : Type} (T : Finset ι) (w : ι → ℕ) (r : ℕ)
    (h : r ≤ ∑ v ∈ T, w v) : r ≤ ∑ v ∈ T, min r (w v) := by
  classical
  by_cases hx : ∃ v ∈ T, r ≤ w v
  · obtain ⟨v,hv,hw⟩ := hx
    calc
      r = min r (w v) := (min_eq_left hw).symm
      _ ≤ ∑ u ∈ T, min r (w u) := Finset.single_le_sum (f := fun u => min r (w u)) (fun _ _ => Nat.zero_le _) hv
  · have he : (∑ v ∈ T, min r (w v)) = ∑ v ∈ T, w v := by
      apply Finset.sum_congr rfl
      intro v hv
      apply min_eq_right
      exact Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hx ⟨v,hv,h⟩))
    rw [he]
    exact h

theorem weighted_capacity_bound {ι κ : Type} (T : Finset ι) (V : Finset κ)
    (w : ι → κ → ℕ) (r K : ℕ)
    (coverage : ∀ u ∈ V, r ≤ ∑ v ∈ T, w v u)
    (budget : ∀ v ∈ T, (∑ u ∈ V, min r (w v u)) ≤ K) :
    r * V.card ≤ K * T.card := by
  calc
    r * V.card = ∑ _u ∈ V, r := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ V, ∑ v ∈ T, min r (w v u) :=
      Finset.sum_le_sum (fun u hu => clip_reception T (fun v => w v u) r (coverage u hu))
    _ = ∑ v ∈ T, ∑ u ∈ V, min r (w v u) := Finset.sum_comm
    _ ≤ ∑ _v ∈ T, K := Finset.sum_le_sum budget
    _ = K * T.card := by simp [Nat.mul_comm]

theorem all_towers_feasibility {ι κ : Type} (V : Finset ι) (U : Finset κ)
    (w : ι → κ → ℕ) (r : ℕ) :
    (∃ T : Finset ι, T ⊆ V ∧ ∀ u ∈ U, r ≤ ∑ v ∈ T, w v u) ↔
      (∀ u ∈ U, r ≤ ∑ v ∈ V, w v u) := by
  constructor
  · rintro ⟨T,hs,h⟩ u hu
    exact le_trans (h u hu) (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
  · intro h
    exact ⟨V,Finset.Subset.rfl,h⟩

theorem disjoint_removal_feasible {ι κ : Type} [DecidableEq ι]
    (V R : Finset ι) (U : Finset κ) (w : ι → κ → ℕ) (r : ℕ)
    (_hR : R ⊆ V)
    (all : ∀ u ∈ U, r ≤ ∑ v ∈ V, w v u)
    (individual : ∀ v ∈ R, ∀ u ∈ U, r ≤ ∑ z ∈ V.erase v, w z u)
    (disjoint : ∀ u ∈ U, ∀ v ∈ R, ∀ z ∈ R, w v u > 0 → w z u > 0 → v = z) :
    ∀ u ∈ U, r ≤ ∑ v ∈ V \ R, w v u := by
  intro u hu
  by_cases h : ∃ v ∈ R, w v u > 0
  · obtain ⟨v,hv,hpos⟩ := h
    have hs : V \ R ⊆ V.erase v := by
      intro z hz
      have hzv := (Finset.mem_sdiff.mp hz).1
      have hzr := (Finset.mem_sdiff.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun e => hzr (e ▸ hv),hzv⟩
    have he : (∑ z ∈ V \ R, w z u) = ∑ z ∈ V.erase v, w z u := by
      apply Finset.sum_subset hs
      intro z hz hn
      have hzv := (Finset.mem_erase.mp hz).2
      have hzr : z ∈ R := by
        by_contra hnR
        exact hn (Finset.mem_sdiff.mpr ⟨hzv,hnR⟩)
      by_contra hne
      have hzpos : w z u > 0 := Nat.pos_of_ne_zero hne
      exact (Finset.mem_erase.mp hz).1 ((disjoint u hu v hv z hzr hpos hzpos).symm)
    rw [he]
    exact individual v hv u hu
  · have he : (∑ z ∈ V \ R, w z u) = ∑ z ∈ V, w z u := by
      apply Finset.sum_subset (fun z hz => (Finset.mem_sdiff.mp hz).1)
      intro z hz hn
      have hzR : z ∈ R := by
        by_contra hnR
        exact hn (Finset.mem_sdiff.mpr ⟨hz,hnR⟩)
      exact Nat.eq_zero_of_not_pos (fun hp => h ⟨z,hzR,hp⟩)
    rw [he]
    exact all u hu

theorem strict_clipped_budget {ι : Type} (B : Finset ι) (w : ι → ℕ) (r : ℕ)
    (h : ∃ v ∈ B, w v < r) :
    (∑ v ∈ B, min r (w v)) < r * B.card := by
  obtain ⟨v,hv,hw⟩ := h
  have hlt : (∑ u ∈ B, min r (w u)) < ∑ _u ∈ B, r :=
    Finset.sum_lt_sum (fun u hu => min_le_left _ _) ⟨v,hv,by simpa [min_eq_right (Nat.le_of_lt hw)] using hw⟩
  simpa [Nat.mul_comm] using hlt

def ballFormula (s : ℕ) : ℕ := (4*s*s+4*s+5)/3

theorem ball_mod0 (k : ℕ) : ballFormula (3*k) = 12*k*k+4*k+1 := by
  unfold ballFormula
  have h : 4*(3*k)*(3*k)+4*(3*k)+5 = 3*(12*k*k+4*k+1)+2 := by ring
  rw [h]; omega

theorem ball_mod1 (k : ℕ) : ballFormula (3*k+1) = 12*k*k+12*k+4 := by
  unfold ballFormula
  have h : 4*(3*k+1)*(3*k+1)+4*(3*k+1)+5 = 3*(12*k*k+12*k+4)+1 := by ring
  rw [h]; omega

theorem ball_mod2 (k : ℕ) : ballFormula (3*k+2) = 12*k*k+20*k+9 := by
  unfold ballFormula
  have h : 4*(3*k+2)*(3*k+2)+4*(3*k+2)+5 = 3*(12*k*k+20*k+9) + 2 := by ring
  rw [h]; omega

def capacity (t r : ℕ) : ℕ := ((List.range t).drop (t-r)).foldl (fun acc s => acc + ballFormula s) 0

theorem portCapacityIdentities :
    capacity 3 2 = 13 ∧ capacity 3 3 = 14 ∧ capacity 4 1 = 17 ∧ capacity 3 1 = 9 := by decide

end TruncatedSquare

#print axioms TruncatedSquare.clip_reception
#print axioms TruncatedSquare.weighted_capacity_bound
#print axioms TruncatedSquare.all_towers_feasibility
#print axioms TruncatedSquare.disjoint_removal_feasible
#print axioms TruncatedSquare.strict_clipped_budget
#print axioms TruncatedSquare.ball_mod0
#print axioms TruncatedSquare.ball_mod1
#print axioms TruncatedSquare.ball_mod2
#print axioms TruncatedSquare.portCapacityIdentities
