import DemandPeriod
import Mathlib.Data.Rat.Lemmas
namespace IntegerDemand.Demand
open IntegerDemand.EventualAffine
open scoped BigOperators
variable {V : Type} [Fintype V]

def fracFeasible (R : V → V → Bool) (z : V → ℚ) : Prop :=
  (∀ v, 0≤z v) ∧ ∀ u, 1≤∑ v, if R u v then z v else 0

theorem scale_integral (z : V → ℚ) (hz : ∀ v, 0≤z v) :
    ∃ d : Nat, 0<d ∧ ∃ f : V → Nat, ∀ v, (f v:ℚ)=(d:ℚ)*z v := by
  classical
  let d := ∏ v : V, (z v).den
  have hprod (S : Finset V) : 0<∏ v ∈ S, (z v).den := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih => rw [Finset.prod_insert hv]; exact Nat.mul_pos (z v).den_pos ih
  have hd : 0<d := hprod Finset.univ
  have he : ∀ v, ∃ t : Nat, (t:ℚ)=(d:ℚ)*z v := by
    intro v
    have hdiv : (z v).den ∣ d := Finset.dvd_prod_of_mem (fun v : V => (z v).den) (Finset.mem_univ v)
    obtain ⟨k,hk⟩ := hdiv
    have hden : (0:ℚ)<((z v).den:ℚ) := by exact_mod_cast (z v).den_pos
    have hnum : ((z v).num:ℚ)=z v*((z v).den:ℚ) := by
      exact (div_eq_iff (ne_of_gt hden)).mp (Rat.num_div_den (z v))
    have hnn : 0≤(z v).num := by
      exact_mod_cast (show (0:ℚ)≤((z v).num:ℚ) by rw [hnum]; exact mul_nonneg (hz v) (le_of_lt hden))
    refine ⟨k*(z v).num.toNat,?_⟩
    rw [Nat.cast_mul, hk, Nat.cast_mul]
    have hn : ((z v).num.toNat:ℚ)=((z v).num:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hnn)
    rw [hn,hnum]
    ring
  choose f hf using he
  exact ⟨d,hd,f,hf⟩

theorem scaled_point (R : V → V → Bool) (z : V → ℚ) (hz : fracFeasible R z) :
    ∃ d w : Nat, 0<d ∧ (d,w)∈points R ∧ (w:ℚ)=(d:ℚ)*(∑ v, z v) := by
  obtain ⟨d,hd,f,hf⟩ := scale_integral z hz.1
  refine ⟨d,∑ v, f v,hd,⟨f,?_,rfl⟩,?_⟩
  · intro u
    have h := mul_le_mul_of_nonneg_left (hz.2 u) (show (0:ℚ)≤(d:ℚ) by positivity)
    rw [Finset.mul_sum,mul_one] at h
    have hs : (∑ v, (if R u v then f v else 0 : Nat):ℚ)=
        ∑ v, (d:ℚ)*(if R u v then z v else 0) := by
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      cases h' : R u v <;> simp [h',hf]
    exact_mod_cast (show (d:ℚ)≤(∑ v, (if R u v then f v else 0 : Nat):ℚ) by rw [hs]; exact h)
  · push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => hf v)

theorem slope_fractional_lower (R : V → V → Bool) (g : Pair) (hp : 0<g.1)
    (hmin : ∀ x∈points R, 0≤defect g x) (z : V → ℚ) (hz : fracFeasible R z) :
    slope g≤∑ v, z v := by
  obtain ⟨d,w,hd,hw,hscale⟩ := scaled_point R z hz
  have h := affine_bound g hp 0 d w (hmin _ hw)
  simp only [Int.cast_zero,zero_div,add_zero] at h
  rw [hscale] at h
  apply (le_of_mul_le_mul_right ?_ (show (0:ℚ)<(d:ℚ) by exact_mod_cast hd))
  simpa [mul_comm] using h

theorem ray_fractional (R : V → V → Bool) (g : Pair) (hp : 0<g.1) (hg : g∈points R) :
    ∃ z : V → ℚ, fracFeasible R z ∧ ∑ v, z v=slope g := by
  obtain ⟨f,hf,hw⟩ := hg
  have hd : (0:ℚ)<(g.1:ℚ) := by exact_mod_cast hp
  refine ⟨fun v => (f v:ℚ)/(g.1:ℚ),⟨fun v => by positivity,?_⟩,?_⟩
  · intro u
    have hs : (∑ v, if R u v then (f v:ℚ)/(g.1:ℚ) else 0) =
        (∑ v, (if R u v then f v else 0 : Nat):ℚ)/(g.1:ℚ) := by
      push_cast
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      cases h : R u v <;> simp [h]
    rw [hs]
    apply (le_div_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast hf u
  · unfold slope
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    exact congrArg (fun x : ℚ => x*(g.1:ℚ)⁻¹) (by exact_mod_cast hw.symm)

theorem rational_optimum (R : V → V → Bool) (hR : ∀ u, R u u=true) :
    ∃ g : Pair, g∈points R ∧ 0<g.1 ∧
      (∃ z, fracFeasible R z ∧ ∑ v, z v=slope g) ∧
      (∀ z, fracFeasible R z → slope g≤∑ v, z v) ∧
      (∀ t, gamma R hR (t*g.1)=t*g.2) ∧
      ∃ N, ∀ q≥N, gamma R hR (q+g.1)=gamma R hR q+g.2 := by
  obtain ⟨g,hg,hp,hn,hm,ht⟩ := graph_period R hR
  exact ⟨g,hg,hp,ray_fractional R g hp hg,slope_fractional_lower R g hp hn,hm,ht⟩

theorem optimal_denominator_period (R : V → V → Bool) (hR : ∀ u, R u u=true)
    (z : V → ℚ) (hz : fracFeasible R z)
    (hopt : ∀ z', fracFeasible R z' → (∑ v, z v)≤∑ v, z' v)
    (d : Nat) (hd : 0<d) (f : V → Nat)
    (hf : ∀ v, (f v:ℚ)=(d:ℚ)*z v) :
    (∀ t, gamma R hR (t*d)=t*(∑ v, f v)) ∧
      ∃ N, ∀ q≥N, gamma R hR (q+d)=gamma R hR q+(∑ v, f v) := by
  let g : Pair := (d,∑ v, f v)
  have hg : g∈points R := by
    refine ⟨f,?_,rfl⟩
    intro u
    have h := mul_le_mul_of_nonneg_left (hz.2 u) (show (0:ℚ)≤(d:ℚ) by positivity)
    rw [Finset.mul_sum,mul_one] at h
    have hs : (∑ v, (if R u v then f v else 0 : Nat):ℚ)=
        ∑ v, (d:ℚ)*(if R u v then z v else 0) := by
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      cases h' : R u v <;> simp [h',hf]
    exact_mod_cast (show (d:ℚ)≤(∑ v, (if R u v then f v else 0 : Nat):ℚ) by rw [hs]; exact h)
  have hcost : slope g=∑ v, z v := by
    unfold slope
    change ((∑ v, f v : Nat):ℚ)/(d:ℚ)=_
    push_cast
    simp only [hf,←Finset.mul_sum]
    field_simp [show (d:ℚ)≠0 by exact_mod_cast (Nat.ne_of_gt hd)]
  have hn : ∀ x∈points R, 0≤defect g x := by
    intro x hx
    by_cases h : 0<x.1
    · obtain ⟨z',hz',hc⟩ := ray_fractional R x h hx
      have hh := hopt z' hz'
      rw [←hcost,hc] at hh
      unfold slope at hh
      have h1 : (0:ℚ)<(g.1:ℚ) := by exact_mod_cast hd
      have h2 : (0:ℚ)<(x.1:ℚ) := by exact_mod_cast h
      have hm := (div_le_div_iff₀ h1 h2).mp hh
      unfold defect
      exact_mod_cast (show (0:ℚ)≤(g.1:ℚ)*(x.2:ℚ)-(g.2:ℚ)*(x.1:ℚ) by nlinarith only [hm])
    · have hx0 : x.1=0 := by omega
      unfold defect
      rw [hx0]
      simp
      positivity
  exact ⟨period_multiples R hR g hg hd hn,chosen_period R hR g hg hd hn⟩
end IntegerDemand.Demand
#print axioms IntegerDemand.Demand.rational_optimum
#print axioms IntegerDemand.Demand.optimal_denominator_period
