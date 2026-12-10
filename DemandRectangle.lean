import DemandRational
namespace IntegerDemand.Demand
open IntegerDemand.Rect IntegerDemand.Spec IntegerDemand.EventualAffine
open scoped BigOperators
abbrev Vertex (m n : Nat) := {u : Cell // u∈grid m n}
def rectR (m n : Nat) (u v : Vertex m n) : Bool := decide (v.val∈cross u.val)
theorem rectR_self (m n : Nat) (u : Vertex m n) : rectR m n u u=true := by
  simp [rectR,cross]
theorem subtype_sum (m n : Nat) (g : Cell → Nat) :
    (∑ v : Vertex m n, g v.val)=∑ v∈grid m n, g v := by
  exact Finset.sum_coe_sort (grid m n) g
theorem rect_recv (m n : Nat) (f : Cell → Nat) (u : Vertex m n) :
    (∑ v : Vertex m n, if rectR m n u v then f v.val else 0)=reception m n f u.val := by
  unfold rectR reception
  simp only [decide_eq_true_eq]
  exact subtype_sum m n (fun v => if v∈cross u.val then f v else 0)
noncomputable def extendWeight (m n : Nat) (f : Vertex m n → Nat) (u : Cell) : Nat :=
  if h : u∈grid m n then f ⟨u,h⟩ else 0
theorem extendWeight_eq (m n : Nat) (f : Vertex m n → Nat) (u : Vertex m n) :
    extendWeight m n f u.val=f u := by simp [extendWeight,u.property]
theorem rect_points (m n q w : Nat) :
    (q,w)∈points (rectR m n) ↔ ∃ f : Cell → Nat, feasible m n q f ∧ total m n f=w := by
  constructor
  · rintro ⟨f,hf,hw⟩
    let F := extendWeight m n f
    refine ⟨F,?_,?_⟩
    · intro u hu
      rw [←rect_recv m n F ⟨u,hu⟩]
      simpa only [F,extendWeight_eq] using hf ⟨u,hu⟩
    · unfold total
      rw [←subtype_sum]
      simpa only [F,extendWeight_eq] using hw.symm
  · rintro ⟨f,hf,hw⟩
    refine ⟨fun v => f v.val,?_,?_⟩
    · intro u
      rw [rect_recv]
      exact hf u.val u.property
    · rw [subtype_sum]
      exact hw.symm

noncomputable def rectGamma (m n q : Nat) : Nat :=
  gamma (rectR m n) (rectR_self m n) q
theorem rectGamma_exact (m n q : Nat) :
    (∃ f : Cell → Nat, feasible m n q f ∧ total m n f=rectGamma m n q) ∧
    ∀ f : Cell → Nat, feasible m n q f → rectGamma m n q≤total m n f := by
  constructor
  · exact (rect_points m n q _).mp (gamma_mem (rectR m n) (rectR_self m n) q)
  · intro f hf
    exact gamma_le (rectR m n) (rectR_self m n) q _ ((rect_points m n q _).mpr ⟨f,hf,rfl⟩)

theorem rectangle_period (m n : Nat) :
    ∃ d w : Nat, 0<d ∧
      (∃ z : Vertex m n → ℚ, fracFeasible (rectR m n) z ∧ ∑ v,z v=(w:ℚ)/(d:ℚ)) ∧
      (∀ z, fracFeasible (rectR m n) z → (w:ℚ)/(d:ℚ)≤∑ v,z v) ∧
      (∀ t, rectGamma m n (t*d)=t*w) ∧
      ∃ N, ∀ q≥N, rectGamma m n (q+d)=rectGamma m n q+w := by
  obtain ⟨⟨d,w⟩,hg,hp,hex,hl,hm,ht⟩ := rational_optimum (rectR m n) (rectR_self m n)
  exact ⟨d,w,hp,hex,hl,hm,ht⟩

theorem rectangle_lower (m n q : Nat) (hm : 3≤m) (hn : 3≤n) :
    ⌈(q:ℚ)*IntegerDemand.Profile.L m n⌉≤(rectGamma m n q:ℤ) := by
  obtain ⟨f,hf,he⟩ := (rectGamma_exact m n q).1
  rw [←he]
  exact integer_bound m n q hm hn f hf

theorem rectangle_optimal_denominator (m n : Nat) (z : Vertex m n → ℚ)
    (hz : fracFeasible (rectR m n) z)
    (ho : ∀ z', fracFeasible (rectR m n) z' → (∑ v,z v)≤∑ v,z' v)
    (d : Nat) (hd : 0<d) (f : Vertex m n → Nat)
    (hf : ∀ v, (f v:ℚ)=(d:ℚ)*z v) :
    (∀ t, rectGamma m n (t*d)=t*(∑ v,f v)) ∧
    ∃ N, ∀ q≥N, rectGamma m n (q+d)=rectGamma m n q+(∑ v,f v) :=
  optimal_denominator_period (rectR m n) (rectR_self m n) z hz ho d hd f hf
end IntegerDemand.Demand
#print axioms IntegerDemand.Demand.rectGamma_exact
#print axioms IntegerDemand.Demand.rectangle_period
#print axioms IntegerDemand.Demand.rectangle_lower
#print axioms IntegerDemand.Demand.rectangle_optimal_denominator
