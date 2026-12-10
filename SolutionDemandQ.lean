import DemandRectangle
namespace IntegerDemand.Proof.DemandSpec
open IntegerDemand.Rect IntegerDemand.Spec IntegerDemand.Demand
open scoped BigOperators
theorem main (m n : Nat) (hm : 3≤m) (hn : 3≤n) :
    (∀ q : Nat, (∃ f : Cell → Nat, feasible m n q f ∧ total m n f=rectGamma m n q) ∧
      (∀ f : Cell → Nat, feasible m n q f → rectGamma m n q≤total m n f) ∧
      (⌈(q:ℚ)*IntegerDemand.Profile.L m n⌉≤(rectGamma m n q:ℤ))) ∧
    (∃ d w : Nat, 0<d ∧
      (∃ z : Vertex m n → ℚ, fracFeasible (rectR m n) z ∧ ∑ v,z v=(w:ℚ)/(d:ℚ)) ∧
      (∀ z, fracFeasible (rectR m n) z → (w:ℚ)/(d:ℚ)≤∑ v,z v) ∧
      (∀ t, rectGamma m n (t*d)=t*w) ∧
      ∃ N, ∀ q≥N, rectGamma m n (q+d)=rectGamma m n q+w) ∧
    (∀ (z : Vertex m n → ℚ), fracFeasible (rectR m n) z →
      (∀ z', fracFeasible (rectR m n) z' → (∑ v,z v)≤∑ v,z' v) →
      ∀ (d : Nat), 0<d → ∀ (f : Vertex m n → Nat),
      (∀ v, (f v:ℚ)=(d:ℚ)*z v) →
      (∀ t, rectGamma m n (t*d)=t*(∑ v,f v)) ∧
      ∃ N, ∀ q≥N, rectGamma m n (q+d)=rectGamma m n q+(∑ v,f v)) := by
  refine ⟨?_,rectangle_period m n,?_⟩
  · intro q
    exact ⟨(rectGamma_exact m n q).1,(rectGamma_exact m n q).2,rectangle_lower m n q hm hn⟩
  · intro z hz ho d hd f hf
    exact rectangle_optimal_denominator m n z hz ho d hd f hf
end IntegerDemand.Proof.DemandSpec
#print axioms IntegerDemand.Proof.DemandSpec.main
