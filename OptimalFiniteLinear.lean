import OptimalLinearTail
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
namespace IntegerDemand.EventualAffine
open AddSubmonoid

def slope (g : Pair) : ℚ := (g.2:ℚ)/(g.1:ℚ)

theorem minimum_slope (G : Finset Pair) (hG : ∃ g∈G, 0<g.1) :
    ∃ g∈G, 0<g.1 ∧ ∀ u∈G, 0≤defect g u := by
  classical
  let S := G.filter (fun g => 0<g.1)
  have hs : S.Nonempty := by
    obtain ⟨g,hg,hpos⟩ := hG
    exact ⟨g,Finset.mem_filter.mpr ⟨hg,hpos⟩⟩
  let T := S.image slope
  have ht : T.Nonempty := hs.image _
  obtain ⟨g,hg,he⟩ := Finset.mem_image.mp (Finset.min'_mem T ht)
  have hg' := Finset.mem_filter.mp hg
  refine ⟨g,hg'.1,hg'.2,?_⟩
  intro u hu
  by_cases h : 0<u.1
  · have hm := Finset.min'_le T (slope u) (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,h⟩,rfl⟩)
    rw [←he] at hm
    have hgpos : (0:ℚ)<(g.1:ℚ) := by exact_mod_cast hg'.2
    have hupos : (0:ℚ)<(u.1:ℚ) := by exact_mod_cast h
    have hmul := (div_le_div_iff₀ hgpos hupos).mp hm
    have hn : g.2*u.1≤u.2*g.1 := by exact_mod_cast hmul
    unfold defect
    apply sub_nonneg.mpr
    rw [mul_comm (g.1:Int)]
    exact_mod_cast hn
  · have hu0 : u.1=0 := by omega
    unfold defect
    rw [hu0]
    simp
    positivity

theorem no_positive_length (G : Finset Pair) (hG : ¬∃ g∈G, 0<g.1)
    (u : Pair) (hu : u∈closure (↑G : Set Pair)) : u.1=0 := by
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx =>
    by_contra hn
    exact hG ⟨x,hx,by omega⟩
  | zero => rfl
  | add a b _ _ ha hb =>
    change a.1+b.1=0
    omega

/-- Each finite-generated linear set either has only one possible length
or admits exact attained eventual affine minima on every feasible residue. -/
theorem finite_linear_tail (base : Pair) (G : Finset Pair) :
    (∀ x, linearPoint base (↑G : Set Pair) x → x.1=base.1) ∨
    ∃ g∈G, 0<g.1 ∧ ∀ r : Nat,
      (¬∃ x, linearPoint base (↑G : Set Pair) x ∧ x.1%g.1=r) ∨
      ∃ c : Int, ∃ N : Nat, ∀ n≥N, n%g.1=r →
      (∃ w : Nat, linearPoint base (↑G : Set Pair) (n,w) ∧ defect g (n,w)=c) ∧
      ∀ w : Nat, linearPoint base (↑G : Set Pair) (n,w) → c≤defect g (n,w) := by
  classical
  by_cases hG : ∃ g∈G, 0<g.1
  · obtain ⟨g,hg,hpos,hmin⟩ := minimum_slope G hG
    exact Or.inr ⟨g,hg,hpos,fun r => linear_affine_tail base (↑G : Set Pair) g hg hpos hmin r⟩
  · left
    rintro x ⟨u,hu,rfl⟩
    change base.1+u.1=base.1
    rw [no_positive_length G hG u hu,Nat.add_zero]

end IntegerDemand.EventualAffine
#print axioms IntegerDemand.EventualAffine.finite_linear_tail
