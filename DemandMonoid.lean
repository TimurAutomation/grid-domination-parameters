import RectSpec
import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.Group.Submonoid.Basic
namespace IntegerDemand.Demand
open AddSubmonoid
variable {ι : Type} [Finite ι]

def atoms (S : AddSubmonoid (ι → Nat)) : Set (ι → Nat) :=
  {x | x∈S ∧ x≠0 ∧ ∀ y∈S, y≤x → y=0 ∨ y=x}

theorem atom_finite (S : AddSubmonoid (ι → Nat)) : (atoms S).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hxy
  rcases hy.2.2 x hx.1 hxy with h|h
  · exact hx.2.1 h
  · exact hne h

theorem sub_lt_self (x y : ι → Nat) (hy : y≤x) (hy0 : y≠0) : x-y<x := by
  apply lt_of_le_of_ne
  · intro i
    exact Nat.sub_le _ _
  · intro h
    apply hy0
    funext i
    have hh := congrFun h i
    have hle : y i ≤ x i := hy i
    change x i-y i=x i at hh
    change y i=0
    omega

/-- Dickson's lemma gives finite generation of any subtractive nonnegative
solution monoid. No enumeration or guessed bound on integer weights. -/
theorem finite_generators (S : AddSubmonoid (ι → Nat))
    (sub_closed : ∀ x∈S, ∀ y∈S, y≤x → x-y∈S) :
    ∃ G : Finset (ι → Nat), closure (↑G : Set (ι → Nat))=S := by
  classical
  let G := (atom_finite S).toFinset
  have he : (↑G : Set (ι → Nat))=atoms S := (atom_finite S).coe_toFinset
  refine ⟨G,?_⟩
  rw [he]
  apply le_antisymm
  · apply closure_le.mpr
    exact fun x hx => hx.1
  · intro x
    refine (wellFounded_lt : WellFounded ((·<·) : (ι→Nat) → (ι→Nat) → Prop)).induction (C := fun z => z∈S → z∈closure (atoms S)) x ?_
    intro x ih hx
    by_cases h0 : x=0
    · subst x
      exact zero_mem _
    by_cases hatom : x∈atoms S
    · exact subset_closure hatom
    have hw : ∃ y∈S, y≤x ∧ y≠0 ∧ y≠x := by
      by_contra hn
      apply hatom
      refine ⟨hx,h0,?_⟩
      intro y hy hle
      by_cases h : y=0
      · exact Or.inl h
      · exact Or.inr (by by_contra hne; exact hn ⟨y,hy,hle,h,hne⟩)
    obtain ⟨y,hy,hle,hy0,hyx⟩ := hw
    have h1 := ih y (lt_of_le_of_ne hle hyx) hy
    have h2 := ih (x-y) (sub_lt_self x y hle hy0) (sub_closed x hx y hy hle)
    have hsum : x-y+y=x := by
      funext i
      exact Nat.sub_add_cancel (hle i)
    rw [← hsum]
    exact add_mem h2 h1

end IntegerDemand.Demand
#print axioms IntegerDemand.Demand.finite_generators
