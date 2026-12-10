import Figure25BitMask
namespace TruncatedSquare.Proof.Fig25
open TruncatedSquare.Geometry
theorem score2 : ∀ i : Fin 5, ∀ j : Fin 4, ∀ a : Fin 4,
    2≤witnessScore (fastSelected 5 4 (-1) bits2) i.val (-(j.val:Int)) (portOf a) := by decide +kernel
theorem finite_check2 : ∀ i : Fin 5, ∀ j : Fin 4, ∀ a : Fin 4,
    2≤reception (selected 5 4 (-1) mask2) ⟨i.val,-(j.val:Int),portOf a⟩ := by
  intro i j a
  have hh := score2 i j a
  rw [fast_eq2] at hh
  exact le_trans hh (witness_bound _ _ _ _)
theorem periodicFourTwo : (∀ u,2≤reception (selected 5 4 (-1) mask2) u) ∧ mask2.card=9 :=
  ⟨lift_cover 5 4 (-1) mask2 2 (by decide) (by decide) finite_check2,by decide +kernel⟩
theorem score3 : ∀ i : Fin 14, ∀ j : Fin 1, ∀ a : Fin 4,
    3≤witnessScore (fastSelected 14 1 (-4) bits3) i.val (-(j.val:Int)) (portOf a) := by decide +kernel
theorem finite_check3 : ∀ i : Fin 14, ∀ j : Fin 1, ∀ a : Fin 4,
    3≤reception (selected 14 1 (-4) mask3) ⟨i.val,-(j.val:Int),portOf a⟩ := by
  intro i j a
  have hh := score3 i j a
  rw [fast_eq3] at hh
  exact le_trans hh (witness_bound _ _ _ _)
theorem periodicFourThree : (∀ u,3≤reception (selected 14 1 (-4) mask3) u) ∧ mask3.card=8 :=
  ⟨lift_cover 14 1 (-4) mask3 3 (by decide) (by decide) finite_check3,by decide +kernel⟩
theorem score4 : ∀ i : Fin 18, ∀ j : Fin 3, ∀ a : Fin 4,
    4≤witnessScore (fastSelected 18 3 (3) bits4) i.val (-(j.val:Int)) (portOf a) := by decide +kernel
theorem finite_check4 : ∀ i : Fin 18, ∀ j : Fin 3, ∀ a : Fin 4,
    4≤reception (selected 18 3 (3) mask4) ⟨i.val,-(j.val:Int),portOf a⟩ := by
  intro i j a
  have hh := score4 i j a
  rw [fast_eq4] at hh
  exact le_trans hh (witness_bound _ _ _ _)
theorem periodicFourFour : (∀ u,4≤reception (selected 18 3 (3) mask4) u) ∧ mask4.card=36 :=
  ⟨lift_cover 18 3 (3) mask4 4 (by decide) (by decide) finite_check4,by decide +kernel⟩
end TruncatedSquare.Proof.Fig25
#print axioms TruncatedSquare.Proof.Fig25.periodicFourTwo
#print axioms TruncatedSquare.Proof.Fig25.periodicFourThree
#print axioms TruncatedSquare.Proof.Fig25.periodicFourFour
