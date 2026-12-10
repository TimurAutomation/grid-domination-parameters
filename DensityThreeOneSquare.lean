import DensityThreeOneSymmetry
namespace TruncatedSquare.Proof.DensityThreeOne
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem sq1 : squareRow 0 1 = true := by decide +kernel
theorem sq2 : squareRow 0 2 = true := by decide +kernel
theorem sq3 : squareRow 0 3 = true := by decide +kernel
theorem sq4 : squareRow 0 4 = true := by decide +kernel
theorem sq5 : squareRow 0 5 = true := by decide +kernel
theorem sq6 : squareRow 0 6 = true := by decide +kernel
theorem sq7 : squareRow 0 7 = true := by decide +kernel
theorem sq8 : squareRow 0 8 = true := by decide +kernel
theorem sq9 : squareRow 0 9 = true := by decide +kernel
theorem sq10 : squareRow 0 10 = true := by decide +kernel
theorem sq11 : squareRow 0 11 = true := by decide +kernel
theorem sq12 : squareRow 0 12 = true := by decide +kernel
theorem sq13 : squareRow 0 13 = true := by decide +kernel
theorem sq14 : squareRow 0 14 = true := by decide +kernel
theorem sq15 : squareRow 0 15 = true := by decide +kernel
theorem square_rows (b : Fin 16) : squareRow 0 b.val=true := by
  fin_cases b
  · exact square_pilot
  · exact sq1
  · exact sq2
  · exact sq3
  · exact sq4
  · exact sq5
  · exact sq6
  · exact sq7
  · exact sq8
  · exact sq9
  · exact sq10
  · exact sq11
  · exact sq12
  · exact sq13
  · exact sq14
  · exact sq15

theorem square_empty (b c d : Nat) (hb:b<16) (hc:c<16) (hd:d<16) :
    squareCharge 0 b c d≤0 := by
  have h := allMask_spec _ (square_rows ⟨b,hb⟩) c hc
  exact of_decide_eq_true (allMask_spec _ h d hd)

theorem square_universal (a b c d : Nat) (ha:a<16) (hb:b<16) (hc:c<16) (hd:d<16) :
    squareCharge a b c d≤0 := by
  by_cases h0:a=0
  · subst a
    exact square_empty _ _ _ hb hc hd
  by_cases h1:b=0
  · subst b
    have h := square_empty (rotate 1 c) (rotate 1 d) (rotate 1 a)
      (rot_lt 1 c (by decide) hc) (rot_lt 1 d (by decide) hd) (rot_lt 1 a (by decide) ha)
    have hrot := square_rot a 0 c d ha hb hc hd
    exact hrot ▸ h
  by_cases h2:c=0
  · subst c
    have h := square_empty (rotate 1 (rotate 1 d)) (rotate 1 (rotate 1 a)) (rotate 1 (rotate 1 b))
      (rot_lt 1 _ (by decide) (rot_lt 1 d (by decide) hd))
      (rot_lt 1 _ (by decide) (rot_lt 1 a (by decide) ha))
      (rot_lt 1 _ (by decide) (rot_lt 1 b (by decide) hb))
    have hr1 := square_rot a b 0 d ha hb hc hd
    have hr2 := square_rot (rotate 1 b) (rotate 1 0) (rotate 1 d) (rotate 1 a)
      (rot_lt 1 b (by decide) hb) (rot_lt 1 0 (by decide) hc)
      (rot_lt 1 d (by decide) hd) (rot_lt 1 a (by decide) ha)
    rw [←hr1,←hr2]
    exact h
  by_cases h3:d=0
  · subst d
    have h := square_empty (rotate 1 (rotate 1 (rotate 1 a))) (rotate 1 (rotate 1 (rotate 1 b))) (rotate 1 (rotate 1 (rotate 1 c)))
      (rot_lt 1 _ (by decide) (rot_lt 1 _ (by decide) (rot_lt 1 a (by decide) ha)))
      (rot_lt 1 _ (by decide) (rot_lt 1 _ (by decide) (rot_lt 1 b (by decide) hb)))
      (rot_lt 1 _ (by decide) (rot_lt 1 _ (by decide) (rot_lt 1 c (by decide) hc)))
    have hr1 := square_rot a b c 0 ha hb hc hd
    have hb' := rot_lt 1 b (by decide) hb
    have hc' := rot_lt 1 c (by decide) hc
    have hd' := rot_lt 1 0 (by decide) hd
    have ha' := rot_lt 1 a (by decide) ha
    have hr2 := square_rot (rotate 1 b) (rotate 1 c) (rotate 1 0) (rotate 1 a) hb' hc' hd' ha'
    have hr3 := square_rot (rotate 1 (rotate 1 c)) (rotate 1 (rotate 1 0))
        (rotate 1 (rotate 1 a)) (rotate 1 (rotate 1 b))
      (rot_lt 1 _ (by decide) hc') (rot_lt 1 _ (by decide) hd')
      (rot_lt 1 _ (by decide) ha') (rot_lt 1 _ (by decide) hb')
    rw [←hr1,←hr2,←hr3]
    exact h
  have h0' := f_nonpositive 0 a b d (by decide) ha hb hd h0
  have h1' := f_nonpositive 1 b c a (by decide) hb hc ha h1
  have h2' := f_nonpositive 2 c d b (by decide) hc hd hb h2
  have h3' := f_nonpositive 3 d a c (by decide) hd ha hc h3
  unfold squareCharge
  omega
end TruncatedSquare.Proof.DensityThreeOne
#print axioms TruncatedSquare.Proof.DensityThreeOne.square_universal
