import DensityThreeOneFinite
import Mathlib.Tactic.FinCases
namespace TruncatedSquare.Proof.DensityThreeOne
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem rot_finite : ∀ i : Fin 4, ∀ m : Fin 16,
    rotate i.val m.val < 16 ∧ (m.val ≠ 0 → rotate i.val m.val ≠ 0) := by decide +kernel

theorem rot_lt (i m : Nat) (hi : i<4) (hm : m<16) :
    rotate i m<16 := (rot_finite ⟨i,hi⟩ ⟨m,hm⟩).1

theorem rot_ne (i m : Nat) (hi : i<4) (hm : m<16) (hz : m≠0) :
    rotate i m≠0 := (rot_finite ⟨i,hi⟩ ⟨m,hm⟩).2 hz

theorem rot_facts : ∀ m : Fin 16,
    rotate 0 m.val = m.val ∧
    rotate 0 (rotate 1 m.val) = rotate 1 m.val ∧
    rotate 1 (rotate 1 m.val) = rotate 2 m.val ∧
    rotate 2 (rotate 1 m.val) = rotate 3 m.val ∧
    rotate 3 (rotate 1 m.val) = rotate 0 m.val ∧
    cost (rotate 1 m.val) = cost m.val := by decide +kernel

theorem square_rot (a b c d : Nat) (ha:a<16) (hb:b<16) (hc:c<16) (hd:d<16) :
    squareCharge (rotate 1 b) (rotate 1 c) (rotate 1 d) (rotate 1 a) =
      squareCharge a b c d := by
  obtain ⟨_,a0,a1,a2,a3,_⟩ := rot_facts ⟨a,ha⟩
  obtain ⟨_,b0,b1,b2,b3,_⟩ := rot_facts ⟨b,hb⟩
  obtain ⟨_,c0,c1,c2,c3,_⟩ := rot_facts ⟨c,hc⟩
  obtain ⟨_,d0,d1,d2,d3,_⟩ := rot_facts ⟨d,hd⟩
  simp only [squareCharge,F,a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3]
  omega

theorem star_rot (m n e s w : Nat) (hm:m<16) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16) :
    starCharge (rotate 1 m) (rotate 1 e) (rotate 1 s) (rotate 1 w) (rotate 1 n) =
      starCharge m n e s w := by
  obtain ⟨_,m0,m1,m2,m3,mc⟩ := rot_facts ⟨m,hm⟩
  obtain ⟨_,n0,n1,n2,n3,_⟩ := rot_facts ⟨n,hn⟩
  obtain ⟨_,e0,e1,e2,e3,_⟩ := rot_facts ⟨e,he⟩
  obtain ⟨_,s0,s1,s2,s3,_⟩ := rot_facts ⟨s,hs⟩
  obtain ⟨_,w0,w1,w2,w3,_⟩ := rot_facts ⟨w,hw⟩
  simp only [starCharge,F,m0,m1,m2,m3,mc,n0,n1,n2,n3,e0,e1,e2,e3,s0,s1,s2,s3,w0,w1,w2,w3]
  omega

def lb (m : Nat) : Int := (#[(-2:Int),-4,-4,-6,-2,-6,-7,-7,-2,-7,-6,-7,-3,-7,-7,-7]).getD m (-7)

def boundRow (m : Nat) : Bool := allMask fun n => allMask fun e =>
  decide (lb m ≤ F0 m n e ∧ (m≠0 → F0 m n e≤0))

theorem bound0 : boundRow 0 = true := by decide +kernel
theorem bound1 : boundRow 1 = true := by decide +kernel
theorem bound2 : boundRow 2 = true := by decide +kernel
theorem bound3 : boundRow 3 = true := by decide +kernel
theorem bound4 : boundRow 4 = true := by decide +kernel
theorem bound5 : boundRow 5 = true := by decide +kernel
theorem bound6 : boundRow 6 = true := by decide +kernel
theorem bound7 : boundRow 7 = true := by decide +kernel
theorem bound8 : boundRow 8 = true := by decide +kernel
theorem bound9 : boundRow 9 = true := by decide +kernel
theorem bound10 : boundRow 10 = true := by decide +kernel
theorem bound11 : boundRow 11 = true := by decide +kernel
theorem bound12 : boundRow 12 = true := by decide +kernel
theorem bound13 : boundRow 13 = true := by decide +kernel
theorem bound14 : boundRow 14 = true := by decide +kernel
theorem bound15 : boundRow 15 = true := by decide +kernel

theorem bound_all (m : Fin 16) : boundRow m.val=true := by
  fin_cases m
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15

theorem f0_range (m n e : Nat) (hm:m<16) (hn:n<16) (he:e<16) :
    lb m ≤ F0 m n e ∧ (m≠0 → F0 m n e≤0) := by
  have h := allMask_spec _ (bound_all ⟨m,hm⟩) n hn
  exact of_decide_eq_true (allMask_spec _ h e he)

theorem f_lower (i m n e : Nat) (hi:i<4) (hm:m<16) (hn:n<16) (he:e<16) :
    lb (rotate i m) ≤ F i m n e :=
  (f0_range _ _ _ (rot_lt _ _ hi hm) (rot_lt _ _ hi hn) (rot_lt _ _ hi he)).1

theorem f_nonpositive (i m n e : Nat) (hi:i<4) (hm:m<16) (hn:n<16) (he:e<16) (hz:m≠0) :
    F i m n e ≤ 0 :=
  (f0_range _ _ _ (rot_lt _ _ hi hm) (rot_lt _ _ hi hn) (rot_lt _ _ hi he)).2 (rot_ne _ _ hi hm hz)

theorem multi_bound : ∀ m : Fin 16, 2≤cost m.val →
    8≤16*(cost m.val:Int)+lb (rotate 0 m.val)+lb (rotate 1 m.val)+lb (rotate 2 m.val)+lb (rotate 3 m.val) := by decide +kernel

theorem star_multi (m n e s w : Nat) (hm:m<16) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16)
    (hc:2≤cost m) : 8≤starCharge m n e s w := by
  have h := multi_bound ⟨m,hm⟩ hc
  change 8 ≤ 16*(cost m:Int)+lb (rotate 0 m)+lb (rotate 1 m)+lb (rotate 2 m)+lb (rotate 3 m) at h
  have h0 := f_lower 0 m n e (by decide) hm hn he
  have h1 := f_lower 1 m e s (by decide) hm he hs
  have h2 := f_lower 2 m s w (by decide) hm hs hw
  have h3 := f_lower 3 m w n (by decide) hm hw hn
  unfold starCharge
  omega

end TruncatedSquare.Proof.DensityThreeOne
#print axioms TruncatedSquare.Proof.DensityThreeOne.square_rot
#print axioms TruncatedSquare.Proof.DensityThreeOne.star_rot
#print axioms TruncatedSquare.Proof.DensityThreeOne.f_nonpositive
#print axioms TruncatedSquare.Proof.DensityThreeOne.star_multi
