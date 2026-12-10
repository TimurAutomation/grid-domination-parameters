import DensityThreeOneSymmetry
namespace TruncatedSquare.Proof.DensityThreeOne
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/- Each replacement covers at least the old central receivers when m=0
and never increases either incident charge. For m=1 all own-cell
receivers are already covered. The following finite checks certify the
dominance reduction, rather than assuming monotonicity of the LP table. -/
def repMap : Array (Array Nat) := #[
#[0,2,2,2,4,4,6,6,2,2,2,2,12,12,4,4],
#[0,1,1,1,1,1,1,1,8,9,8,9,12,8,12,8],
#[0,1,2,3,2,1,2,3,2,9,2,1,2,9,2,1],
#[0,1,2,3,1,1,6,2,1,1,2,3,1,1,6,2],
#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
#[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
#[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def rep (m i n : Nat) : Nat := ((repMap.getD (4*m+i) #[]).getD n 0)
def reps (m i : Nat) : List Nat :=
  match 4*m+i with
  | 0 => [0,2,4,6,12]
  | 1 => [0,1,8,9,12]
  | 2 => [0,1,2,3,9]
  | 3 => [0,1,2,3,6]
  | 4 => [0]
  | 5 => [0,1]
  | 6 => [0]
  | 7 => [0,1]
  | _ => [0]

theorem rep_facts : ∀ m : Fin 2, ∀ i : Fin 4, ∀ n : Fin 16,
    rep m.val i.val n.val<16 ∧ rep m.val i.val n.val ∈ reps m.val i.val := by decide +kernel

def own (i n : Nat) : Nat := maskBit n ((i+2)%4) + maskBit n ((i+1)%4) + maskBit n ((i+3)%4)
def facing (i n : Nat) : Nat := maskBit n ((i+2)%4)

theorem coverage_facts : ∀ i : Fin 4, ∀ n : Fin 16,
    (0<own i.val n.val → 0<own i.val (rep 0 i.val n.val)) ∧
    (0<facing i.val n.val → 0<facing i.val (rep 0 i.val n.val)) := by decide +kernel

theorem support_replacement (m n e s w : Nat) (hm:m<2) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16)
    (h:supported m n e s w) :
    supported m (rep m 0 n) (rep m 1 e) (rep m 2 s) (rep m 3 w) := by
  by_cases hz : m=0
  · subst m
    obtain ⟨hn1,hn2⟩ := coverage_facts ⟨0,by decide⟩ ⟨n,hn⟩
    obtain ⟨he1,he2⟩ := coverage_facts ⟨1,by decide⟩ ⟨e,he⟩
    obtain ⟨hs1,hs2⟩ := coverage_facts ⟨2,by decide⟩ ⟨s,hs⟩
    obtain ⟨hw1,hw2⟩ := coverage_facts ⟨3,by decide⟩ ⟨w,hw⟩
    simp only [Fin.val_mk,own,facing] at hn1 hn2 he1 he2 hs1 hs2 hw1 hw2
    norm_num at hn1 hn2 he1 he2 hs1 hs2 hw1 hw2
    simp only [supported] at h ⊢
    omega
  · exact Or.inl hz

def pairCheck (m i : Nat) : Bool := allMask fun n => allMask fun e =>
  decide (F i m (rep m i n) (rep m ((i+1)%4) e) ≤ F i m n e)

theorem pair0 : pairCheck 0 0 = true := by decide +kernel
theorem pair1 : pairCheck 0 1 = true := by decide +kernel
theorem pair2 : pairCheck 0 2 = true := by decide +kernel
theorem pair3 : pairCheck 0 3 = true := by decide +kernel
theorem pair4 : pairCheck 1 0 = true := by decide +kernel
theorem pair5 : pairCheck 1 1 = true := by decide +kernel
theorem pair6 : pairCheck 1 2 = true := by decide +kernel
theorem pair7 : pairCheck 1 3 = true := by decide +kernel
theorem pair_all (m : Fin 2) (i : Fin 4) : pairCheck m.val i.val=true := by
  fin_cases m <;> fin_cases i
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7

theorem pair_lower (m i n e : Nat) (hm:m<2) (hi:i<4) (hn:n<16) (he:e<16) :
    F i m (rep m i n) (rep m ((i+1)%4) e) ≤ F i m n e := by
  have h := allMask_spec _ (pair_all ⟨m,hm⟩ ⟨i,hi⟩) n hn
  exact of_decide_eq_true (allMask_spec _ h e he)

def reducedCheck (m : Nat) : Bool := (reps m 0).all fun n => (reps m 1).all fun e =>
  (reps m 2).all fun s => (reps m 3).all fun w =>
    !(decide (supported m n e s w)) || decide (8≤starCharge m n e s w)
theorem reduced0 : reducedCheck 0=true := by decide +kernel
theorem reduced1 : reducedCheck 1=true := by decide +kernel
theorem reduced_all (m : Fin 2) : reducedCheck m.val=true := by
  fin_cases m
  · exact reduced0
  · exact reduced1

theorem star_small (m n e s w : Nat) (hm:m<2) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16)
    (h:supported m n e s w) : 8≤starCharge m n e s w := by
  have hn' := (rep_facts ⟨m,hm⟩ ⟨0,by decide⟩ ⟨n,hn⟩).2
  have he' := (rep_facts ⟨m,hm⟩ ⟨1,by decide⟩ ⟨e,he⟩).2
  have hs' := (rep_facts ⟨m,hm⟩ ⟨2,by decide⟩ ⟨s,hs⟩).2
  have hw' := (rep_facts ⟨m,hm⟩ ⟨3,by decide⟩ ⟨w,hw⟩).2
  have hh := reduced_all ⟨m,hm⟩
  unfold reducedCheck at hh
  have hh := List.all_eq_true.mp hh _ hn'
  have hh := List.all_eq_true.mp hh _ he'
  have hh := List.all_eq_true.mp hh _ hs'
  have hh := List.all_eq_true.mp hh _ hw'
  have hd := support_replacement m n e s w hm hn he hs hw h
  have hr : 8 ≤ starCharge m (rep m 0 n) (rep m 1 e) (rep m 2 s) (rep m 3 w) := by
    simpa [hd] using hh
  have h0 := pair_lower m 0 n e hm (by decide) hn he
  have h1 := pair_lower m 1 e s hm (by decide) he hs
  have h2 := pair_lower m 2 s w hm (by decide) hs hw
  have h3 := pair_lower m 3 w n hm (by decide) hw hn
  norm_num at h0 h1 h2 h3
  unfold starCharge at hr ⊢
  omega

theorem mask_classes : ∀ m : Fin 16,
  m.val=0 ∨ m.val=1 ∨ m.val=2 ∨ m.val=4 ∨ m.val=8 ∨ 2≤cost m.val := by decide +kernel

theorem rotate_bound (m : Nat) (hm:m<16)
    (h : ∀ n e s w : Nat, n<16 → e<16 → s<16 → w<16 → 8≤starCharge (rotate 1 m) n e s w)
    (n e s w : Nat) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16) :
    8≤starCharge m n e s w := by
  rw [←star_rot m n e s w hm hn he hs hw]
  exact h _ _ _ _ (rot_lt 1 _ (by decide) he) (rot_lt 1 _ (by decide) hs)
    (rot_lt 1 _ (by decide) hw) (rot_lt 1 _ (by decide) hn)

theorem star_one (n e s w : Nat) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16) :
    8≤starCharge 1 n e s w :=
  star_small 1 n e s w (by decide) hn he hs hw (Or.inl (by decide))

theorem star_two (n e s w : Nat) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16) :
    8≤starCharge 2 n e s w :=
  rotate_bound 2 (by decide) star_one n e s w hn he hs hw
theorem star_four (n e s w : Nat) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16) :
    8≤starCharge 4 n e s w :=
  rotate_bound 4 (by decide) star_two n e s w hn he hs hw
theorem star_eight (n e s w : Nat) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16) :
    8≤starCharge 8 n e s w :=
  rotate_bound 8 (by decide) star_four n e s w hn he hs hw

theorem star_universal (m n e s w : Nat) (hm:m<16) (hn:n<16) (he:e<16) (hs:s<16) (hw:w<16)
    (h:supported m n e s w) : 8≤starCharge m n e s w := by
  have hh := mask_classes ⟨m,hm⟩
  change m=0 ∨ m=1 ∨ m=2 ∨ m=4 ∨ m=8 ∨ 2≤cost m at hh
  rcases hh with h0|h1|h2|h4|h8|hc
  · subst m; exact star_small 0 n e s w (by decide) hn he hs hw h
  · subst m; exact star_one n e s w hn he hs hw
  · subst m; exact star_two n e s w hn he hs hw
  · subst m; exact star_four n e s w hn he hs hw
  · subst m; exact star_eight n e s w hn he hs hw
  · exact star_multi m n e s w hm hn he hs hw hc
end TruncatedSquare.Proof.DensityThreeOne
#print axioms TruncatedSquare.Proof.DensityThreeOne.support_replacement
#print axioms TruncatedSquare.Proof.DensityThreeOne.star_small
#print axioms TruncatedSquare.Proof.DensityThreeOne.star_universal
