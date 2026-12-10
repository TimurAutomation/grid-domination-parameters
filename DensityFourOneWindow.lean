import DensityFourOneIncidence
namespace TruncatedSquare.Proof.DensityFourOneWindow
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityFourOneBridge TruncatedSquare.Proof.DensityFourOneCapacity TruncatedSquare.Proof.DensityFourOneStencil TruncatedSquare.Proof.DensityFourOneExcess TruncatedSquare.Proof.DensityFourOneCross TruncatedSquare.Proof.DensityFourOneRepresentatives TruncatedSquare.Proof.DensityFourOneIncidence
open TruncatedSquare.Proof.DensityThreeTwo (window mem_window window_card vertices vertices_card towerCount)
open TruncatedSquare.Proof.Infinite (mem_vertices window_ball)
open scoped BigOperators

theorem window_mono_le (n m : Nat) (h : n≤m) : window n⊆window m := by
  intro z hz
  have hh := (mem_window n z).mp hz
  exact (mem_window m z).mpr (by omega)

theorem window_plus (n k : Nat) (z d : Cell) (hz : z∈window n)
    (hdx : d.1.natAbs≤k) (hdy : d.2.natAbs≤k) : plus z d∈window (n+k) := by
  have hh := (mem_window n z).mp hz
  apply (mem_window (n+k) (plus z d)).mpr
  simp only [plus,Nat.cast_add]
  omega

theorem cross_window (n : Nat) (z : Cell) (hz : z∈window n) :
    cross z⊆window (n+2) := by
  intro v hv
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
  have he : d.1.natAbs≤2 ∧ d.2.natAbs≤2 := by
    simp only [cross0,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  exact window_plus n 2 z d hz he.1 he.2
theorem stencil_window (n : Nat) (z : Cell) (hz : z∈window n) :
    stencil z⊆window (n+2) := by
  intro v hv
  obtain ⟨i,hi⟩ := (neighbor_iff z v).mp hv
  have he := minus_eq z v (inv i) hi
  have h : minus z (inv i)=plus z (minus (0,0) (inv i)) := by
    apply Prod.ext <;> simp [plus,minus,sub_eq_add_neg]
  rw [he,h]
  have hi' : ∀ i : Fin 5,(minus (0,0) (inv i)).1.natAbs≤2 ∧
      (minus (0,0) (inv i)).2.natAbs≤2 := by decide +kernel
  exact window_plus n 2 z _ hz (hi' i).1 (hi' i).2

def chosenN (T : V→Bool) (n : Nat) : Finset Cell :=
  (window n).filter (fun z=>T (port z)=true)

theorem inner_guard (T : V→Bool) (n : Nat) (hn : 2≤n) (z : Cell)
    (hz : z∈chosenN T n) (hi : z∈window (n-2)) (h : relGuard (chosenN T n) z) :
    guard T (port z) := by
  refine ⟨(Finset.mem_filter.mp hz).2,?_⟩
  intro v hv
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hv
  have hd' : d∈strongOffsets++[(0,-2),(2,0)] := hd
  have hh := (guard_offset_ne d hd').2
  have hdx : d.1.natAbs≤2 := by
    unfold dist at hh
    simp at hh
    omega
  have hdy : d.2.natAbs≤2 := by
    unfold dist at hh
    simp at hh
    omega
  have hwin := window_plus (n-2) 2 z d hi hdx hdy
  rw [show n-2+2=n by omega] at hwin
  have hv' : v=port (plus z d) := by
    rw [←he]
    rfl
  by_cases ht : T v=false
  · exact ht
  have ht' : T v=true := by cases hT : T v <;> simp_all
  exact False.elim (h d hd' (Finset.mem_filter.mpr ⟨hwin,by simpa only [hv'] using ht'⟩))

theorem selectedN_count (T : V→Bool) (n : Nat) :
    (((vertices n).filter (fun v=>T v=true)).filter (fun v=>v.a=.N)).card =
    (chosenN T n).card := by
  rw [←Finset.card_image_of_injective (chosenN T n) port_inj]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨ht,hN⟩ := Finset.mem_filter.mp hv
    obtain ⟨hwin,hT⟩ := Finset.mem_filter.mp ht
    let z : Cell := (v.x,v.y)
    have he : port z=v := by
      rcases v with ⟨x,y,p⟩
      change p=.N at hN
      subst p
      rfl
    apply Finset.mem_image.mpr
    refine ⟨z,Finset.mem_filter.mpr ⟨?_,?_⟩,he⟩
    · exact (mem_window n z).mpr ((mem_vertices v n).mp hwin)
    · rw [he]
      exact hT
  · intro hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hwin,hT⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_vertices _ n).mpr ((mem_window n z).mp hwin),hT⟩,rfl⟩

theorem chosenN_bound (T : V→Bool) (n m : Nat) (h : n≤m) :
    (chosenN T m).card≤(chosenN T n).card+((window m)\(window n)).card := by
  have hs : chosenN T m⊆chosenN T n∪(window m\window n) := by
    intro z hz
    obtain ⟨hwin,hT⟩ := Finset.mem_filter.mp hz
    by_cases hn : z∈window n
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn,hT⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hwin,hn⟩))
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem sum_excess (T : V→Bool) (hc : covered T) (A : Finset Cell) :
    (∑ z∈A,g T z)+(∑ z∈A,max 1 (a T (port z)))=
      ∑ z∈A,(a T (port z)+b T (port z)) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hp := a_b_pos T hc (port z)
  unfold g excess
  omega

theorem finite_window (T : V→Bool) (hc : covered T) (n : Nat) (hn : 2≤n) :
    (window (n+2)).card≤4*towerCount T (vertices (n+5))+
      ((window n)\window (n-2)).card+((window (n+5))\window n).card := by
  let X := chosenN T n
  let A := window (n+2)
  let S := (vertices (n+5)).filter (fun v=>T v=true)
  obtain ⟨J,hJ,hsep,hguard,hdef⟩ := representatives X
  let K := J.filter (fun z=>z∈window (n-2))
  have hK : K⊆J := Finset.filter_subset _ _
  have hXwin : X⊆window n := Finset.filter_subset _ _
  have hX : ∀ z∈X,T (port z)=true := fun z hz => (Finset.mem_filter.mp hz).2
  have hA : crossUnion X⊆A := by
    intro v hv
    obtain ⟨z,hz,hv'⟩ := Finset.mem_biUnion.mp hv
    exact cross_window n z (hXwin hz) hv'
  have hguardK : ∀ z∈K,guard T (port z) := by
    intro z hz
    exact inner_guard T n hn z (hJ (hK hz)) (Finset.mem_filter.mp hz).2 (hguard z (hK hz))
  have hKcap := TruncatedSquare.Proof.DensityFourOneHall.hall_capacity T hc K (separated_mono hK hsep) hguardK
  have hKsub : neighborhood stencil K⊆A := by
    intro v hv
    obtain ⟨z,hz,hv'⟩ := Finset.mem_biUnion.mp hv
    exact stencil_window n z (hXwin (hJ (hK hz))) hv'
  have hKsum := Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun z _ _=>Nat.zero_le (g T z))
  change TruncatedSquare.Proof.DensityFourOneCapacity.capacity stencil (g T) K≤∑ z∈A,g T z at hKsum
  have hboundary : J.card≤K.card+((window n)\window (n-2)).card := by
    have hs : J.filter (fun z=>z∉window (n-2))⊆window n\window (n-2) := by
      intro z hz
      obtain ⟨hzJ,hz'⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_sdiff.mpr ⟨hXwin (hJ hzJ),hz'⟩
    have hb := Finset.card_le_card hs
    have hsplit := Finset.card_filter_add_card_filter_not (s:=J) (fun z=>z∈window (n-2))
    change K.card+(J.filter (fun z=>z∉window (n-2))).card=J.card at hsplit
    omega
  have htot := total_sum_bound T A S (by
    intro z hz v hv
    obtain ⟨hvB,hvT⟩ := Finset.mem_filter.mp hv
    have hport : port z∈vertices (n+2) := (mem_vertices _ _).mpr ((mem_window _ z).mp hz)
    exact Finset.mem_filter.mpr ⟨window_ball (port z) (n+2) 3 hport hvB,hvT⟩)
  have hncount : (S.filter (fun v=>v.a=.N)).card≤X.card+((window (n+5))\window n).card := by
    change (((vertices (n+5)).filter (fun v=>T v=true)).filter (fun v=>v.a=.N)).card≤_
    rw [selectedN_count]
    exact chosenN_bound T n (n+5) (by omega)
  have hm := max_sum T X A hA hX
  have hAs := Finset.card_le_card hA
  have he := sum_excess T hc A
  let B := ((window n)\window (n-2)).card
  let D := ((window (n+5))\window n).card
  have hleft : A.card+X.card≤K.card+(5*X.card+A.card-(crossUnion X).card)+B := by
    change J.card≤K.card+B at hboundary
    omega
  have hsum : K.card+(5*X.card+A.card-(crossUnion X).card)≤4*S.card+(S.filter (fun v=>v.a=.N)).card :=
    (Nat.add_le_add (hKcap.trans hKsum) hm).trans (he.le.trans htot)
  have hc' := hleft.trans (Nat.add_le_add_right hsum B)
  change (S.filter (fun v=>v.a=.N)).card≤X.card+D at hncount
  change A.card≤4*S.card+B+D
  omega

end TruncatedSquare.Proof.DensityFourOneWindow
#print axioms TruncatedSquare.Proof.DensityFourOneWindow.finite_window
