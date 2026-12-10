import DensityFourOneExcess
import DensityFourOneBridgeMask0
import DensityFourOneBridgeMask1
import DensityFourOneBridgeMask2
import DensityFourOneBridgeMask3
namespace TruncatedSquare.Proof.DensityFourOneHall
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityFourOneBridge TruncatedSquare.Proof.DensityFourOneCapacity TruncatedSquare.Proof.DensityFourOneStencil TruncatedSquare.Proof.DensityFourOneExcess
open scoped BigOperators

theorem local_impossible (U : V→Bool) (hc : covered U)
    (hroot : guard U ⟨0,0,.N⟩)
    (hmid : zero U ⟨0,-1,.N⟩)
    (hul : zero U ⟨-1,0,.N⟩)
    (hur : zero U ⟨1,0,.N⟩)
    (hl : zero U ⟨-1,-2,.N⟩ ∨ (guard U ⟨-2,-2,.N⟩ ∧ one U ⟨-1,-2,.N⟩))
    (hr : zero U ⟨1,-2,.N⟩ ∨ (guard U ⟨2,-2,.N⟩ ∧ one U ⟨1,-2,.N⟩)) : False := by
  rcases hl with hl|⟨gl,ol⟩ <;> rcases hr with hr|⟨gr,orr⟩
  · apply Mask0.impossible U
    refine ⟨hc,?_,?_,?_⟩
    · change ∀ u∈[⟨0,0,.N⟩], guard U u
      simpa
    · change ∀ u∈[⟨-1,-2,.N⟩,⟨-1,0,.N⟩,⟨0,-1,.N⟩,⟨1,-2,.N⟩,⟨1,0,.N⟩], zero U u
      simpa [List.forall_mem_cons] using And.intro hl (And.intro hul (And.intro hmid (And.intro hr hur)))
    · change ∀ u∈([] : List V), one U u
      simp
  · apply Mask2.impossible U
    refine ⟨hc,?_,?_,?_⟩
    · change ∀ u∈[⟨0,0,.N⟩,⟨2,-2,.N⟩],guard U u
      simpa [List.forall_mem_cons] using And.intro hroot gr
    · change ∀ u∈[⟨-1,-2,.N⟩,⟨-1,0,.N⟩,⟨0,-1,.N⟩,⟨1,0,.N⟩],zero U u
      simpa [List.forall_mem_cons] using And.intro hl (And.intro hul (And.intro hmid hur))
    · change ∀ u∈[⟨1,-2,.N⟩],one U u
      simpa
  · apply Mask1.impossible U
    refine ⟨hc,?_,?_,?_⟩
    · change ∀ u∈[⟨0,0,.N⟩,⟨-2,-2,.N⟩],guard U u
      simpa [List.forall_mem_cons] using And.intro hroot gl
    · change ∀ u∈[⟨-1,0,.N⟩,⟨0,-1,.N⟩,⟨1,-2,.N⟩,⟨1,0,.N⟩],zero U u
      simpa [List.forall_mem_cons] using And.intro hul (And.intro hmid (And.intro hr hur))
    · change ∀ u∈[⟨-1,-2,.N⟩],one U u
      simpa
  · apply Mask3.impossible U
    refine ⟨hc,?_,?_,?_⟩
    · change ∀ u∈[⟨0,0,.N⟩,⟨-2,-2,.N⟩,⟨2,-2,.N⟩],guard U u
      simpa [List.forall_mem_cons] using And.intro hroot (And.intro gl gr)
    · change ∀ u∈[⟨-1,0,.N⟩,⟨0,-1,.N⟩,⟨1,0,.N⟩],zero U u
      simpa [List.forall_mem_cons] using And.intro hul (And.intro hmid hur)
    · change ∀ u∈[⟨-1,-2,.N⟩,⟨1,-2,.N⟩],one U u
      simpa [List.forall_mem_cons] using And.intro ol orr

theorem port_shift (z w : Cell) : shift z.1 z.2 (port w)=port (plus z w) := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨a,b⟩
  simp [port,shift,plus,add_comm]
theorem g_shift (T : V→Bool) (z w : Cell) :
    excess (T ∘ shift z.1 z.2) (port w)=g T (plus z w) := by
  rw [←excess_shift,port_shift]
  rfl
theorem guard_at (T : V→Bool) (z w : Cell) (h : guard T (port (plus z w))) :
    guard (T ∘ shift z.1 z.2) (port w) := by
  apply guard_shift
  rw [port_shift]
  exact h

theorem offset_mem (z : Cell) (i : Fin 5) :
    plus z (minus (0,0) (inv i))∈stencil z := by
  apply Finset.mem_image.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  apply Prod.ext <;> simp [plus,minus,sub_eq_add_neg]

theorem top_zero (T : V→Bool) (J : Finset Cell) (hs : separated J)
    (hbad : capacity stencil (g T) J<J.card)
    (hmin : ∀ K ⊂ J,K.card≤capacity stencil (g T) K)
    (z : Cell) (hz : z∈J) (htop : ∀ w∈J,w.2≤z.2)
    (o : Cell) (ho : plus z o∈stencil z) (hl : o≠(-1,-2)) (hr : o≠(1,-2)) :
    zero (T ∘ shift z.1 z.2) (port o) := by
  apply zero_of_excess
  rw [g_shift]
  by_contra hn
  have hp := top_positive J hs (g T) hbad hmin z hz htop (plus z o) ho (by omega)
  rcases hp.2 with ⟨he,_⟩|⟨he,_⟩
  · apply hl
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Prod.ext <;> simp [plus] at h1 h2 ⊢ <;> omega
  · apply hr
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Prod.ext <;> simp [plus] at h1 h2 ⊢ <;> omega

theorem minimal_impossible (T : V→Bool) (hc : covered T) (J : Finset Cell)
    (hs : separated J) (hg : ∀ z∈J, guard T (port z))
    (hbad : capacity stencil (g T) J<J.card)
    (hmin : ∀ K ⊂ J,K.card≤capacity stencil (g T) K) : False := by
  have hn : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz,htop⟩ := Finset.exists_max_image J Prod.snd hn
  let U := T ∘ shift z.1 z.2
  have hc' : covered U := cover_shift T hc z.1 z.2
  have hroot : guard U ⟨0,0,.N⟩ := by
    have h := hg z hz
    apply guard_at T z (0,0)
    simpa [plus] using h
  have hul : zero U ⟨-1,0,.N⟩ := by
    apply top_zero T J hs hbad hmin z hz htop (-1,0)
    · simpa [inv,minus] using offset_mem z 1
    · decide
    · decide
  have hm : zero U ⟨0,-1,.N⟩ := by
    apply top_zero T J hs hbad hmin z hz htop (0,-1)
    · simpa [inv,minus] using offset_mem z 2
    · decide
    · decide
  have hur : zero U ⟨1,0,.N⟩ := by
    apply top_zero T J hs hbad hmin z hz htop (1,0)
    · simpa [inv,minus] using offset_mem z 4
    · decide
    · decide
  have hl : zero U ⟨-1,-2,.N⟩ ∨ (guard U ⟨-2,-2,.N⟩ ∧ one U ⟨-1,-2,.N⟩) := by
    by_cases h : g T (plus z (-1,-2))=0
    · left
      apply zero_of_excess
      change excess U (port (-1,-2))=0
      rw [show U=T ∘ shift z.1 z.2 by rfl,g_shift,h]
    · right
      have hv : plus z (-1,-2)∈stencil z := by simpa [inv,minus] using offset_mem z 0
      have hp := top_positive J hs (g T) hbad hmin z hz htop _ hv (by omega)
      have hw : plus z (-2,-2)∈J := by
        rcases hp.2 with ⟨_,hw⟩|⟨he,_⟩
        · exact hw
        · have hh := congrArg Prod.fst he
          simp [plus] at hh
      have hg' : guard U ⟨-2,-2,.N⟩ := guard_at T z (-2,-2) (hg _ hw)
      refine ⟨hg',?_⟩
      apply one_of_excess
      · exact npos U _ ⟨-2,-2,.N⟩ (by decide +kernel) hg'.1 rfl
      · change excess U (port (-1,-2))=1
        rw [show U=T ∘ shift z.1 z.2 by rfl,g_shift,hp.1]
  have hr : zero U ⟨1,-2,.N⟩ ∨ (guard U ⟨2,-2,.N⟩ ∧ one U ⟨1,-2,.N⟩) := by
    by_cases h : g T (plus z (1,-2))=0
    · left
      apply zero_of_excess
      change excess U (port (1,-2))=0
      rw [show U=T ∘ shift z.1 z.2 by rfl,g_shift,h]
    · right
      have hv : plus z (1,-2)∈stencil z := by simpa [inv,minus] using offset_mem z 3
      have hp := top_positive J hs (g T) hbad hmin z hz htop _ hv (by omega)
      have hw : plus z (2,-2)∈J := by
        rcases hp.2 with ⟨he,_⟩|⟨_,hw⟩
        · have hh := congrArg Prod.fst he
          simp [plus] at hh
        · exact hw
      have hg' : guard U ⟨2,-2,.N⟩ := guard_at T z (2,-2) (hg _ hw)
      refine ⟨hg',?_⟩
      apply one_of_excess
      · exact npos U _ ⟨2,-2,.N⟩ (by decide +kernel) hg'.1 rfl
      · change excess U (port (1,-2))=1
        rw [show U=T ∘ shift z.1 z.2 by rfl,g_shift,hp.1]
  exact local_impossible U hc' hroot hm hul hur hl hr

/-- For every finite separated family of guarded N towers in an arbitrary
infinite covering, its union of five-site stencils has at least one integer
excess token per representative. No periodicity or global matching assumed. -/
theorem hall_capacity (T : V→Bool) (hc : covered T) (J : Finset Cell)
    (hs : separated J) (hg : ∀ z∈J,guard T (port z)) :
    J.card≤capacity stencil (g T) J := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_contra hn
    apply minimal_impossible T hc J hs hg (by omega)
    intro K hK
    exact ih K hK (separated_mono hK.le hs) (fun z hz => hg z (hK.le hz))
end TruncatedSquare.Proof.DensityFourOneHall
#print axioms TruncatedSquare.Proof.DensityFourOneHall.hall_capacity
