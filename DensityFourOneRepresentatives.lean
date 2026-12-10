import DensityFourOneCross
namespace TruncatedSquare.Proof.DensityFourOneRepresentatives
open TruncatedSquare.Proof.DensityFourOneStencil TruncatedSquare.Proof.DensityFourOneCross

theorem guard_offset_ne (d : Cell) (h : d∈strongOffsets++[(0,-2),(2,0)]) :
    d≠(0,0) ∧ dist (0,0) d≤2 := by
  change d∈[(-1,0),(1,0),(0,-1),(0,1),(-1,-1),(-1,1),(1,-1),(1,1),(0,-2),(2,0)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem no_overlap (C R : Finset Cell) (h : Disjoint (crossUnion C) (crossUnion R))
    (z w : Cell) (hz : z∈C) (hw : w∈R) : 2<dist z w := by
  by_contra hn
  obtain ⟨v,hv⟩ := cross_adjacent z w (by omega)
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
  exact Finset.disjoint_left.mp h (cross_subset_union _ _ hz h1) (cross_subset_union _ _ hw h2)

theorem lift_guard (X C : Finset Cell) (h : Disjoint (crossUnion C) (crossUnion (X\C)))
    (z : Cell) (hz : z∈X\C) (hg : relGuard (X\C) z) :
    relGuard X z := by
  intro d hd hmem
  by_cases hc : plus z d∈C
  · have hn := no_overlap (X\C) C h.symm z (plus z d) hz hc
    have he := dist_plus z (0,0) d
    have hzero : plus z (0,0)=z := by simp [plus]
    rw [hzero] at he
    rw [he] at hn
    have hh := (guard_offset_ne d hd).2
    omega
  · exact hg d hd (Finset.mem_sdiff.mpr ⟨hmem,hc⟩)

theorem weak_root (X : Finset Cell) (hn : X.Nonempty)
    (hs : ¬∃ z∈X,∃ w∈X,z≠w ∧ strong z w) :
    ∃ z∈X,relGuard X z := by
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image X Prod.snd hn
  let R := X.filter (fun z => z.2=p.2)
  have hR : R.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image R Prod.fst hR
  obtain ⟨hzX,hzy⟩ := Finset.mem_filter.mp hz
  refine ⟨z,hzX,?_⟩
  intro d hd hmem
  rcases List.mem_append.mp hd with hd'|hd'
  · apply hs
    refine ⟨z,hzX,plus z d,hmem,?_,cross_strong z d hd'⟩
    intro he
    have h := (plus_inj z) (show plus z (0,0)=plus z d by simpa [plus] using he)
    exact (guard_offset_ne d hd).1 h.symm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
    rcases hd' with rfl|rfl
    · have h := hmin _ hmem
      change p.2≤z.2+(-2) at h
      omega
    · have hw : plus z (2,0)∈R := Finset.mem_filter.mpr ⟨hmem,by simpa [plus] using hzy⟩
      have h := hmax _ hw
      change z.1+2≤z.1 at h
      omega

theorem strong_pair_bound (z w : Cell) (hne : z≠w) (hs : strong z w) :
    (crossUnion {z,w}).card≤4*({z,w}:Finset Cell).card := by
  rw [union_insert,union_singleton,Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton]
  have h := Finset.card_union_add_card_inter (cross z) (cross w)
  rw [cross_card,cross_card] at h
  unfold strong at hs
  omega

theorem partition_arith (X C : Finset Cell) (hC : C⊆X) :
    C.card+(X\C).card=X.card ∧
    (crossUnion X).card≤(crossUnion C).card+(crossUnion (X\C)).card := by
  constructor
  · rw [Finset.card_sdiff_of_subset hC]
    have h := Finset.card_le_card hC
    omega
  · have h : C∪(X\C)=X := by
      ext z
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hz|⟨hz,_⟩)
        · exact hC hz
        · exact hz
      · intro hz
        by_cases hc : z∈C
        · exact Or.inl hc
        · exact Or.inr ⟨hz,hc⟩
    calc
      (crossUnion X).card = (crossUnion (C∪(X\C))).card := congrArg (fun A => (crossUnion A).card) h.symm
      _ = (crossUnion C∪crossUnion (X\C)).card := by rw [union_union]
      _ ≤ _ := Finset.card_union_le _ _

theorem remainder_strict (X C : Finset Cell) (hCX : C⊆X) (hn : C.Nonempty) :
    X\C ⊂ X := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
  intro he
  obtain ⟨z,hz⟩ := hn
  have hh : z∈X\C := by rw [he]; exact hCX hz
  exact (Finset.mem_sdiff.mp hh).2 hz

/-- Finite cross-union deficit is paid by a separated set of representatives,
each satisfying the exact ten-site guard relative to the selected centers.
Strong pairs are absorbed first. No component graph or torus lift is needed. -/
theorem representatives (X : Finset Cell) :
    ∃ J : Finset Cell,J⊆X ∧ separated J ∧ (∀ z∈J,relGuard X z) ∧
      (crossUnion X).card≤4*X.card+J.card := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hn : X.Nonempty
    · by_cases hs : ∃ z∈X,∃ w∈X,z≠w ∧ strong z w
      · obtain ⟨z,hz,w,hw,hne,hstrong⟩ := hs
        let S : Finset Cell := {z,w}
        have hSX : S⊆X := by simp [S,Finset.insert_subset_iff,hz,hw]
        have hS : (crossUnion S).card≤4*S.card+0 := by simpa [S] using strong_pair_bound z w hne hstrong
        obtain ⟨C,hSC,hCX,hbound,hdis⟩ := grow_closed X S hSX 0 hS
        have hC : C.Nonempty := ⟨z,hSC (by simp [S])⟩
        obtain ⟨J,hJ,hsep,hguard,hcost⟩ := ih (X\C) (remainder_strict X C hCX hC)
        refine ⟨J,hJ.trans Finset.sdiff_subset,hsep,?_,?_⟩
        · intro u hu
          exact lift_guard X C hdis u (hJ hu) (hguard u hu)
        · have hh := partition_arith X C hCX
          omega
      · obtain ⟨z,hz,hroot⟩ := weak_root X hn hs
        have hSX : ({z}:Finset Cell)⊆X := by simpa using hz
        have hS : (crossUnion {z}).card≤4*({z}:Finset Cell).card+1 := by
          rw [union_singleton,cross_card,Finset.card_singleton]
        obtain ⟨C,hSC,hCX,hbound,hdis⟩ := grow_closed X {z} hSX 1 hS
        have hzC : z∈C := hSC (by simp)
        obtain ⟨J,hJ,hsep,hguard,hcost⟩ := ih (X\C) (remainder_strict X C hCX ⟨z,hzC⟩)
        have hzJ : z∉J := fun h => (Finset.mem_sdiff.mp (hJ h)).2 hzC
        refine ⟨insert z J,Finset.insert_subset_iff.mpr ⟨hz,hJ.trans Finset.sdiff_subset⟩,?_,?_,?_⟩
        · intro u hu v hv hne
          rcases Finset.mem_insert.mp hu with he|hu
          · subst u
            rcases Finset.mem_insert.mp hv with he|hv
            · exact False.elim (hne he.symm)
            · exact no_overlap C (X\C) hdis z v hzC (hJ hv)
          · rcases Finset.mem_insert.mp hv with he|hv
            · subst v
              exact no_overlap (X\C) C hdis.symm u z (hJ hu) hzC
            · exact hsep u hu v hv hne
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl|hu
          · exact hroot
          · exact lift_guard X C hdis u (hJ hu) (hguard u hu)
        · rw [Finset.card_insert_of_notMem hzJ]
          have hh := partition_arith X C hCX
          omega
    · have he : X=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst X
      refine ⟨∅,by simp,?_,?_,?_⟩
      · simp [separated]
      · simp
      · simp [crossUnion]
end TruncatedSquare.Proof.DensityFourOneRepresentatives
#print axioms TruncatedSquare.Proof.DensityFourOneRepresentatives.representatives
