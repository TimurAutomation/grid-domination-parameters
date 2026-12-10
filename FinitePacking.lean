import PortGraphCore
import DensityThreeTwoExact
namespace TruncatedSquare.Proof.Packing
open TruncatedSquare.Geometry
open scoped BigOperators

/-- Greedy covering by closed conflict neighborhoods: the packing is
independent, and its size times the maximum neighborhood size covers L. -/
theorem finite_packing {A : Type} [DecidableEq A] (C : A → A → Prop)
    [DecidableRel C] (hrefl : ∀ a, C a a) (hsymm : ∀ a b, C a b → C b a)
    (L : Finset A) (M : Nat)
    (hM : ∀ a ∈ L, (L.filter (C a)).card ≤ M) :
    ∃ R : Finset A, R ⊆ L ∧
      (∀ a ∈ R, ∀ b ∈ R, C a b → a=b) ∧ L.card ≤ M*R.card := by
  classical
  induction L using Finset.strongInduction with
  | H L ih =>
    by_cases hL : L.Nonempty
    · obtain ⟨a,ha⟩ := hL
      let S := L.filter (fun b => ¬ C a b)
      have hs : S ⊆ L := Finset.filter_subset _ _
      have hna : a ∉ S := by simp [S,hrefl]
      have hss : S ⊂ L := Finset.ssubset_iff_subset_ne.mpr
        ⟨hs,fun h => hna (h.symm ▸ ha)⟩
      have hSM : ∀ b ∈ S, (S.filter (C b)).card ≤ M := by
        intro b hb
        exact le_trans (Finset.card_le_card (fun z hz =>
          Finset.mem_filter.mpr ⟨hs (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)) (hM b (hs hb))
      obtain ⟨R,hR,hind,hcard⟩ := ih S hss hSM
      have haR : a ∉ R := fun h => hna (hR h)
      refine ⟨insert a R,Finset.insert_subset_iff.mpr ⟨ha,hR.trans hs⟩,?_,?_⟩
      · intro x hx y hy hc
        rcases Finset.mem_insert.mp hx with hxa|hxR
        · subst x
          rcases Finset.mem_insert.mp hy with hya|hyR
          · exact hya.symm
          · exact False.elim ((Finset.mem_filter.mp (hR hyR)).2 hc)
        · rcases Finset.mem_insert.mp hy with hya|hyR
          · subst y
            exact False.elim ((Finset.mem_filter.mp (hR hxR)).2 (hsymm _ _ hc))
          · exact hind x hxR y hyR hc
      · have he : (L.filter (C a)).card+S.card=L.card := by
          exact Finset.card_filter_add_card_filter_not (s:=L) (p:=C a)
        have hbound := hM a ha
        rw [Finset.card_insert_of_notMem haR,Nat.mul_add,Nat.mul_one]
        omega
    · have he : L=∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      subst L
      exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩

theorem reach_step (u v : V) : Step u v → Reach u 1 v := by
  rintro (rfl|h)
  · exact Or.inl rfl
  · exact Or.inr ⟨u,rfl,h⟩

theorem reach_join (u v z : V) (a b : Nat)
    (ha : Reach u a v) (hb : Reach v b z) : Reach u (a+b) z := by
  induction b generalizing z with
  | zero =>
    change v=z at hb
    simpa [←hb] using ha
  | succ b ih =>
    rcases hb with hb|⟨w,hw,hz⟩
    · exact Or.inl (ih z hb)
    · exact Or.inr ⟨w,ih w hw,hz⟩

theorem reach_reverse (u v : V) (a : Nat) (h : Reach u a v) :
    Reach v a u := by
  induction a generalizing u v with
  | zero => exact h.symm
  | succ a ih =>
    rcases h with h|⟨z,hz,hv⟩
    · exact Or.inl (ih u v h)
    · have hr := reach_step v z (step_symm z v (Or.inr hv))
      have ht := reach_join v z u 1 a hr (ih u z hz)
      simpa [Nat.add_comm] using ht

theorem common_receiver_conflict (u v z : V) (k : Nat)
    (hu : z ∈ ball u k) (hv : z ∈ ball v k) :
    v ∈ ball u (k+k) := by
  rw [mem_ball] at hu hv ⊢
  exact reach_join u z v k k hu (reach_reverse _ _ _ hv)

theorem ball_reflexive (u : V) (k : Nat) : u ∈ ball u k := by
  induction k with
  | zero => simp [ball]
  | succ k ih => exact Finset.mem_union.mpr (Or.inl ih)

theorem ball_symmetric (u v : V) (k : Nat) (h : v ∈ ball u k) :
    u ∈ ball v k := by
  rw [mem_ball] at h ⊢
  exact reach_reverse _ _ _ h

end TruncatedSquare.Proof.Packing
#print axioms TruncatedSquare.Proof.Packing.finite_packing
#print axioms TruncatedSquare.Proof.Packing.common_receiver_conflict
