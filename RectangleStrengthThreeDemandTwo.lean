import RectangleFibers
import RectanglePhase32
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Metric TruncatedSquare.GraphBudget
open scoped BigOperators

theorem phase_fiber_exclusive (j : Int) (p : V) :
    (phase32 j p=true → phase32 j (flip p)=true → False) ∧
    (phase32 j p=true → phase32 j (bridge (flip p))=true → False) ∧
    (phase32 j (flip p)=true → phase32 j (bridge (flip p))=true → False) := by
  rcases p with ⟨x,y,a⟩
  cases a <;> simp [phase32_residue,residuePort,flip,bridge,opposite] <;> omega

theorem phase_inj32 (m n : Nat) (hm : 0<m) (hn : 0<n) (j : Int) :
    Set.InjOn (project m n) (↑(phaseSet (extension2 m n) j) : Set V) := by
  intro v hv w hw he
  have hv' : v∈phaseSet (extension2 m n) j := hv
  have hw' : w∈phaseSet (extension2 m n) j := hw
  obtain ⟨hvE,hvT⟩ := Finset.mem_filter.mp hv'
  obtain ⟨hwE,hwT⟩ := Finset.mem_filter.mp hw'
  let p := project m n v
  have hf1 : v=p ∨ v=flip p ∨ v=bridge (flip p) :=
    extension2_fiber m n hm hn v hvE
  have hf2 : w=p ∨ w=flip p ∨ w=bridge (flip p) := by
    have hh := extension2_fiber m n hm hn w hwE
    dsimp only at hh
    rw [←he] at hh
    exact hh
  have hs := phase_fiber_exclusive j p
  rcases hf1 with h1|h1|h1 <;> rcases hf2 with h2|h2|h2
  all_goals try exact h1.trans h2.symm
  all_goals rw [h1] at hvT; rw [h2] at hwT
  all_goals exact False.elim (by first
    | exact hs.1 hvT hwT
    | exact hs.1 hwT hvT
    | exact hs.2.1 hvT hwT
    | exact hs.2.1 hwT hvT
    | exact hs.2.2 hvT hwT
    | exact hs.2.2 hwT hvT)

theorem P7_32_phase_bound (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,2≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      6*T.card≤4*m*n+2*m+2*n+2*(2*(m+n+2)) := by
  obtain ⟨j,hj,hcard⟩ := phase_average32 (extension2 m n)
  let A := phaseSet (extension2 m n) j
  let T := A.image (project m n)
  obtain ⟨hC,hT⟩ := project_cover_injective m n hm hn A 3 2
    (phase_inj32 m n hm hn j) (phase32_finite m n j)
  have he := (covers_intrinsic m n hm hn T 3 2).mp hC
  refine ⟨T,he.1,he.2,?_⟩
  change T.card=A.card at hT
  rw [hT]
  have hB := ext2_card m n
  rw [rectangle_card] at hB
  exact le_trans hcard hB

theorem P7_32_main (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,2≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      6*T.card≤4*m*n+2*m+2*n+2*(2*(m+n+2))) ∧
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,2≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      T.card=m*n+m+n) ∧
    (4<m*n → 4*m*n+2*m+2*n+2*(2*(m+n+2))<6*(m*n+m+n)) :=
  ⟨P7_32_phase_bound m n hm hn,P7_32_alternative m n hm hn,
    P7_32_strict_arithmetic m n⟩

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.phase_fiber_exclusive
#print axioms TruncatedSquare.Proof.Rect.phase_inj32
#print axioms TruncatedSquare.Proof.Rect.P7_32_main
