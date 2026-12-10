import RectangleStrengthTwoDemandOne
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Packing
open scoped BigOperators

theorem project_ball (m n : Nat) (hm : 0<m) (hn : 0<n)
    (u v : V) (hu : u∈rectangle m n) (k : Nat) (h : u∈ball v k) :
    u∈ball (project m n v) k := by
  have hi := (rectangle_inside m n u).mp hu
  have hr := project_walk (m:Int) (n:Int) (by omega) (by omega) v u k ((mem_ball _ _ _).mp h)
  rw [project_fixes _ _ _ hi] at hr
  exact (mem_ball _ _ _).mpr (inReach_reach _ _ _ _ _ hr)

theorem project_signal (m n : Nat) (hm : 0<m) (hn : 0<n)
    (u v : V) (hu : u∈rectangle m n) (t : Nat) :
    signal v u t≤signal (project m n v) u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : u∈ball v t
    · have hp := project_ball m n hm hn u v hu t h
      simpa [signal,h,hp] using Nat.add_le_add_right ih 1
    · simp only [signal,h,if_false,Nat.add_zero]
      exact le_trans ih (Nat.le_add_right _ _)

theorem image_inside (m n : Nat) (hm : 0<m) (hn : 0<n) (T : Finset V) :
    T.image (project m n)⊆rectangle m n := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (rectangle_inside m n _).mpr (project_inside _ _ (by omega) (by omega) _)

theorem project_cover_one (m n : Nat) (hm : 0<m) (hn : 0<n) (T : Finset V) (t : Nat)
    (h : ∀ u∈rectangle m n,1≤∑ v∈T,signal v u t) :
    Covers (rectangle m n) (T.image (project m n)) t 1 ∧
      (T.image (project m n)).card≤T.card := by
  refine ⟨⟨image_inside m n hm hn T,?_⟩,Finset.card_image_le⟩
  intro u hu
  have hex : ∃ v∈T,0<signal v u t := by
    by_contra hn'
    have hz : ∀ v∈T,signal v u t=0 := by
      intro v hv
      by_contra hp
      exact hn' ⟨v,hv,Nat.pos_of_ne_zero hp⟩
    have he := Finset.sum_eq_zero hz
    have hh := h u hu
    omega
  obtain ⟨v,hv,hs⟩ := hex
  have hp := project_signal m n hm hn u v hu t
  exact le_trans (show 1≤signal (project m n v) u t by omega)
    (Finset.single_le_sum (f:=fun z => signal z u t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_image_of_mem _ hv))

theorem project_cover_injective (m n : Nat) (hm : 0<m) (hn : 0<n) (T : Finset V) (t r : Nat)
    (hinj : Set.InjOn (project m n) (↑T : Set V))
    (h : ∀ u∈rectangle m n,r≤∑ v∈T,signal v u t) :
    Covers (rectangle m n) (T.image (project m n)) t r ∧
      (T.image (project m n)).card=T.card := by
  refine ⟨⟨image_inside m n hm hn T,?_⟩,Finset.card_image_of_injOn hinj⟩
  intro u hu
  calc
    r ≤ ∑ v∈T,signal v u t := h u hu
    _ ≤ ∑ v∈T,signal (project m n v) u t :=
      Finset.sum_le_sum (fun v _ => project_signal m n hm hn u v hu t)
    _ = ∑ z∈T.image (project m n),signal z u t := by
      symm
      exact Finset.sum_image (fun a ha b hb he => hinj ha hb he)

theorem P7_32_alternative (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V, T⊆rectangle m n ∧
      (∀ u∈rectangle m n,2≤∑ v∈T,intrinsicSignal m n v u 3) ∧ T.card=m*n+m+n := by
  let T := witness21 m n
  have hC : Covers (rectangle m n) T 3 2 := by
    refine ⟨witness21_inside _ _,?_⟩
    intro u hu
    obtain ⟨v,hv,hr⟩ := witness21_reach m n u hu
    have hb : u∈ball v 1 := (mem_ball _ _ _).mpr (reach_step _ _ hr)
    have h2 := ball_mono v 1 2 (by decide) hb
    have h1 : 0<signal v u 2 := (signal_support v u 1).mpr hb
    have hs : 2≤signal v u 3 := by
      change 2≤signal v u 2+(if u∈ball v 2 then 1 else 0)
      rw [if_pos h2]
      omega
    exact le_trans hs (Finset.single_le_sum (f:=fun z => signal z u 3) (fun _ _ => Nat.zero_le _) hv)
  have he := (covers_intrinsic m n hm hn T 3 2).mp hC
  exact ⟨T,he.1,he.2,witness21_card _ _⟩

theorem P7_32_strict_arithmetic (m n : Nat) (h : 4<m*n) :
    4*m*n+2*m+2*n+2*(2*(m+n+2))<6*(m*n+m+n) := by nlinarith only [h]

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.project_signal
#print axioms TruncatedSquare.Proof.Rect.project_cover_one
#print axioms TruncatedSquare.Proof.Rect.project_cover_injective
#print axioms TruncatedSquare.Proof.Rect.P7_32_alternative
#print axioms TruncatedSquare.Proof.Rect.P7_32_strict_arithmetic
