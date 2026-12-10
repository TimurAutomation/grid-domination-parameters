import RectangleC3Shape
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget
open scoped BigOperators

def c3Index (v : V) : Nat × Nat :=
  ((v.x/2).toNat,(v.y/2).toNat)

theorem c3_coordinates (m n : Nat) (v : V)
    (hs : CollarShape m n v) (ht : c3 false 0 0 v=true) :
    0≤v.x ∧ 0≤v.y ∧ v.x/2≤(n/2:Nat) ∧ v.y/2≤((m+1)/2:Nat) := by
  rcases v with ⟨x,y,a⟩
  change 0≤x ∧ 0≤y ∧ x/2≤(n/2:Nat) ∧ y/2≤((m+1)/2:Nat)
  cases a
  · simp [c3,c3mask] at ht
  · have hh : x%2=0 ∧ y%4=0 := by simpa [c3,c3mask] using ht
    rcases hh with ⟨hx,hy⟩
    simp [CollarShape] at hs
    rcases hs with h|h|h|h <;> omega
  · simp [c3,c3mask] at ht
  · have hh : x%2=1 ∧ y%4=2 := by simpa [c3,c3mask] using ht
    rcases hh with ⟨hx,hy⟩
    simp [CollarShape] at hs
    rcases hs with h|h|h|h <;> omega

theorem c3_index_inj (v w : V)
    (hvx : 0≤v.x) (hvy : 0≤v.y) (hwx : 0≤w.x) (hwy : 0≤w.y)
    (hv : c3 false 0 0 v=true) (hw : c3 false 0 0 w=true)
    (h : c3Index v=c3Index w) : v=w := by
  rcases v with ⟨x,y,a⟩
  rcases w with ⟨x',y',a'⟩
  change 0≤x at hvx
  change 0≤y at hvy
  change 0≤x' at hwx
  change 0≤y' at hwy
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (x/2).toNat=(x'/2).toNat at hx
  change (y/2).toNat=(y'/2).toNat at hy
  have hx' : x/2=x'/2 := by omega
  have hy' : y/2=y'/2 := by omega
  cases a <;> cases a' <;> simp [c3,c3mask] at hv hw
  all_goals simp [V.mk.injEq] <;> omega

theorem c3_count_of_shape (m n : Nat) (A : Finset V)
    (hs : ∀ v∈A,CollarShape m n v) (ht : ∀ v∈A,c3 false 0 0 v=true) :
    A.card≤(n/2+1)*((m+1)/2+1) := by
  have hi : Set.InjOn c3Index (↑A : Set V) := by
    intro v hv w hw he
    have hc := c3_coordinates m n v (hs v hv) (ht v hv)
    have hd := c3_coordinates m n w (hs w hw) (ht w hw)
    exact c3_index_inj v w hc.1 hc.2.1 hd.1 hd.2.1 (ht v hv) (ht w hw) he
  have hsub : A.image c3Index ⊆
      (Finset.range (n/2+1)).product (Finset.range ((m+1)/2+1)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    have hc := c3_coordinates m n v (hs v hv) (ht v hv)
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_range.mpr
    · change (v.x/2).toNat<n/2+1
      omega
    · change (v.y/2).toNat<(m+1)/2+1
      omega
  rw [←Finset.card_image_of_injOn hi]
  exact le_trans (Finset.card_le_card hsub) (by simp)

theorem c3_base_count (m n : Nat) :
    ((extension3 m n).filter (fun v => c3 false 0 0 v=true)).card≤
      (n/2+1)*((m+1)/2+1) :=
  c3_count_of_shape m n _ (fun v hv => extension3_shape m n v (Finset.mem_filter.mp hv).1)
    (fun v hv => (Finset.mem_filter.mp hv).2)

theorem c3_swap_count (m n : Nat) :
    ((extension3 m n).filter (fun v => c3 true 0 0 v=true)).card≤
      (m/2+1)*((n+1)/2+1) := by
  let A := (extension3 m n).filter (fun v => c3 true 0 0 v=true)
  have he : (A.image transposeV).card=A.card :=
    Finset.card_image_of_injective A transpose_involutive.injective
  change A.card≤_
  rw [←he]
  apply c3_count_of_shape n m
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact shape_transpose m n w (extension3_shape m n w (Finset.mem_filter.mp hw).1)
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hw).2

theorem c3_finite (m n : Nat) (hm : 0<m) (hn : 0<n) (swap : Bool) :
    ∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 4) ∧
      T.card≤(if swap then (m/2+1)*((n+1)/2+1) else (n/2+1)*((m+1)/2+1)) := by
  let A := (extension3 m n).filter (fun v => c3 swap 0 0 v=true)
  let T := A.image (project m n)
  have hA : ∀ u∈rectangle m n,1≤∑ v∈A,signal v u 4 := by
    intro u hu
    have h := c3_cover swap 0 0 u
    rw [receive_restrict (c3 swap 0 0) (extension3 m n) u 3 (ball_three_ext m n u hu)] at h
    exact h
  obtain ⟨hC,hT⟩ := project_cover_one m n hm hn A 4 hA
  have he := (covers_intrinsic m n hm hn T 4 1).mp hC
  refine ⟨T,he.1,he.2,le_trans hT ?_⟩
  cases swap
  · exact c3_base_count m n
  · exact c3_swap_count m n

theorem P7_41_main (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 4) ∧
      12*T.card≤4*m*n+2*m+2*n+4*(2*(m+n+2))) ∧
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 4) ∧
      T.card≤min ((n/2+1)*((m+1)/2+1)) ((m/2+1)*((n+1)/2+1))) := by
  constructor
  · obtain ⟨T,hT,hC,hB⟩ := P7_41_phase_bound m n hm hn
    exact ⟨T,hT,hC,by omega⟩
  · by_cases h : (n/2+1)*((m+1)/2+1)≤(m/2+1)*((n+1)/2+1)
    · rw [min_eq_left h]
      exact c3_finite m n hm hn false
    · rw [min_eq_right (by omega)]
      exact c3_finite m n hm hn true

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.c3_count_of_shape
#print axioms TruncatedSquare.Proof.Rect.c3_swap_count
#print axioms TruncatedSquare.Proof.Rect.P7_41_main
