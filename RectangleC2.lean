import RectanglePhase31
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget
open scoped BigOperators

theorem c2_outside_false (m n : Nat) (v : V) (hv : v∈outsidePartners m n) :
    c2 false 0 0 v=false := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hB,hR⟩ := Finset.mem_sdiff.mp hz
  have hb := (box_mem m n z).mp hB
  have hnot : ¬Inside m n z := fun h => hR ((rectangle_inside _ _ _).mpr h)
  rcases z with ⟨x,y,a⟩
  rcases hb with ⟨hx,hxn,hy,hym⟩
  change 0≤x at hx
  change x≤(n:Int) at hxn
  change 0≤y at hy
  change y≤(m:Int) at hym
  cases a
  · simp [c2,c2mask,bridge]
  · simp [c2,c2mask,bridge]
  · have he : y=0 := by
      by_contra h
      exact hnot ⟨hx,hxn,hy,hym,by change (0:Int)<y; omega⟩
    subst y
    simp [c2,c2mask,bridge]
  · have he : x=0 := by
      by_contra h
      exact hnot ⟨hx,hxn,hy,hym,by change (0:Int)<x; omega⟩
    subst x
    simp [c2,c2mask,bridge]

def c2E (m n : Nat) : Finset V :=
  ((Finset.range ((n+2)/2)).product (Finset.range ((m+1)/2))).image
    (fun p : Nat × Nat => ⟨(2*p.1:Nat),(2*p.2+1:Nat),.E⟩)
def c2N (m n : Nat) : Finset V :=
  ((Finset.range ((n+1)/2)).product (Finset.range ((m+2)/2))).image
    (fun p : Nat × Nat => ⟨(2*p.1+1:Nat),(2*p.2:Nat),.N⟩)
def c2Box (m n : Nat) : Finset V := c2E m n ∪ c2N m n

theorem c2E_card (m n : Nat) :
    (c2E m n).card=((n+2)/2)*((m+1)/2) := by
  unfold c2E
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q he
    have hx := congrArg V.x he
    have hy := congrArg V.y he
    apply Prod.ext <;> simp at hx hy ⊢ <;> omega
theorem c2N_card (m n : Nat) :
    (c2N m n).card=((n+1)/2)*((m+2)/2) := by
  unfold c2N
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q he
    have hx := congrArg V.x he
    have hy := congrArg V.y he
    apply Prod.ext <;> simp at hx hy ⊢ <;> omega

theorem c2E_mem (m n : Nat) (x y : Int) (hx : 0≤x) (hxn : x≤n)
    (hy : 0≤y) (hym : y≤m) (hx2 : x%2=0) (hy2 : y%2=1) :
    ⟨x,y,.E⟩∈c2E m n := by
  let i := (x/2).toNat
  let j := (y/2).toNat
  have hi : (i:Int)=x/2 := by dsimp [i]; omega
  have hj : (j:Int)=y/2 := by dsimp [j]; omega
  apply Finset.mem_image.mpr
  refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
  simp [Nat.cast_add,Nat.cast_mul,hi,hj,V.mk.injEq]
  omega

theorem c2N_mem (m n : Nat) (x y : Int) (hx : 0≤x) (hxn : x≤n)
    (hy : 0≤y) (hym : y≤m) (hx2 : x%2=1) (hy2 : y%2=0) :
    ⟨x,y,.N⟩∈c2N m n := by
  let i := (x/2).toNat
  let j := (y/2).toNat
  have hi : (i:Int)=x/2 := by dsimp [i]; omega
  have hj : (j:Int)=y/2 := by dsimp [j]; omega
  apply Finset.mem_image.mpr
  refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
  simp [Nat.cast_add,Nat.cast_mul,hi,hj,V.mk.injEq]
  omega

theorem c2_selected_subset (m n : Nat) :
    (extension2 m n).filter (fun v => c2 false 0 0 v=true) ⊆ c2Box m n := by
  intro v hv
  obtain ⟨hE,hT⟩ := Finset.mem_filter.mp hv
  rcases Finset.mem_union.mp hE with hB|hP
  · have hb := (box_mem m n v).mp hB
    rcases v with ⟨x,y,a⟩
    rcases hb with ⟨hx,hxn,hy,hym⟩
    cases a
    · have h : x%2=1 ∧ y%2=0 := by simpa [c2,c2mask] using hT
      exact Finset.mem_union.mpr (Or.inr (c2N_mem m n x y hx hxn hy hym h.1 h.2))
    · have h : x%2=0 ∧ y%2=1 := by simpa [c2,c2mask] using hT
      exact Finset.mem_union.mpr (Or.inl (c2E_mem m n x y hx hxn hy hym h.1 h.2))
    · simp [c2,c2mask] at hT
    · simp [c2,c2mask] at hT
  · rw [c2_outside_false m n v hP] at hT
    contradiction

theorem c2_card_bound (m n : Nat) :
    2*(c2Box m n).card≤(m+1)*(n+1) := by
  have hc := Finset.card_union_le (c2E m n) (c2N m n)
  rw [c2E_card,c2N_card] at hc
  change (c2Box m n).card≤_ at hc
  let a := (n+1)/2
  let b := (m+1)/2
  let e := (n+1)%2
  let f := (m+1)%2
  have hna : n+1=2*a+e := by dsimp [a,e]; omega
  have hmb : m+1=2*b+f := by dsimp [b,f]; omega
  have hne : (n+2)/2=a+e := by dsimp [a,e]; omega
  have hmf : (m+2)/2=b+f := by dsimp [b,f]; omega
  have h2 := Nat.mul_le_mul_left 2 hc
  change 2*(c2Box m n).card≤2*(((n+2)/2)*b+a*((m+2)/2)) at h2
  rw [hne,hmf] at h2
  rw [hna,hmb]
  calc
    _ ≤ 2*((a+e)*b+a*(b+f)) := h2
    _ ≤ (2*b+f)*(2*a+e) := by nlinarith only [Nat.zero_le (e*f)]

theorem P7_31_alternative (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      2*T.card≤(m+1)*(n+1) := by
  let A := (extension2 m n).filter (fun v => c2 false 0 0 v=true)
  let T := A.image (project m n)
  have hA : ∀ u∈rectangle m n,1≤∑ v∈A,signal v u 3 := by
    intro u hu
    have h := c2_cover false 0 0 u
    rw [receive_restrict (c2 false 0 0) (extension2 m n) u 2 (ball_two_ext m n u hu)] at h
    exact h
  obtain ⟨hC,hT⟩ := project_cover_one m n hm hn A 3 hA
  have he := (covers_intrinsic m n hm hn T 3 1).mp hC
  refine ⟨T,he.1,he.2,?_⟩
  have hs : A.card≤(c2Box m n).card := Finset.card_le_card (c2_selected_subset m n)
  exact le_trans (Nat.mul_le_mul_left 2 (le_trans hT hs)) (c2_card_bound m n)

theorem P7_31_main (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      8*T.card≤4*m*n+2*m+2*n+2*(2*(m+n+2))) ∧
    (∃ T : Finset V,T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 3) ∧
      2*T.card≤(m+1)*(n+1)) :=
  ⟨P7_31_phase_bound m n hm hn,P7_31_alternative m n hm hn⟩

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.c2_selected_subset
#print axioms TruncatedSquare.Proof.Rect.c2_card_bound
#print axioms TruncatedSquare.Proof.Rect.P7_31_main
