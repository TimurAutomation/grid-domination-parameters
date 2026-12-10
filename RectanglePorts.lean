import DensityThreeTwoExact
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators
def hports (m n : Nat) (a : Port) (d : Nat) : Finset V :=
  ((Finset.range n).product (Finset.range (m+1))).image
    (fun p : Nat × Nat => ⟨(p.1+d:Nat),p.2,a⟩)
def vports (m n : Nat) (a : Port) (d : Nat) : Finset V :=
  ((Finset.range (n+1)).product (Finset.range m)).image
    (fun p : Nat × Nat => ⟨p.1,(p.2+d:Nat),a⟩)
def rectangle (m n : Nat) : Finset V :=
  hports m n .E 0 ∪ hports m n .W 1 ∪ vports m n .N 0 ∪ vports m n .S 1

theorem mem_hports (m n : Nat) (a : Port) (d : Nat) (v : V) :
    v ∈ hports m n a d ↔ v.a=a ∧ (d:Int)≤v.x ∧ v.x<(n:Int)+d ∧ 0≤v.y ∧ v.y≤m := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := Finset.mem_image.mp h
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    simp only [Nat.cast_add]
    exact ⟨True.intro,by omega,by omega,by omega,by omega⟩
  · rintro ⟨ha,hx,hxn,hy,hym⟩
    rcases v with ⟨x,y,b⟩
    dsimp at *
    let i := (x-d).toNat
    let j := y.toNat
    have hi : (i:Int)=x-d := by dsimp [i]; omega
    have hj : (j:Int)=y := by dsimp [j]; omega
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    simp [Nat.cast_add,hi,hj,ha]
theorem mem_vports (m n : Nat) (a : Port) (d : Nat) (v : V) :
    v ∈ vports m n a d ↔ v.a=a ∧ 0≤v.x ∧ v.x≤n ∧ (d:Int)≤v.y ∧ v.y<(m:Int)+d := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := Finset.mem_image.mp h
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    simp only [Nat.cast_add]
    exact ⟨True.intro,by omega,by omega,by omega,by omega⟩
  · rintro ⟨ha,hx,hxn,hy,hym⟩
    rcases v with ⟨x,y,b⟩
    dsimp at *
    let i := x.toNat
    let j := (y-d).toNat
    have hi : (i:Int)=x := by dsimp [i]; omega
    have hj : (j:Int)=y-d := by dsimp [j]; omega
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    simp [Nat.cast_add,hi,hj,ha]

theorem rectangle_inside (m n : Nat) (v : V) :
    v ∈ rectangle m n ↔ Inside m n v := by
  rcases v with ⟨x,y,a⟩
  cases a <;> simp [rectangle,mem_hports,mem_vports,Inside] <;> omega

theorem hports_card (m n : Nat) (a : Port) (d : Nat) :
    (hports m n a d).card=n*(m+1) := by
  unfold hports
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q h
    have hx := congrArg V.x h
    have hy := congrArg V.y h
    apply Prod.ext <;> simp at hx hy ⊢ <;> omega

theorem vports_card (m n : Nat) (a : Port) (d : Nat) :
    (vports m n a d).card=(n+1)*m := by
  unfold vports
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q h
    have hx := congrArg V.x h
    have hy := congrArg V.y h
    apply Prod.ext <;> simp at hx hy ⊢ <;> omega

theorem rectangle_card (m n : Nat) : (rectangle m n).card=4*m*n+2*m+2*n := by
  have d1 : Disjoint (hports m n .E 0) (hports m n .W 1) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have h := (mem_hports _ _ _ _ _).mp hv
    have h' := (mem_hports _ _ _ _ _).mp hw
    exact Port.noConfusion (h.1.symm.trans h'.1)
  have d2 : Disjoint (hports m n .E 0 ∪ hports m n .W 1) (vports m n .N 0) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have h' := (mem_vports _ _ _ _ _).mp hw
    rcases Finset.mem_union.mp hv with h|h
    · exact Port.noConfusion (((mem_hports _ _ _ _ _).mp h).1.symm.trans h'.1)
    · exact Port.noConfusion (((mem_hports _ _ _ _ _).mp h).1.symm.trans h'.1)
  have d3 : Disjoint (hports m n .E 0 ∪ hports m n .W 1 ∪ vports m n .N 0) (vports m n .S 1) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have h' := (mem_vports _ _ _ _ _).mp hw
    rcases Finset.mem_union.mp hv with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact Port.noConfusion (((mem_hports _ _ _ _ _).mp h).1.symm.trans h'.1)
      · exact Port.noConfusion (((mem_hports _ _ _ _ _).mp h).1.symm.trans h'.1)
    · exact Port.noConfusion (((mem_vports _ _ _ _ _).mp h).1.symm.trans h'.1)
  unfold rectangle
  rw [Finset.card_union_of_disjoint d3,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1,
    hports_card,hports_card,vports_card,vports_card]
  ring

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.rectangle_inside
#print axioms TruncatedSquare.Proof.Rect.rectangle_card
