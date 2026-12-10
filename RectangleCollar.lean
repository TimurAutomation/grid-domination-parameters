import RectangleTransfer
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Packing
open scoped BigOperators

def box (m n : Nat) : Finset V :=
  hports m (n+1) .E 0 ∪ hports m (n+1) .W 0 ∪
  hports m (n+1) .N 0 ∪ hports m (n+1) .S 0

theorem box_mem (m n : Nat) (v : V) :
    v∈box m n ↔ 0≤v.x ∧ v.x≤n ∧ 0≤v.y ∧ v.y≤m := by
  rcases v with ⟨x,y,a⟩
  cases a <;> simp [box,mem_hports] <;> omega

theorem box_card (m n : Nat) : (box m n).card=4*(n+1)*(m+1) := by
  have dis (a b : Port) (h : a≠b) :
      Disjoint (hports m (n+1) a 0) (hports m (n+1) b 0) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact h (((mem_hports _ _ _ _ _).mp hv).1.symm.trans ((mem_hports _ _ _ _ _).mp hw).1)
  have d1 := dis .E .W (by decide)
  have d2 : Disjoint (hports m (n+1) .E 0 ∪ hports m (n+1) .W 0)
      (hports m (n+1) .N 0) :=
    Finset.disjoint_union_left.mpr ⟨dis .E .N (by decide),dis .W .N (by decide)⟩
  have d3 : Disjoint (hports m (n+1) .E 0 ∪ hports m (n+1) .W 0 ∪ hports m (n+1) .N 0)
      (hports m (n+1) .S 0) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨dis .E .S (by decide),dis .W .S (by decide)⟩,dis .N .S (by decide)⟩
  unfold box
  rw [Finset.card_union_of_disjoint d3,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1,
    hports_card,hports_card,hports_card,hports_card]
  ring

theorem rectangle_in_box (m n : Nat) : rectangle m n ⊆ box m n := by
  intro v hv
  obtain ⟨a,b,c,d,_⟩ := (rectangle_inside m n v).mp hv
  exact (box_mem m n v).mpr ⟨a,b,c,d⟩

def outward (m n : Nat) := box m n \ rectangle m n
def boundaryCount (m n : Nat) := 2*(m+n+2)
theorem outward_card (m n : Nat) : (outward m n).card=boundaryCount m n := by
  unfold outward boundaryCount
  rw [Finset.card_sdiff_of_subset (rectangle_in_box m n),box_card,rectangle_card]
  have he : 4*(n+1)*(m+1)=(4*m*n+2*m+2*n)+2*(m+n+2) := by ring
  omega

def outsidePartners (m n : Nat) := (outward m n).image bridge
def extension2 (m n : Nat) := box m n ∪ outsidePartners m n
def extension3 (m n : Nat) :=
  extension2 m n ∪ (outsidePartners m n).image left ∪ (outsidePartners m n).image right

theorem box_turn_left (m n : Nat) (v : V) (h : v∈box m n) : left v∈box m n :=
  (box_mem _ _ _).mpr ((box_mem _ _ v).mp h)
theorem box_turn_right (m n : Nat) (v : V) (h : v∈box m n) : right v∈box m n :=
  (box_mem _ _ _).mpr ((box_mem _ _ v).mp h)

theorem rectangle_bridge (m n : Nat) (v : V) (h : v∈rectangle m n) :
    bridge v∈rectangle m n := by
  rw [rectangle_inside] at h ⊢
  rcases v with ⟨x,y,a⟩
  cases a <;> simp [Inside,bridge] at h ⊢ <;> omega

theorem adj_rect_box (m n : Nat) (v u : V) (hv : v∈rectangle m n) (h : Adj v u) :
    u∈box m n := by
  rcases h with rfl|rfl|rfl
  · exact box_turn_left m n _ (rectangle_in_box m n hv)
  · exact box_turn_right m n _ (rectangle_in_box m n hv)
  · exact rectangle_in_box m n (rectangle_bridge m n _ hv)

theorem adj_box_ext2 (m n : Nat) (v u : V) (hv : v∈box m n) (h : Adj v u) :
    u∈extension2 m n := by
  rcases h with rfl|rfl|rfl
  · exact Finset.mem_union.mpr (Or.inl (box_turn_left m n _ hv))
  · exact Finset.mem_union.mpr (Or.inl (box_turn_right m n _ hv))
  · by_cases hr : v∈rectangle m n
    · exact Finset.mem_union.mpr (Or.inl (rectangle_in_box m n (rectangle_bridge m n _ hr)))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv,hr⟩)))

theorem ext2_in_ext3 (m n : Nat) : extension2 m n ⊆ extension3 m n := by
  intro v hv
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hv)))

theorem adj_ext2_ext3 (m n : Nat) (v u : V) (hv : v∈extension2 m n) (h : Adj v u) :
    u∈extension3 m n := by
  rcases Finset.mem_union.mp hv with hB|hP
  · exact ext2_in_ext3 m n (adj_box_ext2 m n v u hB h)
  · rcases h with rfl|rfl|rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image_of_mem _ hP))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hP))
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hP
      rw [bridge_involutive]
      exact ext2_in_ext3 m n (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hz).1))

theorem advance_ball (v : V) (k : Nat) (A B : Finset V)
    (h : ball v k ⊆ A) (hs : A⊆B)
    (ha : ∀ a∈A,∀ b,Adj a b→b∈B) :
    ball v (k+1)⊆B := by
  intro u hu
  rcases Finset.mem_union.mp hu with hu|hu
  · exact hs (h hu)
  · obtain ⟨a,ha',hb⟩ := Finset.mem_biUnion.mp hu
    exact ha a (h ha') u ((mem_nbr _ _).mp hb)

theorem ball_one_box (m n : Nat) (v : V) (hv : v∈rectangle m n) :
    ball v 1⊆box m n := by
  apply advance_ball v 0 (rectangle m n) (box m n)
  · simpa [ball] using hv
  · exact rectangle_in_box m n
  · exact fun a ha b hb => adj_rect_box m n a b ha hb

theorem ball_two_ext (m n : Nat) (v : V) (hv : v∈rectangle m n) :
    ball v 2⊆extension2 m n :=
  advance_ball v 1 (box m n) (extension2 m n) (ball_one_box m n v hv)
    Finset.subset_union_left (fun a ha b hb => adj_box_ext2 m n a b ha hb)

theorem ball_three_ext (m n : Nat) (v : V) (hv : v∈rectangle m n) :
    ball v 3⊆extension3 m n :=
  advance_ball v 2 (extension2 m n) (extension3 m n) (ball_two_ext m n v hv)
    (ext2_in_ext3 m n) (fun a ha b hb => adj_ext2_ext3 m n a b ha hb)

theorem ext2_card (m n : Nat) :
    (extension2 m n).card≤(rectangle m n).card+2*boundaryCount m n := by
  have hp : (outsidePartners m n).card≤boundaryCount m n := by
    rw [←outward_card m n]
    exact Finset.card_image_le
  have hu := Finset.card_union_le (box m n) (outsidePartners m n)
  rw [←show extension2 m n=box m n∪outsidePartners m n from rfl] at hu
  rw [box_card] at hu
  rw [rectangle_card]
  unfold boundaryCount at *
  nlinarith only [hp,hu]

theorem ext3_card (m n : Nat) :
    (extension3 m n).card≤(rectangle m n).card+4*boundaryCount m n := by
  have hp : (outsidePartners m n).card≤boundaryCount m n := by
    rw [←outward_card m n]
    exact Finset.card_image_le
  have hl : ((outsidePartners m n).image left).card≤(outsidePartners m n).card := Finset.card_image_le
  have hr : ((outsidePartners m n).image right).card≤(outsidePartners m n).card := Finset.card_image_le
  have h1 := Finset.card_union_le (extension2 m n) ((outsidePartners m n).image left)
  have h2 := Finset.card_union_le (extension2 m n ∪ (outsidePartners m n).image left)
      ((outsidePartners m n).image right)
  have h3 := ext2_card m n
  change (extension3 m n).card≤_ at h2
  omega

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.ball_two_ext
#print axioms TruncatedSquare.Proof.Rect.ball_three_ext
#print axioms TruncatedSquare.Proof.Rect.ext2_card
#print axioms TruncatedSquare.Proof.Rect.ext3_card
