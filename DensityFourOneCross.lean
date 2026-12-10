import DensityFourOneStencil
import Mathlib.Data.Finset.Powerset
namespace TruncatedSquare.Proof.DensityFourOneCross
open TruncatedSquare.Proof.DensityFourOneStencil
open scoped BigOperators

def cross0 : Finset Cell := {(0,0),(1,0),(-1,0),(0,1),(0,-1)}
def cross (z : Cell) : Finset Cell := cross0.image (plus z)
def crossUnion (X : Finset Cell) : Finset Cell := X.biUnion cross
def strongOffsets : List Cell := [(-1,0),(1,0),(0,-1),(0,1),(-1,-1),(-1,1),(1,-1),(1,1)]
def strong (z w : Cell) : Prop := 2≤(cross z ∩ cross w).card
def relGuard (X : Finset Cell) (z : Cell) : Prop :=
  ∀ d ∈ strongOffsets ++ [(0,-2),(2,0)],plus z d∉X

theorem plus_inj (z : Cell) : Function.Injective (plus z) := by
  intro u v h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> simp [plus] at hx hy ⊢ <;> omega
theorem plus_assoc (x y z : Cell) : plus (plus x y) z=plus x (plus y z) := by
  apply Prod.ext <;> simp [plus,add_assoc]
theorem cross_card (z : Cell) : (cross z).card=5 := by
  unfold cross
  rw [Finset.card_image_of_injective _ (plus_inj z)]
  decide +kernel
theorem cross_origin : cross (0,0)=cross0 := by
  decide +kernel
theorem cross_translate (z w : Cell) : cross (plus z w)=(cross w).image (plus z) := by
  unfold cross
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v _
  exact plus_assoc z w v
theorem cross_inter_card (z d : Cell) :
    (cross z ∩ cross (plus z d)).card=(cross0 ∩ cross d).card := by
  have hz : cross z=(cross0.image (plus z)) := rfl
  rw [hz,cross_translate,←Finset.image_inter _ _ (plus_inj z),
    Finset.card_image_of_injective _ (plus_inj z)]
theorem cross_strong (z d : Cell) (hd : d∈strongOffsets) : strong z (plus z d) := by
  unfold strong
  rw [cross_inter_card]
  simp only [strongOffsets,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem cross_offset (d : Cell) (h0 : d.1.natAbs+d.2.natAbs≤2) :
    0<(cross0∩cross d).card := by
  rcases d with ⟨x,y⟩
  change x.natAbs+y.natAbs≤2 at h0
  have hx : x= -2 ∨ x= -1 ∨ x=0 ∨ x=1 ∨ x=2 := by omega
  have hy : y= -2 ∨ y= -1 ∨ y=0 ∨ y=1 ∨ y=2 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    first | decide +kernel | (simp at h0)
theorem cross_adjacent (z w : Cell) (h : dist z w≤2) : (cross z∩cross w).Nonempty := by
  let d := minus w z
  have hw : w=plus z d := by
    apply Prod.ext <;> simp [plus,minus,d] <;> omega
  have h0 : d.1.natAbs+d.2.natAbs≤2 := by
    unfold dist at h
    change (w.1-z.1).natAbs+(w.2-z.2).natAbs≤2
    have hx : w.1-z.1=-(z.1-w.1) := by omega
    have hy : w.2-z.2=-(z.2-w.2) := by omega
    rw [hx,hy,Int.natAbs_neg,Int.natAbs_neg]
    exact h
  rw [←Finset.card_pos,hw,cross_inter_card]
  exact cross_offset d h0

theorem union_insert (X : Finset Cell) (z : Cell) :
    crossUnion (insert z X)=cross z∪crossUnion X := by
  ext v
  simp only [crossUnion,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
  constructor
  · rintro ⟨w,hw,hv⟩
    rcases hw with rfl|hw
    · exact Or.inl hv
    · exact Or.inr ⟨w,hw,hv⟩
  · rintro (hv|⟨w,hw,hv⟩)
    · exact ⟨z,Or.inl rfl,hv⟩
    · exact ⟨w,Or.inr hw,hv⟩
theorem union_union (X Y : Finset Cell) :
    crossUnion (X∪Y)=crossUnion X∪crossUnion Y := by
  ext v
  simp only [crossUnion,Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨w,hw,hv⟩
    rcases hw with hw|hw
    · exact Or.inl ⟨w,hw,hv⟩
    · exact Or.inr ⟨w,hw,hv⟩
  · rintro (⟨w,hw,hv⟩|⟨w,hw,hv⟩)
    · exact ⟨w,Or.inl hw,hv⟩
    · exact ⟨w,Or.inr hw,hv⟩
theorem cross_subset_union (X : Finset Cell) (z : Cell) (hz : z∈X) :
    cross z⊆crossUnion X := fun v hv => Finset.mem_biUnion.mpr ⟨z,hz,hv⟩
theorem union_singleton (z : Cell) : crossUnion {z}=cross z := by
  ext v
  simp [crossUnion]

theorem grow_one (X : Finset Cell) (z : Cell) (hz : z∉X)
    (h : (cross z∩crossUnion X).Nonempty) (c : Nat)
    (hX : (crossUnion X).card≤4*X.card+c) :
    (crossUnion (insert z X)).card≤4*(insert z X).card+c := by
  rw [union_insert,Finset.card_insert_of_notMem hz]
  have hcard := Finset.card_union_add_card_inter (cross z) (crossUnion X)
  rw [cross_card] at hcard
  have hh := Finset.card_pos.mpr h
  omega

/-- Starting with a singleton or strong pair, enlarge by overlap until the
cross union is disjoint from the remainder. No component/path machinery. -/
theorem grow_closed (X S : Finset Cell) (hSX : S⊆X) (c : Nat)
    (hS : (crossUnion S).card≤4*S.card+c) :
    ∃ C : Finset Cell,S⊆C ∧ C⊆X ∧
      (crossUnion C).card≤4*C.card+c ∧ Disjoint (crossUnion C) (crossUnion (X\C)) := by
  classical
  let F := X.powerset.filter (fun C => S⊆C ∧ (crossUnion C).card≤4*C.card+c)
  have hn : F.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSX,le_rfl,hS⟩⟩
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image F Finset.card hn
  obtain ⟨hCX,hSC,hbound⟩ := Finset.mem_filter.mp hC
  have hCX' := Finset.mem_powerset.mp hCX
  refine ⟨C,hSC,hCX',hbound,?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨z,hz,hvz⟩ := Finset.mem_biUnion.mp hv'
  obtain ⟨hzX,hzC⟩ := Finset.mem_sdiff.mp hz
  have hnew := grow_one C z hzC ⟨v,Finset.mem_inter.mpr ⟨hvz,hv⟩⟩ c hbound
  have hmem : insert z C∈F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hzX,hCX'⟩),
      hSC.trans (Finset.subset_insert _ _),hnew⟩
  have hh := hmax _ hmem
  rw [Finset.card_insert_of_notMem hzC] at hh
  omega
end TruncatedSquare.Proof.DensityFourOneCross
#print axioms TruncatedSquare.Proof.DensityFourOneCross.cross_adjacent
#print axioms TruncatedSquare.Proof.DensityFourOneCross.grow_closed
