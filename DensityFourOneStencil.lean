import DensityFourOneCapacity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
namespace TruncatedSquare.Proof.DensityFourOneStencil
open TruncatedSquare.Proof.DensityFourOneCapacity
open scoped BigOperators
abbrev Cell := Int × Int
def plus (x y : Cell) : Cell := (x.1+y.1,x.2+y.2)
def minus (x y : Cell) : Cell := (x.1-y.1,x.2-y.2)
def dist (x y : Cell) : Nat := (x.1-y.1).natAbs+(x.2-y.2).natAbs

def inv (i : Fin 5) : Cell :=
  if i=0 then (1,2) else if i=1 then (1,0) else if i=2 then (0,1)
  else if i=3 then (-1,2) else (-1,0)
def partner (i : Fin 5) : Fin 5 :=
  if i=0 then 4 else if i=1 then 3 else if i=2 then 2 else if i=3 then 1 else 0
def stencil (z : Cell) : Finset Cell :=
  Finset.univ.image (fun i : Fin 5 => minus z (inv i))

theorem far_partner : ∀ i j : Fin 5,2<dist (inv i) (inv j) → j=partner i := by
  decide +kernel
theorem top_index : ∀ i : Fin 5,2<dist (inv i) (inv (partner i)) →
    (inv (partner i)).2 ≤ (inv i).2 → i=0 ∨ i=3 := by decide +kernel

theorem dist_plus (v x y : Cell) : dist (plus v x) (plus v y)=dist x y := by
  unfold dist plus
  simp only
  have h1 : v.1+x.1-(v.1+y.1)=x.1-y.1 := by omega
  have h2 : v.2+x.2-(v.2+y.2)=x.2-y.2 := by omega
  rw [h1,h2]
theorem minus_eq (z v x : Cell) (h : z=plus v x) : v=minus z x := by
  rw [h]
  apply Prod.ext <;> simp [plus,minus]
theorem neighbor_iff (z v : Cell) : v∈stencil z ↔ ∃ i : Fin 5,z=plus v (inv i) := by
  unfold stencil
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [←hi]
    apply Prod.ext <;> simp [plus,minus]
  · rintro ⟨i,hi⟩
    exact ⟨i,(minus_eq z v (inv i) hi).symm⟩

def separated (J : Finset Cell) : Prop :=
  ∀ z∈J,∀ w∈J,z≠w → 2<dist z w
theorem separated_mono {K J : Finset Cell} (h : K⊆J) (hs : separated J) : separated K :=
  fun z hz w hw hne => hs z (h hz) w (h hw) hne

theorem other_eq (J : Finset Cell) (hs : separated J) (z w v : Cell) (i : Fin 5)
    (hz : z∈J) (hw : w∈J) (hzw : z≠w)
    (hi : z=plus v (inv i)) (hwv : v∈stencil w) :
    w=plus v (inv (partner i)) := by
  obtain ⟨j,hj⟩ := (neighbor_iff w v).mp hwv
  have h := hs z hz w hw hzw
  rw [hi,hj,dist_plus] at h
  rw [hj,far_partner i j h]

theorem degree_pair (J : Finset Cell) (hs : separated J) (z v : Cell) (i : Fin 5)
    (hz : z∈J) (hi : z=plus v (inv i)) :
    degree stencil J v ⊆ {z,plus v (inv (partner i))} := by
  intro w hw
  obtain ⟨hwj,hwv⟩ := Finset.mem_filter.mp hw
  by_cases he : z=w
  · simp [←he]
  · simp [other_eq J hs z w v i hz hwj he hi hwv]
theorem degree_le_two (J : Finset Cell) (hs : separated J) (v : Cell)
    (hv : v∈neighborhood stencil J) :
    (degree stencil J v).card≤2 := by
  obtain ⟨z,hz,hv'⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨i,hi⟩ := (neighbor_iff z v).mp hv'
  exact (Finset.card_le_card (degree_pair J hs z v i hz hi)).trans Finset.card_le_two

theorem top_positive (J : Finset Cell) (hs : separated J) (g : Cell→Nat)
    (hbad : capacity stencil g J<J.card)
    (hmin : ∀ K ⊂ J,K.card≤capacity stencil g K)
    (z : Cell) (hz : z∈J) (htop : ∀ w∈J,w.2≤z.2)
    (v : Cell) (hv : v∈stencil z) (hg : 0<g v) :
    g v=1 ∧ ((v=plus z (-1,-2) ∧ plus z (-2,-2)∈J) ∨
              (v=plus z (1,-2) ∧ plus z (2,-2)∈J)) := by
  have hn : v∈neighborhood stencil J := Finset.mem_biUnion.mpr ⟨z,hz,hv⟩
  have hd := minimal_degree stencil g J hbad hmin v hn
  have h2 := degree_le_two J hs v hn
  have hg1 : g v=1 := by omega
  refine ⟨hg1,?_⟩
  obtain ⟨i,hi⟩ := (neighbor_iff z v).mp hv
  have hw : ∃ w∈degree stencil J v,w≠z := by
    by_contra h
    push_neg at h
    have hh : degree stencil J v⊆{z} := by
      intro w hw
      simpa using h w hw
    have hh' := Finset.card_le_card hh
    simp at hh'
    omega
  obtain ⟨w,hw,hne⟩ := hw
  obtain ⟨hwj,hwv⟩ := Finset.mem_filter.mp hw
  have he := other_eq J hs z w v i hz hwj (Ne.symm hne) hi hwv
  have hf := hs z hz w hwj (Ne.symm hne)
  rw [hi,he,dist_plus] at hf
  have hy := htop w hwj
  rw [he,hi] at hy
  change v.2+(inv (partner i)).2≤v.2+(inv i).2 at hy
  have hcase := top_index i hf (by omega)
  rcases hcase with rfl|rfl
  · left
    have hpos : v=plus z (-1,-2) := by
      rw [hi]
      apply Prod.ext <;> simp [plus,inv]
    refine ⟨hpos,?_⟩
    have hother : w=plus z (-2,-2) := by
      rw [he,hi]
      apply Prod.ext <;> simp [plus,inv,partner] <;> omega
    rw [←hother]
    exact hwj
  · right
    have hpos : v=plus z (1,-2) := by
      rw [hi]
      apply Prod.ext <;> simp [plus,inv]
    refine ⟨hpos,?_⟩
    have hother : w=plus z (2,-2) := by
      rw [he,hi]
      apply Prod.ext <;> simp [plus,inv,partner] <;> omega
    rw [←hother]
    exact hwj
end TruncatedSquare.Proof.DensityFourOneStencil
#print axioms TruncatedSquare.Proof.DensityFourOneStencil.degree_le_two
#print axioms TruncatedSquare.Proof.DensityFourOneStencil.top_positive
