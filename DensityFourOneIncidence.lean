import DensityFourOneHall
import DensityFourOneRepresentatives
import InfiniteCapacity
namespace TruncatedSquare.Proof.DensityFourOneIncidence
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityFourOneBridge TruncatedSquare.Proof.DensityFourOneStencil TruncatedSquare.Proof.DensityFourOneExcess TruncatedSquare.Proof.DensityFourOneCross TruncatedSquare.Proof.DensityFourOneRepresentatives
open scoped BigOperators

theorem port_inj : Function.Injective port := by
  intro u v h
  have hx := congrArg V.x h
  have hy := congrArg V.y h
  exact Prod.ext hx hy
theorem cross_symm (z w : Cell) : w∈cross z ↔ z∈cross w := by
  have h (x y : Cell) (h : y∈cross x) : x∈cross y := by
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    apply Finset.mem_image.mpr
    refine ⟨(-d.1,-d.2),?_,?_⟩
    · simp only [cross0,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
    · rw [←he]
      apply Prod.ext <;> simp [plus]
  exact ⟨h z w,h w z⟩

theorem nball_origin : (ball ⟨0,0,.N⟩ 3).filter (fun v => v.a=.N) =
    cross0.image port := by
  rw [←physical_exact]
  decide +kernel
theorem nball_exact (z : Cell) : (ball (port z) 3).filter (fun v => v.a=.N) =
    (cross z).image port := by
  have hs : shift z.1 z.2 ⟨0,0,.N⟩=port z := by simp [shift,port]
  rw [←hs,ball_shift,Finset.filter_image]
  change ((ball ⟨0,0,.N⟩ 3).filter (fun v => v.a=.N)).image (shift z.1 z.2)=_
  rw [nball_origin]
  unfold cross
  rw [Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro v _
  exact TruncatedSquare.Proof.DensityFourOneHall.port_shift z v

theorem nball_mem (z w : Cell) : port w∈ball (port z) 3 ↔ w∈cross z := by
  constructor
  · intro h
    have hh : port w∈(ball (port z) 3).filter (fun v=>v.a=.N) := Finset.mem_filter.mpr ⟨h,rfl⟩
    rw [nball_exact] at hh
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hh
    rwa [port_inj he] at hv
  · intro h
    have hh : port w∈(ball (port z) 3).filter (fun v=>v.a=.N) := by
      rw [nball_exact]
      exact Finset.mem_image.mpr ⟨w,h,rfl⟩
    exact (Finset.mem_filter.mp hh).1

theorem direction_count (v : V) :
    ((ball v 3).filter (fun u=>u.a=.N)).card=if v.a=.N then 5 else 4 := by
  rcases v with ⟨x,y,p⟩
  have he : shift x y ⟨0,0,p⟩=⟨x,y,p⟩ := by simp [shift]
  rw [←he,ball_shift,Finset.filter_image,Finset.card_image_of_injective _ (shift_inj x y)]
  change ((ball ⟨0,0,p⟩ 3).filter (fun u=>u.a=.N)).card=if p=.N then 5 else 4
  rw [←physical_exact]
  cases p <;> decide +kernel

theorem card_filter_sum {α : Type} (S : Finset α) (P : α→Prop) [DecidablePred P] :
    (S.filter P).card=∑ x∈S,if P x then 1 else 0 := by
  rw [←Finset.sum_filter]
  simp

def aX (X : Finset Cell) (z : Cell) : Nat := (X.filter (fun w=>z∈cross w)).card
theorem aX_le (T : V→Bool) (X : Finset Cell) (z : Cell) (hX : ∀ w∈X,T (port w)=true) :
    aX X z≤a T (port z) := by
  unfold aX a
  rw [←Finset.card_image_of_injective _ port_inj]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hwX,hzw⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨(nball_mem z w).mpr ((cross_symm w z).mp hzw),hX w hwX,rfl⟩
theorem aX_positive (X : Finset Cell) (z : Cell) : 0<aX X z ↔ z∈crossUnion X := by
  unfold aX crossUnion
  rw [Finset.card_pos]
  constructor
  · rintro ⟨w,hw⟩
    exact Finset.mem_biUnion.mpr ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
  · intro h
    obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp h
    exact ⟨w,Finset.mem_filter.mpr ⟨hw,hz⟩⟩
theorem sum_aX (X A : Finset Cell) (hA : crossUnion X⊆A) :
    (∑ z∈A,aX X z)=5*X.card := by
  simp only [aX,card_filter_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w∈X,(cross w).card := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [←card_filter_sum]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hA (cross_subset_union X w hw h),h⟩⟩
    _ = _ := by simp [cross_card,Nat.mul_comm]

theorem max_sum (T : V→Bool) (X A : Finset Cell) (hA : crossUnion X⊆A)
    (hX : ∀ w∈X,T (port w)=true) :
    5*X.card+A.card-(crossUnion X).card≤∑ z∈A,max 1 (a T (port z)) := by
  have hh : ∀ z∈A,aX X z+(if z∈crossUnion X then 0 else 1)≤max 1 (a T (port z)) := by
    intro z _
    have h := aX_le T X z hX
    by_cases hz : z∈crossUnion X
    · simp [hz]
      omega
    · have h0 : aX X z=0 := by
        by_contra hn
        exact hz ((aX_positive X z).mp (by omega))
      simp [hz,h0]
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib,sum_aX X A hA] at hs
  have hcomp : (∑ z∈A,if z∈crossUnion X then 0 else 1)=(A.filter (fun z=>z∉crossUnion X)).card := by
    rw [card_filter_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z∈crossUnion X <;> simp [hz]
  rw [hcomp] at hs
  have he : A.filter (fun z=>z∉crossUnion X)=A\crossUnion X := by ext z; simp
  rw [he,Finset.card_sdiff_of_subset hA] at hs
  have hle := Finset.card_le_card hA
  omega

theorem total_count (T : V→Bool) (u : V) :
    a T u+b T u=((ball u 3).filter (fun v=>T v=true)).card := by
  unfold a b nset oset
  let S := (ball u 3).filter (fun v=>T v=true)
  have he1 : (ball u 3).filter (fun v=>T v=true ∧ v.a=.N)=S.filter (fun v=>v.a=.N) := by
    ext v
    simp [S,and_assoc]
  have he2 : (ball u 3).filter (fun v=>T v=true ∧ v.a≠.N)=S.filter (fun v=>v.a≠.N) := by
    ext v
    simp [S,and_assoc]
  rw [he1,he2]
  exact Finset.card_filter_add_card_filter_not (s:=S) (fun v=>v.a=.N)

theorem direction_bounded (v : V) (A : Finset Cell) :
    (A.filter (fun z=>v∈ball (port z) 3)).card≤if v.a=.N then 5 else 4 := by
  rw [←direction_count v,←Finset.card_image_of_injective _ port_inj]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_filter.mpr ⟨TruncatedSquare.Proof.Packing.ball_symmetric _ _ _ (Finset.mem_filter.mp hz).2,rfl⟩

theorem total_sum_bound (T : V→Bool) (A : Finset Cell) (S : Finset V)
    (hS : ∀ z∈A, (ball (port z) 3).filter (fun v=>T v=true)⊆S) :
    (∑ z∈A,(a T (port z)+b T (port z)))≤4*S.card+(S.filter (fun v=>v.a=.N)).card := by
  calc
    _ ≤ ∑ z∈A,(S.filter (fun v=>v∈ball (port z) 3)).card := by
      apply Finset.sum_le_sum
      intro z hz
      rw [total_count]
      apply Finset.card_le_card
      intro v hv
      exact Finset.mem_filter.mpr ⟨hS z hz hv,(Finset.mem_filter.mp hv).1⟩
    _ = ∑ v∈S,(A.filter (fun z=>v∈ball (port z) 3)).card := by
      simp only [card_filter_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ v∈S,(if v.a=.N then 5 else 4) :=
      Finset.sum_le_sum (fun v _=>direction_bounded v A)
    _ = _ := by
      have he : (∑ v∈S,(if v.a=.N then 5 else 4)) =
          ∑ v∈S,(4+(if v.a=.N then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        split_ifs <;> decide
      rw [he,Finset.sum_add_distrib,←card_filter_sum]
      simp [Nat.mul_comm]

end TruncatedSquare.Proof.DensityFourOneIncidence
#print axioms TruncatedSquare.Proof.DensityFourOneIncidence.max_sum
#print axioms TruncatedSquare.Proof.DensityFourOneIncidence.total_sum_bound
