import DensityFourOneGeometry
import DensityFourOneStencil
namespace TruncatedSquare.Proof.DensityFourOneExcess
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityFourOneBridge TruncatedSquare.Proof.DensityFourOneStencil
open scoped BigOperators

def port (z : Cell) : V := ⟨z.1,z.2,.N⟩
def countPort (P : Port→Prop) [DecidablePred P] (T : V→Bool) (u : V) : Nat :=
  ((ball u 3).filter (fun v => T v=true ∧ P v.a)).card
def nset (T : V→Bool) (u : V) : Finset V :=
  (ball u 3).filter (fun v => T v=true ∧ v.a=.N)
def oset (T : V→Bool) (u : V) : Finset V :=
  (ball u 3).filter (fun v => T v=true ∧ v.a≠.N)
def a (T : V→Bool) (u : V) : Nat := (nset T u).card
def b (T : V→Bool) (u : V) : Nat := (oset T u).card
def excess (T : V→Bool) (u : V) : Nat := a T u+b T u-max 1 (a T u)
def g (T : V→Bool) (z : Cell) : Nat := excess T (port z)

theorem npos (T : V→Bool) (u v : V) (hv : v∈physicalBall u)
    (ht : T v=true) (hp : v.a=.N) : 0<a T u :=
  Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨(physical_mem _ _).mp hv,ht,hp⟩⟩
theorem opos (T : V→Bool) (u v : V) (hv : v∈physicalBall u)
    (ht : T v=true) (hp : v.a≠.N) : 0<b T u :=
  Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨(physical_mem _ _).mp hv,ht,hp⟩⟩
theorem a_b_pos (T : V→Bool) (hT : covered T) (u : V) :
    0<a T u+b T u := by
  obtain ⟨v,hv,ht⟩ := hT u
  by_cases hp : v.a=.N
  · have h := npos T u v ((physical_mem _ _).mpr hv) ht hp
    omega
  · have h := opos T u v ((physical_mem _ _).mpr hv) ht hp
    omega

theorem excess_pos_a (T : V→Bool) (u : V) (h : 0<a T u) :
    excess T u=b T u := by
  unfold excess
  rw [max_eq_right (by omega : 1≤a T u)]
  omega
theorem excess_zero_a (T : V→Bool) (u : V) (h : a T u=0) :
    excess T u=b T u-1 := by simp [excess,h]

theorem zero_of_excess (T : V→Bool) (u : V) (h : excess T u=0) : zero T u := by
  intro v hv w hw hne ha
  by_cases ht : T v=false
  · exact Or.inl ht
  by_cases ht' : T w=false
  · exact Or.inr ht'
  have tv : T v=true := by cases he : T v <;> simp_all
  have tw : T w=true := by cases he : T w <;> simp_all
  by_cases hn : v.a=.N
  · have ha' := npos T u v hv tv hn
    have hp : w.a≠.N := ha.resolve_left (by simp [hn])
    have hb' := opos T u w hw tw hp
    rw [excess_pos_a T u ha'] at h
    omega
  · by_cases hm : w.a=.N
    · have ha' := npos T u w hw tw hm
      have hb' := opos T u v hv tv hn
      rw [excess_pos_a T u ha'] at h
      omega
    · have hb' : 1<b T u := by
        apply Finset.one_lt_card.mpr
        exact ⟨v,Finset.mem_filter.mpr ⟨(physical_mem _ _).mp hv,tv,hn⟩,
          w,Finset.mem_filter.mpr ⟨(physical_mem _ _).mp hw,tw,hm⟩,hne⟩
      unfold excess at h
      omega

theorem oset_mem (T : V→Bool) (u v : V) :
    v∈oset T u ↔ v∈other u ∧ T v=true := by
  simp only [oset,other,Finset.mem_filter,List.mem_filter,bne_iff_ne,Bool.and_eq_true]
  rw [physical_mem]
  tauto
theorem one_of_excess (T : V→Bool) (u : V) (ha : 0<a T u) (h : excess T u=1) :
    one T u := by
  have hb : b T u=1 := (excess_pos_a T u ha).symm.trans h
  have hb' : (oset T u).card=1 := hb
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<(oset T u).card)
  refine ⟨⟨v,(oset_mem T u v).mp hv⟩,?_⟩
  intro v hv w hw hne
  by_cases ht : T v=false
  · exact Or.inl ht
  by_cases ht' : T w=false
  · exact Or.inr ht'
  have tv : T v=true := by cases he : T v <;> simp_all
  have tw : T w=true := by cases he : T w <;> simp_all
  have hv' := (oset_mem T u v).mpr ⟨hv,tv⟩
  have hw' := (oset_mem T u w).mpr ⟨hw,tw⟩
  exact False.elim (hne ((Finset.card_le_one.mp (by omega : (oset T u).card≤1)) v hv' w hw'))

theorem shift_inj (x y : Int) : Function.Injective (shift x y) := by
  intro u v h
  have he := congrArg (shift (-x) (-y)) h
  cases u <;> cases v <;> simpa [shift,Int.add_assoc] using he

theorem count_shift (P : Port→Prop) [DecidablePred P] (T : V→Bool) (x y : Int) (u : V) :
    countPort P T (shift x y u)=countPort P (T ∘ shift x y) u := by
  unfold countPort
  rw [ball_shift,Finset.filter_image,Finset.card_image_of_injective _ (shift_inj x y)]
  rfl
theorem excess_shift (T : V→Bool) (x y : Int) (u : V) :
    excess T (shift x y u)=excess (T ∘ shift x y) u := by
  have ha := count_shift (fun p => p=.N) T x y u
  have hb := count_shift (fun p => p≠.N) T x y u
  change a T (shift x y u)=a (T ∘ shift x y) u at ha
  change b T (shift x y u)=b (T ∘ shift x y) u at hb
  unfold excess
  rw [ha,hb]

theorem cover_shift (T : V→Bool) (h : covered T) (x y : Int) :
    covered (T ∘ shift x y) := by
  intro u
  obtain ⟨v,hv,ht⟩ := h (shift x y u)
  rw [ball_shift] at hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨w,hw,ht⟩
theorem guard_shift (T : V→Bool) (x y : Int) (u : V) (h : guard T (shift x y u)) :
    guard (T ∘ shift x y) u := by
  refine ⟨h.1,?_⟩
  intro v hv
  apply h.2
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
  apply List.mem_map.mpr
  refine ⟨d,hd,?_⟩
  congr 1 <;> simp [shift] <;> omega

end TruncatedSquare.Proof.DensityFourOneExcess
#print axioms TruncatedSquare.Proof.DensityFourOneExcess.zero_of_excess
#print axioms TruncatedSquare.Proof.DensityFourOneExcess.one_of_excess
#print axioms TruncatedSquare.Proof.DensityFourOneExcess.excess_shift
#print axioms TruncatedSquare.Proof.DensityFourOneExcess.guard_shift
