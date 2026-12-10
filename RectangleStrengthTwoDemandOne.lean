import RectangleBudget
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Packing
open scoped BigOperators

def topE (m n : Nat) : Finset V :=
  (Finset.range n).image (fun i : Nat => ⟨i,m,.E⟩)

theorem topE_mem (m n : Nat) (v : V) :
    v∈topE m n ↔ v.a=.E ∧ v.y=m ∧ 0≤v.x ∧ v.x<n := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_range.mp hi
    change Port.E=Port.E ∧ (m:Int)=m ∧ 0≤(i:Int) ∧ (i:Int)<n
    exact ⟨rfl,rfl,by omega,by omega⟩
  · rintro ⟨ha,hy,hx,hxn⟩
    rcases v with ⟨x,y,a⟩
    dsimp at *
    refine Finset.mem_image.mpr ⟨x.toNat,Finset.mem_range.mpr (by omega),?_⟩
    have he : (x.toNat:Int)=x := by omega
    simp [he,ha,hy]

theorem topE_card (m n : Nat) : (topE m n).card=n := by
  unfold topE
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    have he := congrArg V.x h
    change (i:Int)=(j:Int) at he
    exact_mod_cast he

def witness21 (m n : Nat) : Finset V := vports m n .N 0 ∪ topE m n

theorem witness21_inside (m n : Nat) :
    witness21 m n ⊆ rectangle m n := by
  intro v hv
  rw [rectangle_inside]
  rcases Finset.mem_union.mp hv with h|h
  · have hh := (mem_vports _ _ _ _ _).mp h
    rcases v with ⟨x,y,a⟩
    dsimp at hh
    rcases hh with ⟨rfl,hx,hxn,hy,hym⟩
    change 0≤x ∧ x≤(n:Int) ∧ 0≤y ∧ y≤(m:Int) ∧ y<(m:Int)
    exact ⟨hx,hxn,by omega,by omega,by omega⟩
  · have hh := (topE_mem _ _ _).mp h
    rcases v with ⟨x,y,a⟩
    dsimp at hh
    rcases hh with ⟨rfl,rfl,hx,hxn⟩
    change 0≤x ∧ x≤(n:Int) ∧ 0≤(m:Int) ∧ (m:Int)≤m ∧ x<(n:Int)
    exact ⟨hx,by omega,by omega,le_rfl,hxn⟩

theorem witness21_card (m n : Nat) : (witness21 m n).card=m*n+m+n := by
  have hd : Disjoint (vports m n .N 0) (topE m n) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact Port.noConfusion (((mem_vports _ _ _ _ _).mp hv).1.symm.trans ((topE_mem _ _ _).mp hw).1)
  unfold witness21
  rw [Finset.card_union_of_disjoint hd,vports_card,topE_card]
  ring

theorem north_selected (m n : Nat) (x y : Int) (hx : 0≤x) (hxn : x≤n)
    (hy : 0≤y) (hym : y<m) : ⟨x,y,.N⟩∈witness21 m n := by
  apply Finset.mem_union.mpr
  left
  apply (mem_vports _ _ _ _ _).mpr
  change Port.N=Port.N ∧ 0≤x ∧ x≤(n:Int) ∧ (0:Int)≤y ∧ y<(m:Int)+0
  exact ⟨rfl,hx,hxn,hy,by omega⟩

theorem top_selected (m n : Nat) (x : Int) (hx : 0≤x) (hxn : x<n) :
    ⟨x,m,.E⟩∈witness21 m n :=
  Finset.mem_union.mpr (Or.inr ((topE_mem _ _ _).mpr ⟨rfl,rfl,hx,hxn⟩))

theorem witness21_reach (m n : Nat) (u : V) (hu : u∈rectangle m n) :
    ∃ v∈witness21 m n, Step v u := by
  have hi := (rectangle_inside m n u).mp hu
  rcases u with ⟨x,y,a⟩
  rcases hi with ⟨hx,hxn,hy,hym,ha⟩
  change 0≤x at hx
  change x≤(n:Int) at hxn
  change 0≤y at hy
  change y≤(m:Int) at hym
  cases a
  · change y<(m:Int) at ha
    exact ⟨⟨x,y,.N⟩,north_selected m n x y hx hxn hy ha,Or.inl rfl⟩
  · change x<(n:Int) at ha
    by_cases h : y<(m:Int)
    · exact ⟨⟨x,y,.N⟩,north_selected m n x y hx hxn hy h,Or.inr (Or.inl rfl)⟩
    · have he : y=m := by omega
      subst y
      exact ⟨⟨x,m,.E⟩,top_selected m n x hx ha,Or.inl rfl⟩
  · change (0:Int)<y at ha
    refine ⟨⟨x,y-1,.N⟩,north_selected m n x (y-1) hx hxn (by omega) (by omega),?_⟩
    exact Or.inr (Or.inr (Or.inr (by simp [bridge])))
  · change (0:Int)<x at ha
    by_cases h : y<(m:Int)
    · exact ⟨⟨x,y,.N⟩,north_selected m n x y hx hxn hy h,Or.inr (Or.inr (Or.inl rfl))⟩
    · have he : y=m := by omega
      subst y
      refine ⟨⟨x-1,m,.E⟩,top_selected m n (x-1) (by omega) (by omega),?_⟩
      exact Or.inr (Or.inr (Or.inr (by simp [bridge])))

theorem witness21_covers (m n : Nat) : Covers (rectangle m n) (witness21 m n) 2 1 := by
  refine ⟨witness21_inside m n,?_⟩
  intro u hu
  obtain ⟨v,hv,hr⟩ := witness21_reach m n u hu
  have hb : u∈ball v 1 := (mem_ball _ _ _).mpr (reach_step _ _ hr)
  have hs : 1≤signal v u 2 := (signal_support v u 1).mpr hb
  exact le_trans hs (Finset.single_le_sum (f:=fun z => signal z u 2) (fun _ _ => Nat.zero_le _) hv)

theorem P7_21_main (m n : Nat) (hm : 0<m) (hn : 0<n) :
    ∃ T : Finset V, T⊆rectangle m n ∧
      (∀ u∈rectangle m n,1≤∑ v∈T,intrinsicSignal m n v u 2) ∧ T.card=m*n+m+n := by
  have h := (covers_intrinsic m n hm hn (witness21 m n) 2 1).mp (witness21_covers m n)
  exact ⟨witness21 m n,h.1,h.2,witness21_card m n⟩

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.P7_21_main
