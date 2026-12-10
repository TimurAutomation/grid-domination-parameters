import FinitePacking
import RectanglePorts
import PortGraphBudget
namespace TruncatedSquare.Proof.Rect
open TruncatedSquare.Geometry TruncatedSquare.GraphBudget TruncatedSquare.Proof.Packing
open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable def intrinsicSignal (m n : Nat) (v u : V) : Nat → Nat
  | 0 => 0
  | t+1 => intrinsicSignal m n v u t + (if InReach m n v t u then 1 else 0)

theorem intrinsic_signal_eq (m n : Nat) (hm : 0<m) (hn : 0<n)
    (v u : V) (hv : v∈rectangle m n) (hu : u∈rectangle m n) (t : Nat) :
    intrinsicSignal m n v u t=signal v u t := by
  classical
  have hv' := (rectangle_inside m n v).mp hv
  have hu' := (rectangle_inside m n u).mp hu
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [intrinsicSignal,signal,ih]
    have he := reach_equiv (m:Int) (n:Int) (by omega) (by omega) v u t hv' hu'
    simp only [mem_ball,he]

def Covers (A T : Finset V) (t r : Nat) : Prop :=
  T⊆A ∧ ∀ u∈A, r≤∑ v∈T, signal v u t

theorem covers_intrinsic (m n : Nat) (hm : 0<m) (hn : 0<n) (T : Finset V) (t r : Nat) :
    Covers (rectangle m n) T t r ↔
      T⊆rectangle m n ∧ ∀ u∈rectangle m n,r≤∑ v∈T,intrinsicSignal m n v u t := by
  unfold Covers
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun u hu => ?_⟩
    have he : (∑ v∈T,intrinsicSignal m n v u t)=∑ v∈T,signal v u t :=
      Finset.sum_congr rfl (fun v hv => intrinsic_signal_eq m n hm hn v u (hs hv) hu t)
    rw [he]
    exact h u hu
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun u hu => ?_⟩
    have he : (∑ v∈T,intrinsicSignal m n v u t)=∑ v∈T,signal v u t :=
      Finset.sum_congr rfl (fun v hv => intrinsic_signal_eq m n hm hn v u (hs hv) hu t)
    simpa only [he] using h u hu

def finiteBudget (A : Finset V) (v : V) : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | t+1,r+1 => finiteBudget A v t r+(A∩ball v t).card

theorem indicator_exact (A B : Finset V) :
    (∑ u∈A, if u∈B then (1:Nat) else 0)=(A∩B).card := by
  rw [←Finset.sum_filter]
  have he : A.filter (·∈B)=A∩B := by ext v; simp
  rw [he]
  simp

theorem finite_budget_eq (A : Finset V) (v : V) (t r : Nat) :
    finiteBudget A v t r=∑ u∈A,min r (signal v u t) := by
  induction t generalizing r with
  | zero => simp [finiteBudget,signal]
  | succ t ih =>
    cases r with
    | zero => simp [finiteBudget]
    | succ r =>
      simp only [finiteBudget,signal_clipped_succ,Finset.sum_add_distrib,indicator_exact,ih]

theorem finite_budget_le (A : Finset V) (v : V) (t r : Nat) :
    finiteBudget A v t r≤budget v t r := by
  rw [finite_budget_eq]
  exact graph_budget _ _ _ _

def K (A : Finset V) (t r : Nat) : Nat := A.sup (fun v => finiteBudget A v t r)
theorem finite_lower (A T : Finset V) (t r : Nat) (h : Covers A T t r) :
    r*A.card≤K A t r*T.card := by
  apply TruncatedSquare.weighted_capacity_bound T A (fun v u => signal v u t) r (K A t r) h.2
  intro v hv
  rw [←finite_budget_eq]
  exact Finset.le_sup (f:=fun v => finiteBudget A v t r) (h.1 hv)

theorem finite_feasible (A : Finset V) (t r : Nat) :
    (∃ T, Covers A T t r) ↔ ∀ u∈A,r≤∑ v∈A,signal v u t :=
  TruncatedSquare.all_towers_feasibility A A (fun v u => signal v u t) r

noncomputable def removable (A : Finset V) (t r : Nat) : Finset V := by
  classical
  exact A.filter (fun v => ∀ u∈A,r≤∑ z∈A.erase v,signal z u t)

theorem removable_mem (A : Finset V) (t r : Nat) (v : V) :
    v∈removable A t r ↔ v∈A ∧ ∀ u∈A,r≤∑ z∈A.erase v,signal z u t := by
  classical
  simp [removable]

theorem removable_subtract (A : Finset V) (t r : Nat) (v : V) :
    v∈removable A t r ↔ v∈A ∧
      ∀ u∈A,r≤(∑ z∈A,signal z u t)-signal v u t := by
  rw [removable_mem]
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨hv,fun u hu => ?_⟩
    have he := Finset.sum_erase_add (s:=A) (f:=fun z => signal z u t) hv
    have hh := h u hu
    omega
  · rintro ⟨hv,h⟩
    refine ⟨hv,fun u hu => ?_⟩
    have he := Finset.sum_erase_add (s:=A) (f:=fun z => signal z u t) hv
    have hh := h u hu
    omega

theorem signal_support (v u : V) (k : Nat) :
    0<signal v u (k+1) ↔ u∈ball v k := by
  by_cases h : u∈ball v k
  · simp [signal,h]
  · simp [signal,h,signal_zero v u k h]

def conflictSize (L : Finset V) (k : Nat) : Nat :=
  L.sup (fun v => (L.filter (fun u => u∈ball v (k+k))).card)

theorem conflict_pos (L : Finset V) (k : Nat) (h : L.Nonempty) :
    0<conflictSize L k := by
  obtain ⟨v,hv⟩ := h
  have hm : v∈L.filter (fun u => u∈ball v (k+k)) :=
    Finset.mem_filter.mpr ⟨hv,ball_reflexive _ _⟩
  have hp := Finset.card_pos.mpr ⟨v,hm⟩
  exact lt_of_lt_of_le hp (Finset.le_sup (f:=fun v => (L.filter (fun u => u∈ball v (k+k))).card) hv)

theorem no_removal (A T : Finset V) (t r : Nat) (h : Covers A T t r)
    (hL : removable A t r=∅) : T=A := by
  apply Finset.Subset.antisymm h.1
  intro v hv
  by_contra hn
  have hs : T⊆A.erase v := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hz),h.1 hz⟩
  have hr : v∈removable A t r := (removable_mem _ _ _ _).mpr ⟨hv,fun u hu =>
    le_trans (h.2 u hu) (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))⟩
  simpa [hL] using hr

theorem deletion_bound (A : Finset V) (k r : Nat)
    (h : ∀ u∈A,r≤∑ v∈A,signal v u (k+1)) :
    ∃ T, Covers A T (k+1) r ∧
      (removable A (k+1) r).card ≤
        conflictSize (removable A (k+1) r) k*(A.card-T.card) := by
  classical
  let L := removable A (k+1) r
  let C := fun v u => u∈ball v (k+k)
  have hM : ∀ v∈L,(L.filter (C v)).card≤conflictSize L k := by
    intro v hv
    exact Finset.le_sup (f:=fun v => (L.filter (C v)).card) hv
  obtain ⟨R,hR,hi,hc⟩ := finite_packing C
    (fun v => ball_reflexive v _) (fun v u h => ball_symmetric v u _ h) L (conflictSize L k) hM
  have hRA : R⊆A := fun v hv => ((removable_mem _ _ _ _).mp (hR hv)).1
  have hind : ∀ v∈R,∀ u∈A,r≤∑ z∈A.erase v,signal z u (k+1) :=
    fun v hv => ((removable_mem _ _ _ _).mp (hR hv)).2
  have hd : ∀ u∈A,∀ v∈R,∀ z∈R,signal v u (k+1)>0 → signal z u (k+1)>0 → v=z := by
    intro u hu v hv z hz hp hq
    exact hi v hv z hz (common_receiver_conflict v z u k
      ((signal_support _ _ _).mp hp) ((signal_support _ _ _).mp hq))
  refine ⟨A\R,⟨Finset.sdiff_subset,TruncatedSquare.disjoint_removal_feasible A R A _ r hRA h hind hd⟩,?_⟩
  rw [Finset.card_sdiff_of_subset hRA]
  have he : A.card-(A.card-R.card)=R.card := by
    have hs := Finset.card_le_card hRA
    omega
  rw [he]
  exact hc

/-- All conclusions of finiteRectangleFeasibility, with integer product inequalities equivalent
to the stated ceil bounds on nonempty feasible rectangles. -/
theorem P9_main (m n : Nat) (hm : 0<m) (hn : 0<n) (k r : Nat) :
    let A := rectangle m n
    let N := 4*m*n+2*m+2*n
    let t := k+1
    let L := removable A t r
    ((∃ T,Covers A T t r) ↔ ∀ u∈A,r≤∑ v∈A,signal v u t) ∧
    (∀ T,Covers A T t r → r*N≤K A t r*T.card) ∧
    (L=∅ → ∀ T,Covers A T t r → T=A) ∧
    ((∀ u∈A,r≤∑ v∈A,signal v u t) →
      ∃ T,Covers A T t r ∧ L.card≤conflictSize L k*(N-T.card)) ∧
    (L.Nonempty → 0<conflictSize L k) := by
  dsimp only
  refine ⟨finite_feasible _ _ _,?_,?_,?_,conflict_pos _ _⟩
  · intro T h
    rw [←rectangle_card m n]
    exact finite_lower _ _ _ _ h
  · intro h T ht
    exact no_removal _ _ _ _ ht h
  · intro h
    rw [←rectangle_card m n]
    exact deletion_bound _ _ _ h

theorem P9_original (m n : Nat) (hm : 0<m) (hn : 0<n) (k r : Nat) :
    (∀ T, Covers (rectangle m n) T (k+1) r ↔
      T⊆rectangle m n ∧ ∀ u∈rectangle m n,r≤∑ v∈T,intrinsicSignal m n v u (k+1)) ∧
    (∀ v, v∈removable (rectangle m n) (k+1) r ↔ v∈rectangle m n ∧
      ∀ u∈rectangle m n,r≤(∑ z∈rectangle m n,signal z u (k+1))-signal v u (k+1)) ∧
    (let A := rectangle m n
     let N := 4*m*n+2*m+2*n
     let t := k+1
     let L := removable A t r
     ((∃ T,Covers A T t r) ↔ ∀ u∈A,r≤∑ v∈A,signal v u t) ∧
     (∀ T,Covers A T t r → r*N≤K A t r*T.card) ∧
     (L=∅ → ∀ T,Covers A T t r → T=A) ∧
     ((∀ u∈A,r≤∑ v∈A,signal v u t) →
       ∃ T,Covers A T t r ∧ L.card≤conflictSize L k*(N-T.card)) ∧
     (L.Nonempty → 0<conflictSize L k)) :=
  ⟨fun T => covers_intrinsic m n hm hn T (k+1) r,
    fun v => removable_subtract _ _ _ v, P9_main m n hm hn k r⟩

end TruncatedSquare.Proof.Rect
#print axioms TruncatedSquare.Proof.Rect.P9_original
#print axioms TruncatedSquare.Proof.Rect.covers_intrinsic
#print axioms TruncatedSquare.Proof.Rect.finite_budget_eq
#print axioms TruncatedSquare.Proof.Rect.removable_subtract
#print axioms TruncatedSquare.Proof.Rect.P9_main
