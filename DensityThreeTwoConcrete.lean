import DensityThreeTwoCredits
import DensityThreeTwoGeometry
import DensityThreeTwoTransport
import Mathlib.Data.Finset.Prod

namespace TruncatedSquare.Proof.DensityThreeTwo
open TruncatedSquare.Geometry
open scoped BigOperators
abbrev Cell := Int × Int
def cell (v : V) : Cell := (v.x,v.y)
def slots (c : Cell) : Finset V :=
  {⟨c.1,c.2,.N⟩,⟨c.1,c.2,.E⟩,⟨c.1,c.2,.S⟩,⟨c.1,c.2,.W⟩}

theorem mem_slots (v : V) (c : Cell) : v ∈ slots c ↔ cell v = c := by
  rcases v with ⟨x,y,a⟩
  rcases c with ⟨i,j⟩
  cases a <;> simp [slots,cell,Prod.mk.injEq]

theorem slots_disjoint (c d : Cell) (h : c ≠ d) :
    Disjoint (slots c) (slots d) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  exact h (((mem_slots v c).mp hv).symm.trans ((mem_slots v d).mp hw))

theorem sum_slots (f : V → Nat) (c : Cell) :
    (∑ v ∈ slots c, f v) =
    f ⟨c.1,c.2,.N⟩ + f ⟨c.1,c.2,.E⟩ + f ⟨c.1,c.2,.S⟩ + f ⟨c.1,c.2,.W⟩ := by
  simp [slots,Finset.sum_insert,Nat.add_assoc]

theorem bridge_involutive : Function.Involutive bridge := by
  rintro ⟨x,y,a⟩
  cases a <;> simp [bridge]

def k (T : V → Bool) (c : Cell) : Nat :=
  TruncatedSquare.Construction.DensityThreeTwo.count (T ⟨c.1,c.2,.N⟩) (T ⟨c.1,c.2,.E⟩)
    (T ⟨c.1,c.2,.S⟩) (T ⟨c.1,c.2,.W⟩)
def w (T : V → Bool) (v : V) : Nat :=
  TruncatedSquare.Construction.DensityThreeTwo.credit (TruncatedSquare.Construction.DensityThreeTwo.bit (T v))
    (TruncatedSquare.Construction.DensityThreeTwo.bit (T (left v)) + TruncatedSquare.Construction.DensityThreeTwo.bit (T (right v)))

theorem bit_eq_toNat (b : Bool) : TruncatedSquare.Construction.DensityThreeTwo.bit b = b.toNat := by cases b <;> rfl
theorem bit_le_one (b : Bool) : TruncatedSquare.Construction.DensityThreeTwo.bit b ≤ 1 := by cases b <;> decide

theorem k_le_four (T : V → Bool) (c : Cell) : k T c ≤ 4 := by
  unfold k TruncatedSquare.Construction.DensityThreeTwo.count
  have hN := bit_le_one (T ⟨c.1,c.2,.N⟩)
  have hE := bit_le_one (T ⟨c.1,c.2,.E⟩)
  have hS := bit_le_one (T ⟨c.1,c.2,.S⟩)
  have hW := bit_le_one (T ⟨c.1,c.2,.W⟩)
  omega

theorem empty_of_zero (T : V → Bool) (c : Cell) (h : k T c = 0) :
    TruncatedSquare.Construction.DensityThreeTwo.emptyCell T c.1 c.2 := by
  unfold k TruncatedSquare.Construction.DensityThreeTwo.count at h
  intro a
  have hN : TruncatedSquare.Construction.DensityThreeTwo.bit (T ⟨c.1,c.2,.N⟩) = 0 := by omega
  have hE : TruncatedSquare.Construction.DensityThreeTwo.bit (T ⟨c.1,c.2,.E⟩) = 0 := by omega
  have hS : TruncatedSquare.Construction.DensityThreeTwo.bit (T ⟨c.1,c.2,.S⟩) = 0 := by omega
  have hW : TruncatedSquare.Construction.DensityThreeTwo.bit (T ⟨c.1,c.2,.W⟩) = 0 := by omega
  cases a
  · cases h' : T ⟨c.1,c.2,.N⟩ <;> simp_all [TruncatedSquare.Construction.DensityThreeTwo.bit]
  · cases h' : T ⟨c.1,c.2,.E⟩ <;> simp_all [TruncatedSquare.Construction.DensityThreeTwo.bit]
  · cases h' : T ⟨c.1,c.2,.S⟩ <;> simp_all [TruncatedSquare.Construction.DensityThreeTwo.bit]
  · cases h' : T ⟨c.1,c.2,.W⟩ <;> simp_all [TruncatedSquare.Construction.DensityThreeTwo.bit]

theorem emit_cell (T : V → Bool) (c : Cell) :
    (∑ v ∈ slots c, w T v) ≤ k T c + 2*(k T c-1) := by
  rw [sum_slots]
  simpa [k,w,TruncatedSquare.Construction.DensityThreeTwo.emit,left,right,cw,ccw,Nat.add_comm] using
    TruncatedSquare.Construction.DensityThreeTwo.emission (T ⟨c.1,c.2,.N⟩) (T ⟨c.1,c.2,.E⟩)
      (T ⟨c.1,c.2,.S⟩) (T ⟨c.1,c.2,.W⟩)

theorem face_le_one (T : V → Bool) (v : V) : TruncatedSquare.Construction.DensityThreeTwo.face T v ≤ 1 := by
  unfold TruncatedSquare.Construction.DensityThreeTwo.face
  rw [← bit_eq_toNat]
  exact bit_le_one _
theorem side_le_two (T : V → Bool) (v : V) : TruncatedSquare.Construction.DensityThreeTwo.side T v ≤ 2 := by
  unfold TruncatedSquare.Construction.DensityThreeTwo.side
  simp only [← bit_eq_toNat]
  have h₁ := bit_le_one (T (left (bridge v)))
  have h₂ := bit_le_one (T (right (bridge v)))
  omega

theorem receive_empty (T : V → Bool) (c : Cell)
    (hD : ∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v) (hE : k T c = 0) :
    2 ≤ ∑ v ∈ slots c, w T (bridge v) := by
  let vN : V := ⟨c.1,c.2,.N⟩
  let vE : V := ⟨c.1,c.2,.E⟩
  let vS : V := ⟨c.1,c.2,.S⟩
  let vW : V := ⟨c.1,c.2,.W⟩
  have h := empty_of_zero T c hE
  have hN := hD vN
  have hE' := hD vE
  have hS := hD vS
  have hW := hD vW
  change 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T ⟨c.1,c.2,.N⟩ at hN
  change 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T ⟨c.1,c.2,.E⟩ at hE'
  change 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T ⟨c.1,c.2,.S⟩ at hS
  change 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T ⟨c.1,c.2,.W⟩ at hW
  rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .N h] at hN
  rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .E h] at hE'
  rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .S h] at hS
  rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .W h] at hW
  have hcredit := TruncatedSquare.Construction.DensityThreeTwo.empty_credit
    (TruncatedSquare.Construction.DensityThreeTwo.face T vN) (TruncatedSquare.Construction.DensityThreeTwo.face T vE)
    (TruncatedSquare.Construction.DensityThreeTwo.face T vS) (TruncatedSquare.Construction.DensityThreeTwo.face T vW)
    (TruncatedSquare.Construction.DensityThreeTwo.side T vN) (TruncatedSquare.Construction.DensityThreeTwo.side T vE)
    (TruncatedSquare.Construction.DensityThreeTwo.side T vS) (TruncatedSquare.Construction.DensityThreeTwo.side T vW)
    (face_le_one T vN) (face_le_one T vE) (face_le_one T vS) (face_le_one T vW)
    (side_le_two T vN) (side_le_two T vE) (side_le_two T vS) (side_le_two T vW)
    (by simpa [vN,vE,vW,left,right,cw,ccw] using hN)
    (by simpa [vN,vE,vS,left,right,cw,ccw] using hE')
    (by simpa [vS,vE,vW,left,right,cw,ccw] using hS)
    (by simpa [vN,vS,vW,left,right,cw,ccw] using hW)
  rw [sum_slots]
  simpa [w,bit_eq_toNat,TruncatedSquare.Construction.DensityThreeTwo.face,TruncatedSquare.Construction.DensityThreeTwo.side,vN,vE,vS,vW] using hcredit

def window (n : Nat) : Finset Cell :=
  ((Finset.range (2*n+1)).product (Finset.range (2*n+1))).image
    (fun p : Nat × Nat => ((p.1 : Int)-n,(p.2 : Int)-n))

theorem mem_window (n : Nat) (c : Cell) : c ∈ window n ↔
    -(n:Int) ≤ c.1 ∧ c.1 ≤ n ∧ -(n:Int) ≤ c.2 ∧ c.2 ≤ n := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := Finset.mem_image.mp h
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    dsimp
    omega
  · rintro ⟨hx₁,hx₂,hy₁,hy₂⟩
    refine Finset.mem_image.mpr ⟨((c.1+(n:Int)).toNat,(c.2+(n:Int)).toNat),?_,?_⟩
    · apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_range.mpr <;> omega
    · apply Prod.ext <;> dsimp <;> omega

theorem window_card (n : Nat) : (window n).card = (2*n+1)^2 := by
  unfold window
  rw [Finset.card_image_of_injective]
  · simp [pow_two]
  · intro a b h
    apply Prod.ext
    · have h' := congrArg Prod.fst h
      dsimp at h'
      omega
    · have h' := congrArg Prod.snd h
      dsimp at h'
      omega

theorem window_mono (n : Nat) : window n ⊆ window (n+1) := by
  intro c hc
  have h := (mem_window n c).mp hc
  apply (mem_window (n+1) c).mpr
  omega

theorem bridge_window (n : Nat) (c : Cell) (v : V)
    (hc : c ∈ window n) (hv : v ∈ slots c) :
    bridge v ∈ (window (n+1)).biUnion slots := by
  have hvc := (mem_slots v c).mp hv
  have h := (mem_window n (cell v)).mp (hvc.symm ▸ hc)
  apply Finset.mem_biUnion.mpr
  refine ⟨cell (bridge v),?_,(mem_slots _ _).mpr rfl⟩
  apply (mem_window (n+1) _).mpr
  rcases v with ⟨x,y,a⟩
  cases a <;> simp [cell,bridge] at h ⊢ <;> omega

theorem budget_balance (A : Finset Cell) (T : V → Bool) :
    (∑ c ∈ A, (k T c+2*(k T c-1))) + 2*A.card =
    3*(∑ c ∈ A, k T c) + 2*(A.filter (fun c => k T c = 0)).card := by
  have hc : (∑ c ∈ A, if k T c=0 then (1:Nat) else 0) =
      (A.filter (fun c => k T c=0)).card := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ c ∈ A, (k T c+2*(k T c-1)+2) := by
      simp [Finset.sum_add_distrib,Nat.mul_comm]
    _ = ∑ c ∈ A, (3*k T c+2*(if k T c=0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : k T c=0 <;> simp [h] <;> omega
    _ = ∑ c ∈ A, (k T c+k T c+k T c+
        ((if k T c=0 then (1:Nat) else 0)+(if k T c=0 then 1 else 0))) := by
      apply Finset.sum_congr rfl
      intro c _
      omega
    _ = _ := by
      simp only [Finset.sum_add_distrib,hc]
      omega

/-- Every actual tower set in the infinite port graph satisfies the finite
window inequality, not merely a conditional aggregate credit hypothesis. -/
theorem finite_square_bound (T : V → Bool)
    (hD : ∀ v, 2 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v) (n : Nat) :
    2*(2*n+1)^2 ≤ 3*(∑ c ∈ window n, k T c) + 80*(n+1) := by
  let A := window n
  let B := window (n+1)
  let E := A.filter (fun c => k T c=0)
  have hglobal := local_to_global E B slots bridge bridge_involutive.injective
    (w T) (k T) (fun c _ d _ h => slots_disjoint c d h)
    (fun c hc => receive_empty T c hD (Finset.mem_filter.mp hc).2)
    (fun c hc v hv => bridge_window n c v (Finset.mem_filter.mp hc).1 hv)
    (fun c _ => emit_cell T c)
    (fun c _ d _ h => slots_disjoint c d h)
  have hann := annulus_budget A B (k T) (window_mono n)
    (fun c _ => k_le_four T c)
  have hbal := budget_balance A T
  have hA : A.card = (2*n+1)^2 := window_card n
  have hB : B.card = A.card+8*(n+1) := by
    simp only [B,window_card,hA]
    ring
  have hd : B.card - A.card = 8*(n+1) := by omega
  rw [hd] at hann
  have hE : E.card = (A.filter (fun c => k T c=0)).card := rfl
  rw [hE] at hglobal
  have hg := le_trans hglobal hann
  rw [← hA]
  change 2*A.card ≤ 3*(∑ c ∈ A, k T c)+80*(n+1) 
  omega

end TruncatedSquare.Proof.DensityThreeTwo
#print axioms TruncatedSquare.Proof.DensityThreeTwo.receive_empty
#print axioms TruncatedSquare.Proof.DensityThreeTwo.finite_square_bound
