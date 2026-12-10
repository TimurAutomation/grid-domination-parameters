import DensityThreeOneFinite
import DensityThreeTwoExact

namespace TruncatedSquare.Proof.DensityThreeOne
open TruncatedSquare.Geometry
open TruncatedSquare.Proof.DensityThreeTwo
open scoped BigOperators
set_option maxRecDepth 10000

def moveCell (c : Cell) (dx dy : Int) : Cell := (c.1+dx,c.2+dy)
def pack (n e s w : Bool) : Nat := n.toNat+2*e.toNat+4*s.toNat+8*w.toNat

theorem pack_facts : ∀ n e s w : Bool,
    pack n e s w < 16 ∧
    maskBit (pack n e s w) 0 = n.toNat ∧
    maskBit (pack n e s w) 1 = e.toNat ∧
    maskBit (pack n e s w) 2 = s.toNat ∧
    maskBit (pack n e s w) 3 = w.toNat ∧
    cost (pack n e s w) = n.toNat+e.toNat+s.toNat+w.toNat := by decide

def mask (T : V → Bool) (c : Cell) : Nat :=
  pack (T ⟨c.1,c.2,.N⟩) (T ⟨c.1,c.2,.E⟩) (T ⟨c.1,c.2,.S⟩) (T ⟨c.1,c.2,.W⟩)

theorem mask_facts (T : V → Bool) (c : Cell) :
    mask T c < 16 ∧
    maskBit (mask T c) 0 = (T ⟨c.1,c.2,.N⟩).toNat ∧
    maskBit (mask T c) 1 = (T ⟨c.1,c.2,.E⟩).toNat ∧
    maskBit (mask T c) 2 = (T ⟨c.1,c.2,.S⟩).toNat ∧
    maskBit (mask T c) 3 = (T ⟨c.1,c.2,.W⟩).toNat ∧
    cost (mask T c) = k T c := by
  simpa only [mask,k,TruncatedSquare.Construction.DensityThreeTwo.count,bit_eq_toNat] using
    pack_facts (T ⟨c.1,c.2,.N⟩) (T ⟨c.1,c.2,.E⟩) (T ⟨c.1,c.2,.S⟩) (T ⟨c.1,c.2,.W⟩)

theorem mask_lt (T : V → Bool) (c : Cell) : mask T c < 16 := (mask_facts T c).1
theorem cost_mask (T : V → Bool) (c : Cell) : cost (mask T c) = k T c :=
  (mask_facts T c).2.2.2.2.2

@[simp] theorem mask_N (T : V → Bool) (c : Cell) :
    maskBit (mask T c) 0 = (T ⟨c.1,c.2,.N⟩).toNat := (mask_facts T c).2.1
@[simp] theorem mask_E (T : V → Bool) (c : Cell) :
    maskBit (mask T c) 1 = (T ⟨c.1,c.2,.E⟩).toNat := (mask_facts T c).2.2.1
@[simp] theorem mask_S (T : V → Bool) (c : Cell) :
    maskBit (mask T c) 2 = (T ⟨c.1,c.2,.S⟩).toNat := (mask_facts T c).2.2.2.1
@[simp] theorem mask_W (T : V → Bool) (c : Cell) :
    maskBit (mask T c) 3 = (T ⟨c.1,c.2,.W⟩).toNat := (mask_facts T c).2.2.2.2.1

def north (c : Cell) := moveCell c 0 1
def east (c : Cell) := moveCell c 1 0
def south (c : Cell) := moveCell c 0 (-1)
def west (c : Cell) := moveCell c (-1) 0
def ne (c : Cell) := moveCell c 1 1

/-- This predicate has the same radius-two support as the original
(3,1) broadcast. The DensityThreeTwo clipped reception threshold one is equivalent
to the raw threshold one, since every nonzero contribution stays positive. -/
def dominates (T : V → Bool) : Prop :=
  ∀ v, 1 ≤ TruncatedSquare.Construction.DensityThreeTwo.reception T v

theorem physical_supported (T : V → Bool) (hD : dominates T) (c : Cell) :
    supported (mask T c) (mask T (north c)) (mask T (east c))
      (mask T (south c)) (mask T (west c)) := by
  unfold supported
  by_cases hm : mask T c = 0
  · right
    have hk : k T c=0 := by rw [← cost_mask,hm]; decide
    have he := empty_of_zero T c hk
    have hN := hD ⟨c.1,c.2,.N⟩
    have hE := hD ⟨c.1,c.2,.E⟩
    have hS := hD ⟨c.1,c.2,.S⟩
    have hW := hD ⟨c.1,c.2,.W⟩
    rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .N he] at hN
    rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .E he] at hE
    rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .S he] at hS
    rw [TruncatedSquare.Construction.DensityThreeTwo.empty_reception T c.1 c.2 .W he] at hW
    simp only [mask_N,mask_E,mask_S,mask_W,north,east,south,west,moveCell]
    simp [TruncatedSquare.Construction.DensityThreeTwo.face,TruncatedSquare.Construction.DensityThreeTwo.side,left,right,bridge,cw,ccw,sub_eq_add_neg] at hN hE hS hW
    simp [sub_eq_add_neg]
    omega
  · exact Or.inl hm

def corner0 (T : V → Bool) (c : Cell) := F 0 (mask T c) (mask T (north c)) (mask T (east c))
def corner1 (T : V → Bool) (c : Cell) := F 1 (mask T c) (mask T (east c)) (mask T (south c))
def corner2 (T : V → Bool) (c : Cell) := F 2 (mask T c) (mask T (south c)) (mask T (west c))
def corner3 (T : V → Bool) (c : Cell) := F 3 (mask T c) (mask T (west c)) (mask T (north c))

theorem physical_star (T : V → Bool) (hD : dominates T)
    (hstar : ∀ m n e s w : Nat, m<16 → n<16 → e<16 → s<16 → w<16 →
      supported m n e s w → 8 ≤ starCharge m n e s w)
    (c : Cell) :
    8 ≤ 16*(k T c : Int)+corner0 T c+corner1 T c+corner2 T c+corner3 T c := by
  have h := hstar (mask T c) (mask T (north c)) (mask T (east c)) (mask T (south c)) (mask T (west c))
    (mask_lt _ _) (mask_lt _ _) (mask_lt _ _) (mask_lt _ _) (mask_lt _ _) (physical_supported T hD c)
  simpa only [starCharge,cost_mask,corner0,corner1,corner2,corner3] using h

theorem physical_square (T : V → Bool)
    (hsquare : ∀ a b c d : Nat, a<16 → b<16 → c<16 → d<16 → squareCharge a b c d≤0)
    (c : Cell) :
    corner0 T c+corner1 T (north c)+corner2 T (ne c)+corner3 T (east c) ≤ 0 := by
  have h := hsquare (mask T c) (mask T (north c)) (mask T (ne c)) (mask T (east c))
    (mask_lt _ _) (mask_lt _ _) (mask_lt _ _) (mask_lt _ _)
  have he : east (north c)=ne c := by apply Prod.ext <;> simp [east,north,ne,moveCell]
  have hs : south (north c)=c := by apply Prod.ext <;> simp [south,north,moveCell]
  have hs2 : south (ne c)=east c := by apply Prod.ext <;> simp [south,ne,east,moveCell]
  have hw : west (ne c)=north c := by apply Prod.ext <;> simp [west,ne,north,moveCell]
  have hw2 : west (east c)=c := by apply Prod.ext <;> simp [west,east,moveCell]
  have hn : north (east c)=ne c := by apply Prod.ext <;> simp [north,east,ne,moveCell]
  simpa only [squareCharge,corner0,corner1,corner2,corner3,he,hs,hs2,hw,hw2,hn] using h

/-- Bounded charge transport: all shifted windows lie in the same one-cell
expansion. This is the exact O(n) boundary term, not periodic cancellation. -/
theorem sum_shift_bound (f : Cell → Int) (n : Nat) (dx dy : Int)
    (hx : -1≤dx ∧ dx≤1) (hy : -1≤dy ∧ dy≤1)
    (hf : ∀ c, -7≤f c ∧ f c≤8) :
    (∑ c ∈ window n, f c) ≤ (∑ c ∈ window n, f (moveCell c dx dy))+120*((n:Int)+1) := by
  let A := window n
  let B := window (n+1)
  let C := A.image (fun c => moveCell c dx dy)
  have hinj : Function.Injective (fun c : Cell => moveCell c dx dy) := by
    intro a b h
    apply Prod.ext
    · have h' := congrArg Prod.fst h
      dsimp [moveCell] at h'
      omega
    · have h' := congrArg Prod.snd h
      dsimp [moveCell] at h'
      omega
  have hAB : A ⊆ B := window_mono n
  have hCB : C ⊆ B := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    have h := (mem_window n a).mp ha
    apply (mem_window (n+1) _).mpr
    dsimp [moveCell]
    omega
  have hC : C.card=A.card := Finset.card_image_of_injective _ hinj
  have hA : A.card=(2*n+1)^2 := window_card n
  have hB : B.card=A.card+8*(n+1) := by
    simp only [B,window_card,hA]
    ring
  have hdiff : (B\C).card=8*(n+1) := by
    rw [Finset.card_sdiff_of_subset hCB,hC,hB]
    omega
  let g : Cell → Int := fun c => f c+7
  have h₁ : (∑ c ∈ A, g c) ≤ ∑ c ∈ B, g c := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hAB
    intro c _ _
    have h := (hf c).1
    dsimp [g]
    omega
  have h₂ : (∑ c ∈ B\C, g c) ≤ ∑ _c ∈ B\C, (15:Int) := by
    apply Finset.sum_le_sum
    intro c _
    have h := (hf c).2
    dsimp [g]
    omega
  have h₃ : (∑ c ∈ B\C, g c)+∑ c ∈ C, g c = ∑ c ∈ B, g c :=
    Finset.sum_sdiff hCB
  have hconst : (∑ _c ∈ B\C, (15:Int))=120*((n:Int)+1) := by
    simp [hdiff]
    ring
  rw [hconst] at h₂
  have h₄ : (∑ c ∈ C, g c) = ∑ c ∈ A, g (moveCell c dx dy) := by
    unfold C
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have h₅ : (∑ c ∈ A, g c) ≤ (∑ c ∈ A, g (moveCell c dx dy))+120*((n:Int)+1) := by omega
  simp only [g,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul] at h₅
  exact add_le_add_iff_right (7*(A.card:Int)) |>.mp (by simpa only [add_assoc,add_left_comm,add_comm,mul_comm] using h₅)

/-- Complete global cancellation, conditional only on the two explicit
finite coefficient checks. No restriction on periodicity or occupancy. -/
theorem finite_square_bound31 (T : V → Bool) (hD : dominates T)
    (hstar : ∀ m n e s w : Nat, m<16 → n<16 → e<16 → s<16 → w<16 →
      supported m n e s w → 8 ≤ starCharge m n e s w)
    (hsquare : ∀ a b c d : Nat, a<16 → b<16 → c<16 → d<16 → squareCharge a b c d≤0)
    (n : Nat) :
    8*((2*n+1)^2:Int) ≤ 16*(towerCount T (vertices n):Int)+360*((n:Int)+1) := by
  let A := window n
  have h₁ : (∑ _c ∈ A, (8:Int)) ≤ (∑ c ∈ A,
      (16*(k T c:Int)+corner0 T c+corner1 T c+corner2 T c+corner3 T c)) :=
    Finset.sum_le_sum (fun c _ => physical_star T hD hstar c)
  have h₂ : (∑ c ∈ A, (corner0 T c+corner1 T (north c)+corner2 T (ne c)+corner3 T (east c))) ≤
      ∑ _c ∈ A, (0:Int) := Finset.sum_le_sum (fun c _ => physical_square T hsquare c)
  have hN := sum_shift_bound (corner1 T) n 0 1 (by decide) (by decide) (fun c => f_bounds _ _ _ _)
  have hNE := sum_shift_bound (corner2 T) n 1 1 (by decide) (by decide) (fun c => f_bounds _ _ _ _)
  have hE := sum_shift_bound (corner3 T) n 1 0 (by decide) (by decide) (fun c => f_bounds _ _ _ _)
  change (∑ c ∈ A, corner1 T c) ≤ (∑ c ∈ A, corner1 T (north c))+_ at hN
  change (∑ c ∈ A, corner2 T c) ≤ (∑ c ∈ A, corner2 T (ne c))+_ at hNE
  change (∑ c ∈ A, corner3 T c) ≤ (∑ c ∈ A, corner3 T (east c))+_ at hE
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_zero] at h₁ h₂
  have hc : (A.card:Int)=((2*n+1)^2:Int) := by simp [A,window_card]
  have hcount : (∑ c ∈ A, (k T c:Int))=(towerCount T (vertices n):Int) := by
    rw [tower_sum_eq]
    exact (Nat.cast_sum _ _).symm
  rw [hc,hcount] at h₁
  omega

end TruncatedSquare.Proof.DensityThreeOne
#print axioms TruncatedSquare.Proof.DensityThreeOne.physical_supported
#print axioms TruncatedSquare.Proof.DensityThreeOne.physical_square
#print axioms TruncatedSquare.Proof.DensityThreeOne.sum_shift_bound
#print axioms TruncatedSquare.Proof.DensityThreeOne.finite_square_bound31
