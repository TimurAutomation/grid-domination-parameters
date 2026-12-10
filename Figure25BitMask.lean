import Figure25Witness
namespace TruncatedSquare.Proof.Fig25
open TruncatedSquare.Geometry

def portIndex : Port → Nat
  | .N => 0 | .E => 1 | .S => 2 | .W => 3
def bitSelect (w bits : Nat) (v : V) : Bool :=
  bits.testBit ((v.y.toNat*w+v.x.toNat)*4+portIndex v.a)
def fastSelected (w h : Nat) (s : Int) (bits : Nat) (v : V) : Bool :=
  bitSelect w bits (reduce w h s v)

theorem fastSelected_eq (w h : Nat) (s : Int) (bits : Nat) (M : Finset V)
    (hw : 0<w) (hh : 0<h)
    (hc : ∀ i : Fin w, ∀ j : Fin h, ∀ a : Fin 4,
      bitSelect w bits ⟨i.val,j.val,portOf a⟩ = decide (⟨i.val,j.val,portOf a⟩ ∈ M)) :
    fastSelected w h s bits = selected w h s M := by
  funext v
  rcases v with ⟨x,y,a⟩
  let z := (x-((-y)/(h:Int))*s)%(w:Int)
  let t := (-y)%(h:Int)
  have hz0 : 0≤z := Int.emod_nonneg _ (by omega)
  have hzw : z<w := Int.emod_lt_of_pos _ (by omega)
  have ht0 : 0≤t := Int.emod_nonneg _ (by omega)
  have hth : t<h := Int.emod_lt_of_pos _ (by omega)
  let i : Fin w := ⟨z.toNat,by omega⟩
  let j : Fin h := ⟨t.toNat,by omega⟩
  have he : ∃ k : Fin 4, portOf k=a := by
    cases a
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨k,hk⟩ := he
  have hi : (i.val:Int)=z := by dsimp [i]; omega
  have hj : (j.val:Int)=t := by dsimp [j]; omega
  have ht := hc i j k
  rw [hi,hj,hk] at ht
  exact ht

def bits2 : Nat := 592781797426095718657
theorem mask_match2 : ∀ i : Fin 5, ∀ j : Fin 4, ∀ a : Fin 4,
    bitSelect 5 bits2 ⟨i.val,j.val,portOf a⟩ = decide (⟨i.val,j.val,portOf a⟩∈mask2) := by decide +kernel
theorem fast_eq2 : fastSelected 5 4 (-1) bits2=selected 5 4 (-1) mask2 :=
  fastSelected_eq _ _ _ _ _ (by decide) (by decide) mask_match2

def bits3 : Nat := 9016014679835152
theorem mask_match3 : ∀ i : Fin 14, ∀ j : Fin 1, ∀ a : Fin 4,
    bitSelect 14 bits3 ⟨i.val,j.val,portOf a⟩ = decide (⟨i.val,j.val,portOf a⟩∈mask3) := by decide +kernel
theorem fast_eq3 : fastSelected 14 1 (-4) bits3=selected 14 1 (-4) mask3 :=
  fastSelected_eq _ _ _ _ _ (by decide) (by decide) mask_match3

def bits4 : Nat := 861333111561694059188331200255218311693585694158881746549473816
theorem mask_match4 : ∀ i : Fin 18, ∀ j : Fin 3, ∀ a : Fin 4,
    bitSelect 18 bits4 ⟨i.val,j.val,portOf a⟩ = decide (⟨i.val,j.val,portOf a⟩∈mask4) := by decide +kernel
theorem fast_eq4 : fastSelected 18 3 (3) bits4=selected 18 3 (3) mask4 :=
  fastSelected_eq _ _ _ _ _ (by decide) (by decide) mask_match4
end TruncatedSquare.Proof.Fig25
#print axioms TruncatedSquare.Proof.Fig25.fast_eq2
#print axioms TruncatedSquare.Proof.Fig25.fast_eq3
#print axioms TruncatedSquare.Proof.Fig25.fast_eq4
