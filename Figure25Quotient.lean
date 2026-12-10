import Figure25
import Mathlib.Data.Fintype.Prod
namespace TruncatedSquare.Proof.Fig25
open TruncatedSquare.Geometry
open scoped BigOperators

theorem index_portOf (a : Fin 4) : portIndex (portOf a)=a.val := by
  have ha : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 := by omega
  rcases ha with h|h|h|h <;> simp [portOf,portIndex,h]
def rep {w h : Nat} (p : Fin w × Fin h × Fin 4) : V :=
  ⟨p.1.val,p.2.1.val,portOf p.2.2⟩
theorem rep_inj (w h : Nat) : Function.Injective (@rep w h) := by
  rintro ⟨i,j,a⟩ ⟨i',j',a'⟩ he
  have hx := congrArg V.x he
  have hy := congrArg V.y he
  have ha := congrArg (fun v => portIndex v.a) he
  simp [rep,index_portOf] at hx hy ha
  have hi : i=i' := Fin.ext hx
  have hj : j=j' := Fin.ext hy
  have hk : a=a' := Fin.ext ha
  simp [hi,hj,hk]
def reps (w h : Nat) : Finset V := (Finset.univ : Finset (Fin w × Fin h × Fin 4)).image rep
theorem reps_card (w h : Nat) : (reps w h).card=4*w*h := by
  unfold reps
  rw [Finset.card_image_of_injective _ (rep_inj w h)]
  simp [Fintype.card_prod,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem reduce_rep (w h : Nat) (s : Int) (p : Fin w × Fin h × Fin 4) :
    reduce w h s ⟨(rep p).x,-(rep p).y,(rep p).a⟩=rep p := by
  rcases p with ⟨i,j,a⟩
  have hi0 : (0:Int)≤i.val := by omega
  have hi1 : (i.val:Int)<w := by exact_mod_cast i.isLt
  have hj0 : (0:Int)≤j.val := by omega
  have hj1 : (j.val:Int)<h := by exact_mod_cast j.isLt
  simp [reduce,rep,Int.ediv_eq_zero_of_lt hj0 hj1,Int.emod_eq_of_lt hi0 hi1,Int.emod_eq_of_lt hj0 hj1]

theorem reduced_rep (w h : Nat) (s : Int) (v : V) (hw : 0<w) (hh : 0<h) :
    reduce w h s v∈reps w h := by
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
  apply Finset.mem_image.mpr
  refine ⟨(i,j,k),Finset.mem_univ _,?_⟩
  change V.mk (i.val:Int) (j.val:Int) (portOf k)=V.mk z t a
  rw [hk]
  have hi : (i.val:Int)=z := by dsimp [i]; omega
  have hj : (j.val:Int)=t := by dsimp [j]; omega
  rw [hi,hj]

def quotientCount (w h : Nat) (s : Int) (M : Finset V) : Nat :=
  ((reps w h).filter (fun v => selected w h s M ⟨v.x,-v.y,v.a⟩=true)).card
theorem quotient_exact (w h : Nat) (s : Int) (M : Finset V) (hm : M⊆reps w h) :
    quotientCount w h s M=M.card := by
  unfold quotientCount
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨hv,ht⟩ := Finset.mem_filter.mp hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    simpa [selected,reduce_rep] using ht
  · intro hv
    have hu := hm hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨hu,by simpa [selected,reduce_rep] using hv⟩

theorem horizontal_period (w h : Nat) (s : Int) (M : Finset V)
    (hw : 0<w) (hh : 0<h) (v : V) :
    selected w h s M (shift w 0 v)=selected w h s M v := by
  unfold selected
  have hred := reduce_shift (w:Int) (h:Int) s (w:Int) 0 (by omega) (by omega) v
  simpa [shift] using congrArg (fun z => decide (z∈M)) hred

theorem skew_period (w h : Nat) (s : Int) (M : Finset V)
    (hw : 0<w) (hh : 0<h) (v : V) :
    selected w h s M (shift s (-(h:Int)) v)=selected w h s M v := by
  unfold selected
  have hred := reduce_shift (w:Int) (h:Int) s s (-(h:Int)) (by omega) (by omega) v
  have hd : (h:Int)/(h:Int)=1 := Int.ediv_self (by omega)
  simpa [shift,hd] using congrArg (fun z => decide (z∈M)) hred

def periodicCertificate (w h : Nat) (s : Int) (M : Finset V) (r k : Nat) : Prop :=
  (∀ u, r≤reception (selected w h s M) u) ∧
  (∀ u, selected w h s M (shift w 0 u)=selected w h s M u) ∧
  (∀ u, selected w h s M (shift s (-(h:Int)) u)=selected w h s M u) ∧
  (reps w h).card=4*w*h ∧ quotientCount w h s M=k

theorem periodic_cert (w h : Nat) (s : Int) (M : Finset V) (r k : Nat)
    (hw : 0<w) (hh : 0<h) (hm : M⊆reps w h)
    (hc : (∀ u,r≤reception (selected w h s M) u) ∧ M.card=k) :
    periodicCertificate w h s M r k :=
  ⟨hc.1,horizontal_period w h s M hw hh,skew_period w h s M hw hh,reps_card w h,
    (quotient_exact w h s M hm).trans hc.2⟩

theorem P5_42_exact : periodicCertificate 5 4 (-1) mask2 2 9 :=
  periodic_cert _ _ _ _ _ _ (by decide) (by decide) (by decide +kernel) periodicFourTwo
theorem P5_43_exact : periodicCertificate 14 1 (-4) mask3 3 8 :=
  periodic_cert _ _ _ _ _ _ (by decide) (by decide) (by decide +kernel) periodicFourThree
theorem P5_44_exact : periodicCertificate 18 3 3 mask4 4 36 :=
  periodic_cert _ _ _ _ _ _ (by decide) (by decide) (by decide +kernel) periodicFourFour
end TruncatedSquare.Proof.Fig25
#print axioms TruncatedSquare.Proof.Fig25.P5_42_exact
#print axioms TruncatedSquare.Proof.Fig25.P5_43_exact
#print axioms TruncatedSquare.Proof.Fig25.P5_44_exact
