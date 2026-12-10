import OptimalPotential
import Mathlib.Algebra.Group.Submonoid.Basic
namespace IntegerDemand.EventualAffine
open AddSubmonoid
abbrev Pair := Nat × Nat

def linearPoint (base : Pair) (G : Set Pair) (x : Pair) : Prop :=
  ∃ u : Pair, u ∈ closure G ∧ x=base+u

def defect (g x : Pair) : Int := (g.1:Int)*x.2-(g.2:Int)*x.1

theorem defect_add (g x y : Pair) : defect g (x+y)=defect g x+defect g y := by
  rcases g with ⟨a,b⟩
  rcases x with ⟨c,d⟩
  rcases y with ⟨e,f⟩
  simp [defect,Prod.add_def,Nat.cast_add]
  ring

theorem closure_defect_nonnegative (G : Set Pair) (g : Pair)
    (hG : ∀ u ∈ G, 0≤defect g u) (u : Pair) (hu : u∈closure G) :
    0≤defect g u := by
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx => exact hG x hx
  | zero => simp [defect]
  | add a b _ _ ha hb => rw [defect_add]; omega

theorem linear_defect_lower (base : Pair) (G : Set Pair) (g : Pair)
    (hG : ∀ u ∈ G, 0≤defect g u) (x : Pair) (hx : linearPoint base G x) :
    defect g base ≤ defect g x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [defect_add]
  have h := closure_defect_nonnegative G g hG u hu
  omega

theorem period_extend (base : Pair) (G : Set Pair) (g x : Pair)
    (hg : g∈G) (hx : linearPoint base G x) (t : Nat) :
    linearPoint base G (x+t • g) ∧ defect g (x+t • g)=defect g x := by
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    rw [succ_nsmul,←add_assoc]
    constructor
    · obtain ⟨u,hu,he⟩ := ih.1
      refine ⟨u+g,add_mem hu (subset_closure hg),?_⟩
      rw [he,add_assoc]
    · rw [defect_add,ih.2]
      simp [defect, mul_comm]

/-- Every length at least a witness and in its residue class is obtained by
adding a nonnegative multiple of the chosen minimum-slope period. -/
theorem period_length (x g : Pair) (n : Nat) (hn : x.1≤n)
    (hm : n%g.1=x.1%g.1) :
    ∃ t : Nat, (x+t • g).1=n := by
  have hd : x.1/g.1≤n/g.1 := Nat.div_le_div_right hn
  let t := n/g.1-x.1/g.1
  have hsum : g.1*(x.1/g.1)+g.1*t=g.1*(n/g.1) := by
    rw [←Nat.mul_add]
    congr 1
    dsimp [t]
    omega
  have h1 := Nat.div_add_mod n g.1
  have h2 := Nat.div_add_mod x.1 g.1
  have hh : x.1+g.1*t=n := by omega
  refine ⟨t,?_⟩
  change x.1+(t • g.1)=n
  simpa [nsmul_eq_mul,Nat.mul_comm] using hh

/-- Single-component eventual affine minimum without a residue shortest-path
solver. The least nonnegative reduced defect on each nonempty residue is
attained once, and a zero-defect generator fills the entire tail. -/
theorem linear_affine_tail (base : Pair) (G : Set Pair) (g : Pair)
    (hg : g∈G) (hgpos : 0<g.1) (hG : ∀ u ∈ G, 0≤defect g u) (r : Nat) :
    (¬ ∃ x, linearPoint base G x ∧ x.1%g.1=r) ∨
    ∃ c : Int, ∃ N : Nat, ∀ n≥N, n%g.1=r →
      (∃ w : Nat, linearPoint base G (n,w) ∧ defect g (n,w)=c) ∧
      ∀ w : Nat, linearPoint base G (n,w) → c≤defect g (n,w) := by
  classical
  by_cases he : ∃ x, linearPoint base G x ∧ x.1%g.1=r
  · right
    let B := defect g base
    let P (k : Nat) := ∃ x, linearPoint base G x ∧ x.1%g.1=r ∧ defect g x=B+(k:Int)
    have ex : ∃ k, P k := by
      obtain ⟨x,hx,hr⟩ := he
      have hh := linear_defect_lower base G g hG x hx
      exact ⟨(defect g x-B).toNat,x,hx,hr,by change B≤defect g x at hh; omega⟩
    let k := Nat.find ex
    obtain ⟨x,hx,hr,hc⟩ := Nat.find_spec ex
    refine ⟨B+(k:Int),x.1,?_⟩
    intro n hn hnr
    constructor
    · obtain ⟨t,ht⟩ := period_length x g n hn (hnr.trans hr.symm)
      have hh := period_extend base G g x hg hx t
      let z := x+t • g
      have hz : z=(n,z.2) := Prod.ext ht rfl
      refine ⟨z.2,?_ ,?_⟩
      · rw [←hz]; exact hh.1
      · rw [←hz]; exact hh.2.trans hc
    · intro w hw
      have hh := linear_defect_lower base G g hG (n,w) hw
      change B≤defect g (n,w) at hh
      have hp : P (defect g (n,w)-B).toNat := ⟨(n,w),hw,hnr,by omega⟩
      have hk := Nat.find_min' ex hp
      change k≤(defect g (n,w)-B).toNat at hk
      omega
  · exact Or.inl he

end IntegerDemand.EventualAffine
#print axioms IntegerDemand.EventualAffine.linear_affine_tail
