import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace IntegerDemand.EventualAffine
variable {V E : Type*}

/-- Labeled walks preserve edge identities, including parallel edges. -/
inductive Walk (src dst : E → V) : V → V → List E → Prop
  | nil (v : V) : Walk src dst v v []
  | cons (e : E) {v : V} {es : List E} :
      Walk src dst (dst e) v es → Walk src dst (src e) v (e::es)

def cost (w : E → Int) : List E → Int
  | [] => 0
  | e::es => w e + cost w es

/-- b*w-a is the integer reduced cost for slope a/b; the vertex
potential is used to make edge costs nonnegative. -/
def reduced (src dst : E → V) (w : E → Int) (a b : Int) (p : V → Int) (e : E) : Int :=
  b*w e-a+p (src e)-p (dst e)

theorem telescoping (src dst : E → V) (w : E → Int) (a b : Int) (p : V → Int)
    {s t : V} {es : List E} (h : Walk src dst s t es) :
    cost (reduced src dst w a b p) es =
      b*cost w es-a*(es.length:Int)+p s-p t := by
  induction h with
  | nil v => simp [cost]
  | cons e h ih =>
    simp only [cost,reduced,List.length_cons,Nat.cast_succ] at *
    rw [ih]
    ring

theorem cost_nonneg (w : E → Int) (hw : ∀ e, 0≤w e) (es : List E) : 0≤cost w es := by
  induction es with
  | nil => simp [cost]
  | cons e es ih => simp only [cost]; exact add_nonneg (hw e) ih

/-- The budget monitor reads the original edge word, not an unlabeled
path or a length/weight pair. Prefixes above the budget are rejected. -/
def counterRun (r : E → Int) (B c : Int) : List E → Option Int
  | [] => if c≤B then some c else none
  | e::es => if c≤B then counterRun r B (c+r e) es else none

theorem counter_exact (r : E → Int) (hr : ∀ e, 0≤r e) (B c z : Int) (es : List E) :
    counterRun r B c es=some z ↔ z=c+cost r es ∧ z≤B := by
  induction es generalizing c with
  | nil =>
    by_cases h : c≤B <;> simp [counterRun,cost,h] <;> omega
  | cons e es ih =>
    have hsum := cost_nonneg r hr es
    have he := hr e
    by_cases h : c≤B
    · simp only [counterRun,if_pos h,ih,cost]
      omega
    · simp [counterRun,h,cost]
      omega

/-- The monitor accepts exactly the words on the affine optimal-cost
line, with the original start/end potential correction. A nonnegative
reduced-cost potential is a hypothesis; its existence and the eventual
affine law must be established separately. -/
theorem affine_counter_equiv (src dst : E → V) (w : E → Int) (a b c : Int)
    (p : V → Int) (hr : ∀ e, 0≤reduced src dst w a b p e)
    {s t : V} {es : List E} (h : Walk src dst s t es) :
    counterRun (reduced src dst w a b p) (c+p s-p t) 0 es=some (c+p s-p t) ↔
      b*cost w es=a*(es.length:Int)+c := by
  rw [counter_exact _ hr]
  have ht := telescoping src dst w a b p h
  omega

end IntegerDemand.EventualAffine
#print axioms IntegerDemand.EventualAffine.telescoping
#print axioms IntegerDemand.EventualAffine.counter_exact
#print axioms IntegerDemand.EventualAffine.affine_counter_equiv
