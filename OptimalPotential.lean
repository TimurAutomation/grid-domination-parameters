import OptimalCounter
import Mathlib.Data.Nat.Find
namespace IntegerDemand.EventualAffine
variable {V E : Type*}

theorem walk_append {src dst : E → V} {s t u : V} {es fs : List E}
    (h : Walk src dst s t es) (hf : Walk src dst t u fs) :
    Walk src dst s u (es++fs) := by
  induction h with
  | nil => exact hf
  | cons e h ih => exact Walk.cons e (ih hf)

theorem cost_append (w : E → Int) (es fs : List E) :
    cost w (es++fs)=cost w es+cost w fs := by
  induction es with
  | nil => simp [cost]
  | cons e es ih => simp [cost,ih,add_assoc]

/-- Every nonempty lower-bounded integer cost set of walks attains a
minimum. This avoids finite graph enumeration or a new shortest-path solver. -/
theorem least_cost (src dst : E → V) (w : E → Int) (s t : V) (B : Int)
    (hreach : ∃ es, Walk src dst s t es)
    (hbound : ∀ es, Walk src dst s t es → B≤cost w es) :
    ∃ k : Int, (∃ es, Walk src dst s t es ∧ cost w es=k) ∧
      ∀ es, Walk src dst s t es → k≤cost w es := by
  classical
  let P (n : Nat) := ∃ es, Walk src dst s t es ∧ cost w es=B+(n:Int)
  have ex : ∃ n, P n := by
    obtain ⟨es,h⟩ := hreach
    refine ⟨(cost w es-B).toNat,es,h,?_⟩
    have hh := hbound es h
    omega
  let m := Nat.find ex
  have hm : P m := Nat.find_spec ex
  refine ⟨B+(m:Int),hm,?_⟩
  intro es h
  have hh := hbound es h
  have hp : P (cost w es-B).toNat := ⟨es,h,by omega⟩
  have hmle : m≤(cost w es-B).toNat := Nat.find_min' ex hp
  omega

/-- A source-reachable graph whose path costs to each vertex are
bounded below has a nonnegative reduced-cost potential. -/
theorem potential_exists (src dst : E → V) (w : E → Int) (s : V)
    (hreach : ∀ v, ∃ es, Walk src dst s v es)
    (hbound : ∀ v, ∃ B : Int, ∀ es, Walk src dst s v es → B≤cost w es) :
    ∃ p : V → Int, ∀ e, 0≤w e+p (src e)-p (dst e) := by
  classical
  have hmin (v : V) : ∃ k : Int, (∃ es, Walk src dst s v es ∧ cost w es=k) ∧
      ∀ es, Walk src dst s v es → k≤cost w es := by
    obtain ⟨B,hB⟩ := hbound v
    exact least_cost src dst w s v B (hreach v) hB
  let p : V → Int := fun v => Classical.choose (hmin v)
  have hp (v : V) : (∃ es, Walk src dst s v es ∧ cost w es=p v) ∧
      ∀ es, Walk src dst s v es → p v≤cost w es := Classical.choose_spec (hmin v)
  refine ⟨p,?_⟩
  intro e
  obtain ⟨es,hes,hc⟩ := (hp (src e)).1
  have he : Walk src dst (src e) (dst e) [e] := Walk.cons e (Walk.nil (dst e))
  have h := (hp (dst e)).2 (es++[e]) (walk_append hes he)
  rw [cost_append,hc] at h
  simp [cost] at h
  omega

/-- Trimming to reachable/coaccessible states supplies bounded prefix
costs from a single lower bound on accepting words. In the optimal
language proof this accepting lower bound follows from the eventual
affine minimum law and finite short exceptions. -/
theorem trimmed_potential (src dst : E → V) (w : E → Int) (s : V) (A : V → Prop)
    (hreach : ∀ v, ∃ es, Walk src dst s v es)
    (hfinish : ∀ v, ∃ t, A t ∧ ∃ fs, Walk src dst v t fs)
    (hbound : ∃ B : Int, ∀ t, A t → ∀ es, Walk src dst s t es → B≤cost w es) :
    ∃ p : V → Int, ∀ e, 0≤w e+p (src e)-p (dst e) := by
  obtain ⟨B,hB⟩ := hbound
  apply potential_exists src dst w s hreach
  intro v
  obtain ⟨t,ht,fs,hfs⟩ := hfinish v
  refine ⟨B-cost w fs,?_⟩
  intro es hes
  have h := hB t ht (es++fs) (walk_append hes hfs)
  rw [cost_append] at h
  omega

theorem affine_reduced_potential (src dst : E → V) (w : E → Int) (s : V)
    (A : V → Prop) (a b : Int)
    (hreach : ∀ v, ∃ es, Walk src dst s v es)
    (hfinish : ∀ v, ∃ t, A t ∧ ∃ fs, Walk src dst v t fs)
    (hbound : ∃ B : Int, ∀ t, A t → ∀ es, Walk src dst s t es →
      B≤cost (fun e => b*w e-a) es) :
    ∃ p : V → Int, ∀ e, 0≤reduced src dst w a b p e := by
  obtain ⟨p,hp⟩ := trimmed_potential src dst (fun e => b*w e-a) s A hreach hfinish hbound
  exact ⟨p,hp⟩

end IntegerDemand.EventualAffine
#print axioms IntegerDemand.EventualAffine.least_cost
#print axioms IntegerDemand.EventualAffine.trimmed_potential
#print axioms IntegerDemand.EventualAffine.affine_reduced_potential
