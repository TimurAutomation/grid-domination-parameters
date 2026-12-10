import OptimalFiniteLinear
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace IntegerDemand.EventualAffine

def TailEmpty (S : Set Pair) (p r N : Nat) : Prop :=
  ∀ n≥N, n%p=r → ∀ w : Nat, (n,w)∉S
def TailAffine (S : Set Pair) (p r N : Nat) (a b : ℚ) : Prop :=
  ∀ n≥N, n%p=r →
    (∃ w : Nat, (n,w)∈S ∧ (w:ℚ)=a*(n:ℚ)+b) ∧
    ∀ w : Nat, (n,w)∈S → a*(n:ℚ)+b≤(w:ℚ)
def PeriodicMinimum (S : Set Pair) : Prop :=
  ∃ p : Nat, 0<p ∧ ∀ r : Nat, ∃ N : Nat,
    TailEmpty S p r N ∨ ∃ a b : ℚ, TailAffine S p r N a b

theorem affine_line (g : Pair) (hg : 0<g.1) (c : Int) (n w : Nat)
    (h : defect g (n,w)=c) :
    (w:ℚ)=slope g*(n:ℚ)+(c:ℚ)/(g.1:ℚ) := by
  have hp : (g.1:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have he : (g.1:ℚ)*(w:ℚ)-(g.2:ℚ)*(n:ℚ)=(c:ℚ) := by
    unfold defect at h
    exact_mod_cast h
  unfold slope
  field_simp
  nlinarith [he]

theorem affine_bound (g : Pair) (hg : 0<g.1) (c : Int) (n w : Nat)
    (h : c≤defect g (n,w)) :
    slope g*(n:ℚ)+(c:ℚ)/(g.1:ℚ)≤(w:ℚ) := by
  have hp : (0:ℚ)<(g.1:ℚ) := by exact_mod_cast hg
  have he : (c:ℚ)≤(g.1:ℚ)*(w:ℚ)-(g.2:ℚ)*(n:ℚ) := by
    unfold defect at h
    exact_mod_cast h
  unfold slope
  rw [div_mul_eq_mul_div,←add_div]
  exact (div_le_iff₀ hp).mpr (by nlinarith [he])

theorem linear_periodic_minimum (base : Pair) (G : Finset Pair) :
    PeriodicMinimum {x | linearPoint base (↑G : Set Pair) x} := by
  rcases finite_linear_tail base G with h|⟨g,hg,hp,ht⟩
  · refine ⟨1,by decide,fun r => ⟨base.1+1,Or.inl ?_⟩⟩
    intro n hn _ w hw
    have hh := h (n,w) hw
    change n=base.1 at hh
    omega
  · refine ⟨g.1,hp,?_⟩
    intro r
    rcases ht r with hn|⟨c,N,hN⟩
    · exact ⟨0,Or.inl (fun n _ hr w hw => hn ⟨(n,w),hw,hr⟩)⟩
    · refine ⟨N,Or.inr ⟨slope g,(c:ℚ)/(g.1:ℚ),?_⟩⟩
      intro n hn hr
      obtain ⟨⟨w,hw,he⟩,hb⟩ := hN n hn hr
      exact ⟨⟨w,hw,affine_line g hp c n w he⟩,fun w hw => affine_bound g hp c n w (hb w hw)⟩

/-- Two affine laws on natural lengths have a fixed eventual ordering. -/
theorem affine_eventual_order (a b c d : ℚ) :
    ∃ N : Nat, (∀ n≥N, a*(n:ℚ)+b≤c*(n:ℚ)+d) ∨
      (∀ n≥N, c*(n:ℚ)+d≤a*(n:ℚ)+b) := by
  rcases lt_trichotomy a c with h|h|h
  · have hp : 0<c-a := sub_pos.mpr h
    obtain ⟨N,hN⟩ := exists_nat_gt ((b-d)/(c-a))
    refine ⟨N,Or.inl ?_⟩
    intro n hn
    have hnn : (N:ℚ)≤(n:ℚ) := by exact_mod_cast hn
    have hh := (div_lt_iff₀ hp).mp hN
    have hm := mul_le_mul_of_nonneg_right hnn (le_of_lt hp)
    nlinarith
  · subst c
    rcases le_total b d with h|h
    · exact ⟨0,Or.inl (fun n _ => by linarith)⟩
    · exact ⟨0,Or.inr (fun n _ => by linarith)⟩
  · have hp : 0<a-c := sub_pos.mpr h
    obtain ⟨N,hN⟩ := exists_nat_gt ((d-b)/(a-c))
    refine ⟨N,Or.inr ?_⟩
    intro n hn
    have hnn : (N:ℚ)≤(n:ℚ) := by exact_mod_cast hn
    have hh := (div_lt_iff₀ hp).mp hN
    have hm := mul_le_mul_of_nonneg_right hnn (le_of_lt hp)
    nlinarith

theorem refine_empty (S : Set Pair) (p q r N : Nat) (hdiv : p∣q)
    (h : TailEmpty S p (r%p) N) : TailEmpty S q r N := by
  intro n hn hr
  apply h n hn
  rw [←Nat.mod_mod_of_dvd n hdiv,hr]

theorem refine_affine (S : Set Pair) (p q r N : Nat) (hdiv : p∣q)
    (a b : ℚ) (h : TailAffine S p (r%p) N a b) : TailAffine S q r N a b := by
  intro n hn hr
  apply h n hn
  rw [←Nat.mod_mod_of_dvd n hdiv,hr]

theorem periodic_union (S T : Set Pair) (hs : PeriodicMinimum S) (ht : PeriodicMinimum T) :
    PeriodicMinimum (S∪T) := by
  obtain ⟨p,hp,hS⟩ := hs
  obtain ⟨q,hq,hT⟩ := ht
  refine ⟨p*q,Nat.mul_pos hp hq,?_⟩
  intro r
  obtain ⟨N,hN⟩ := hS (r%p)
  obtain ⟨M,hM⟩ := hT (r%q)
  have hd : p∣p*q := dvd_mul_right p q
  have he : q∣p*q := dvd_mul_left q p
  rcases hN with hN|⟨a,b,hN⟩ <;> rcases hM with hM|⟨c,d,hM⟩
  · have h1 := refine_empty S p (p*q) r N hd hN
    have h2 := refine_empty T q (p*q) r M he hM
    refine ⟨max N M,Or.inl ?_⟩
    intro n hn hr w hw
    exact hw.elim (h1 n (by omega) hr w) (h2 n (by omega) hr w)
  · have h1 := refine_empty S p (p*q) r N hd hN
    have h2 := refine_affine T q (p*q) r M he c d hM
    refine ⟨max N M,Or.inr ⟨c,d,?_⟩⟩
    intro n hn hr
    obtain ⟨⟨w,hw,hw'⟩,hb⟩ := h2 n (by omega) hr
    exact ⟨⟨w,Or.inr hw,hw'⟩,fun w hw => hw.elim (fun h => False.elim (h1 n (by omega) hr w h)) (hb w)⟩
  · have h1 := refine_affine S p (p*q) r N hd a b hN
    have h2 := refine_empty T q (p*q) r M he hM
    refine ⟨max N M,Or.inr ⟨a,b,?_⟩⟩
    intro n hn hr
    obtain ⟨⟨w,hw,hw'⟩,hb⟩ := h1 n (by omega) hr
    exact ⟨⟨w,Or.inl hw,hw'⟩,fun w hw => hw.elim (hb w) (fun h => False.elim (h2 n (by omega) hr w h))⟩
  · have h1 := refine_affine S p (p*q) r N hd a b hN
    have h2 := refine_affine T q (p*q) r M he c d hM
    obtain ⟨K,hK⟩ := affine_eventual_order a b c d
    rcases hK with hK|hK
    · refine ⟨max (max N M) K,Or.inr ⟨a,b,?_⟩⟩
      intro n hn hr
      obtain ⟨⟨w,hw,hw'⟩,hb⟩ := h1 n (by omega) hr
      have hh := (h2 n (by omega) hr).2
      exact ⟨⟨w,Or.inl hw,hw'⟩,fun w hw => hw.elim (hb w) (fun h => (hK n (by omega)).trans (hh w h))⟩
    · refine ⟨max (max N M) K,Or.inr ⟨c,d,?_⟩⟩
      intro n hn hr
      obtain ⟨⟨w,hw,hw'⟩,hb⟩ := h2 n (by omega) hr
      have hh := (h1 n (by omega) hr).2
      exact ⟨⟨w,Or.inr hw,hw'⟩,fun w hw => hw.elim (fun h => (hK n (by omega)).trans (hh w h)) (hb w)⟩

theorem periodic_finite_union (S : Finset (Set Pair))
    (h : ∀ s∈S, PeriodicMinimum s) :
    PeriodicMinimum {x | ∃ s∈S, x∈s} := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,fun r => ⟨0,Or.inl (by simp [TailEmpty])⟩⟩
  | @insert s S hs ih =>
    have h1 := h s (Finset.mem_insert_self _ _)
    have h2 := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    have he : {x | ∃ t∈insert s S, x∈t} = s∪{x | ∃ t∈S,x∈t} := by ext x; simp
    rw [he]
    exact periodic_union _ _ h1 h2

end IntegerDemand.EventualAffine
#print axioms IntegerDemand.EventualAffine.periodic_finite_union
#print axioms IntegerDemand.EventualAffine.linear_periodic_minimum
