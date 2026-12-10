import DemandFeasible
import OptimalUnionTail
namespace IntegerDemand.Demand
open AddSubmonoid IntegerDemand.EventualAffine
open scoped BigOperators
variable {V : Type} [Fintype V]

theorem points_nonempty (R : V → V → Bool) (hR : ∀ u, R u u=true) (q : Nat) :
    ∃ w, (q,w)∈points R := by
  refine ⟨∑ _v : V, q,fun _ => q,?_,rfl⟩
  intro u
  exact le_trans (by simp [hR]) (Finset.single_le_sum (f:=fun v => if R u v then q else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))

noncomputable def gamma (R : V → V → Bool) (hR : ∀ u, R u u=true) (q : Nat) : Nat :=
  by classical exact Nat.find (points_nonempty R hR q)
theorem gamma_mem (R : V → V → Bool) (hR : ∀ u, R u u=true) (q : Nat) :
    (q,gamma R hR q)∈points R := by classical exact Nat.find_spec (points_nonempty R hR q)
theorem gamma_le (R : V → V → Bool) (hR : ∀ u, R u u=true) (q w : Nat)
    (h : (q,w)∈points R) : gamma R hR q≤w :=
  by classical exact Nat.find_min' (points_nonempty R hR q) h

theorem points_add (R : V → V → Bool) (x y : Pair)
    (hx : x∈points R) (hy : y∈points R) : x+y∈points R := by
  rw [←point_map] at hx hy ⊢
  exact add_mem hx hy

theorem period_multiples (R : V → V → Bool) (hR : ∀ u, R u u=true)
    (g : Pair) (hg : g∈points R) (hp : 0<g.1)
    (hmin : ∀ x∈points R, 0≤defect g x) (t : Nat) :
    gamma R hR (t*g.1)=t*g.2 := by
  have hm : t • g∈points R := by
    rw [←point_map] at hg ⊢
    exact nsmul_mem hg t
  have he : t • g=(t*g.1,t*g.2) := by
    apply Prod.ext <;> simp [nsmul_eq_mul]
  rw [he] at hm
  have hl := gamma_le R hR _ _ hm
  have hh := hmin _ (gamma_mem R hR (t*g.1))
  have hi : g.1*(t*g.2) ≤ g.1*gamma R hR (t*g.1) := by
    unfold defect at hh
    simp only [Prod.fst,Prod.snd,Nat.cast_mul] at hh
    exact_mod_cast (show (g.1:Int)*((t:Int)*g.2) ≤ (g.1:Int)*(gamma R hR (t*g.1):Int) by nlinarith only [hh])
  exact le_antisymm hl ((Nat.le_of_mul_le_mul_left hi hp))

theorem chosen_period (R : V → V → Bool) (hR : ∀ u, R u u=true)
    (g : Pair) (hg : g∈points R) (hp : 0<g.1)
    (hmin : ∀ x∈points R, 0≤defect g x) :
    ∃ N : Nat, ∀ q≥N, gamma R hR (q+g.1)=gamma R hR q+g.2 := by
  classical
  obtain ⟨G,hG⟩ := point_generators R
  let G' := insert g G
  have he : (↑(closure (↑G' : Set Pair)) : Set Pair)=points R := by
    apply le_antisymm
    · change ∀ x, x∈closure (↑G' : Set Pair) → x∈points R
      intro x hx
      rw [←hG]
      apply (closure_le.mpr ?_) hx
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · rw [hG]; exact hg
      · exact subset_closure hu
    · intro x hx
      rw [←hG] at hx
      exact closure_mono (by intro u hu; exact Finset.mem_insert_of_mem hu) hx
  have hlin : ∀ x : Pair, linearPoint 0 (↑G' : Set Pair) x ↔ x∈points R := by
    intro x
    unfold linearPoint
    simp only [zero_add]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [←he]; exact hu
    · intro hx
      exact ⟨x,by change x∈(↑(closure (↑G' : Set Pair)) : Set Pair); rw [he]; exact hx,rfl⟩
  have hray : g∈(↑G' : Set Pair) := Finset.mem_insert_self _ _
  have hnon : ∀ u∈(↑G' : Set Pair), 0≤defect g u := by
    intro u hu
    apply hmin
    rw [←he]
    exact subset_closure hu
  have htail : ∀ r : Nat, r<g.1 → ∃ c : Int, ∃ N : Nat, ∀ n≥N, n%g.1=r →
      defect g (n,gamma R hR n)=c := by
    intro r hr
    rcases linear_affine_tail 0 (↑G' : Set Pair) g hray hp hnon r with hn|⟨c,N,hN⟩
    · exact False.elim (hn ⟨(r,gamma R hR r),(hlin _).mpr (gamma_mem R hR r),Nat.mod_eq_of_lt hr⟩)
    · refine ⟨c,N,?_⟩
      intro n hn hr'
      obtain ⟨⟨w,hw,hc⟩,hb⟩ := hN n hn hr'
      have hl := gamma_le R hR n w ((hlin _).mp hw)
      have hd := hb _ ((hlin _).mpr (gamma_mem R hR n))
      unfold defect at hc hd ⊢
      simp only [Prod.fst,Prod.snd] at hc hd ⊢
      have hh : (gamma R hR n:Int) ≤ (w:Int) := by exact_mod_cast hl
      have hm := mul_le_mul_of_nonneg_left hh (show 0≤(g.1:Int) by positivity)
      omega
  choose c N hN using htail
  let N' : Nat → Nat := fun r => if h : r<g.1 then N r h else 0
  refine ⟨(Finset.range g.1).sup N',?_⟩
  intro q hq
  let r := q%g.1
  have hr : r<g.1 := Nat.mod_lt _ hp
  have hbound := Finset.le_sup (f:=N') (Finset.mem_range.mpr hr)
  have hbound' : N r hr≤q := by
    have hh : N' r=N r hr := by simp [N',hr]
    omega
  have hm : (q+g.1)%g.1=r := by simp [r,Nat.add_mod]
  have h1 := hN r hr q hbound' rfl
  have h2 := hN r hr (q+g.1) (by omega) hm
  unfold defect at h1 h2
  simp only [Prod.fst,Prod.snd,Nat.cast_add] at h1 h2
  have hh : (g.1:Int)*(gamma R hR (q+g.1):Int) =
      (g.1:Int)*((gamma R hR q:Int)+(g.2:Int)) := by nlinarith only [h1,h2]
  have hc := mul_left_cancel₀ (show (g.1:Int)≠0 by exact_mod_cast (Nat.ne_of_gt hp)) hh
  exact_mod_cast hc

theorem graph_period (R : V → V → Bool) (hR : ∀ u, R u u=true) :
    ∃ g : Pair, g∈points R ∧ 0<g.1 ∧
      (∀ x∈points R, 0≤defect g x) ∧
      (∀ t, gamma R hR (t*g.1)=t*g.2) ∧
      ∃ N, ∀ q≥N, gamma R hR (q+g.1)=gamma R hR q+g.2 := by
  obtain ⟨G,hG⟩ := point_generators R
  have hex : ∃ g∈G, 0<g.1 := by
    by_contra hn
    obtain ⟨w,hw⟩ := points_nonempty R hR 1
    rw [←hG] at hw
    have hz := no_positive_length G hn (1,w) hw
    omega
  obtain ⟨g,hg,hp,hmin⟩ := minimum_slope G hex
  have hmem : g∈points R := by rw [←hG]; exact subset_closure hg
  have hn : ∀ x∈points R, 0≤defect g x := by
    intro x hx
    rw [←hG] at hx
    exact closure_defect_nonnegative _ _ hmin x hx
  exact ⟨g,hmem,hp,hn,period_multiples R hR g hmem hp hn,chosen_period R hR g hmem hp hn⟩
end IntegerDemand.Demand
#print axioms IntegerDemand.Demand.period_multiples
#print axioms IntegerDemand.Demand.chosen_period
#print axioms IntegerDemand.Demand.graph_period
