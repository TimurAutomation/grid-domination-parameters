import MetricTransport
namespace TruncatedSquare.Proof.Metric
open TruncatedSquare.Geometry

def Drel (s : Port) (v : V) : Int :=
  let X := mag v.x
  let Y := mag v.y
  let H := horizontal v.x
  let J := vertical v.y
  if X=0 ∧ Y=0 then cost s v.a
  else if Y<X then 3*X+Y-2+cost s H+cost (opposite H) v.a
  else if X<Y then 3*Y+X-2+cost s J+cost (opposite J) v.a
  else 4*X-1+min (cost s H+cost (opposite J) v.a) (cost s J+cost (opposite H) v.a)

theorem mag_neg (x : Int) : mag (-x)=mag x := by unfold mag; split_ifs <;> omega
theorem cost_cw (s a : Port) : cost (cw s) (cw a)=cost s a := by
  cases s <;> cases a <;> rfl
theorem opp_cw (a : Port) : opposite (cw a)=cw (opposite a) := by cases a <;> rfl
theorem h_from_v (x : Int) : horizontal x=cw (vertical x) := by
  unfold horizontal vertical
  split_ifs <;> rfl
theorem v_from_h (x : Int) (h : x≠0) : vertical (-x)=cw (horizontal x) := by
  unfold vertical horizontal
  split_ifs <;> first | rfl | omega

theorem Drel_rot (s : Port) (v : V) : Drel (cw s) (rot v)=Drel s v := by
  rcases v with ⟨x,y,a⟩
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  by_cases h0 : mag x=0 ∧ mag y=0
  · have h0' : mag y=0 ∧ mag x=0 := ⟨h0.2,h0.1⟩
    simp [Drel,rot,mag_neg,h0,h0',cost_cw]
  · have h0' : ¬(mag y=0 ∧ mag x=0) := fun h => h0 ⟨h.2,h.1⟩
    by_cases hxy : mag y<mag x
    · have hnx : x≠0 := by intro h; subst x; simp [mag] at hxy; omega
      have hyx : ¬mag x<mag y := by omega
      simp only [Drel,rot,mag_neg,h0,h0',hxy,hyx,if_true,if_false,v_from_h x hnx,opp_cw,cost_cw]
    · by_cases hyx : mag x<mag y
      · simp only [Drel,rot,mag_neg,h0,h0',hxy,hyx,if_true,if_false,h_from_v,opp_cw,cost_cw]
      · have hnx : x≠0 := by intro h; subst x; simp [mag] at hxy hyx h0; omega
        have he : mag y=mag x := by omega
        simp only [Drel,rot,mag_neg,h0,h0',hxy,hyx,if_false,h_from_v,v_from_h x hnx,opp_cw,cost_cw]
        rw [he,min_comm]

theorem Drel_normalize (u v : V) :
    D (normalize u v)=Drel u.a (shift (-u.x) (-u.y) v) := by
  rcases u with ⟨x,y,s⟩
  let w := shift (-x) (-y) v
  cases s
  · rfl
  · change Drel .N (rot (rot (rot w)))=Drel .E w
    have h1 := Drel_rot .E w
    have h2 := Drel_rot .S (rot w)
    have h3 := Drel_rot .W (rot (rot w))
    exact h3.trans (h2.trans h1)
  · change Drel .N (rot (rot w))=Drel .S w
    exact (Drel_rot .W (rot w)).trans (Drel_rot .S w)
  · change Drel .N (rot w)=Drel .W w
    exact Drel_rot .W w

theorem distance_relative (u v : V) :
    (distance u v:Int)=Drel u.a ⟨v.x-u.x,v.y-u.y,v.a⟩ := by
  unfold distance
  rw [Int.toNat_of_nonneg (distance_nonnegative _),Drel_normalize]
  rcases u with ⟨x,y,a⟩
  rcases v with ⟨z,w,b⟩
  simp [shift,sub_eq_add_neg]

end TruncatedSquare.Proof.Metric
#print axioms TruncatedSquare.Proof.Metric.Drel_rot
#print axioms TruncatedSquare.Proof.Metric.distance_relative
