import RadiusUpperE
import RadiusUpperNWide
import RadiusUpperNEqual
namespace TruncatedSquare.Proof.Radius
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric TruncatedSquare.Proof.Rect

def central (m n : Nat) : V :=
  ⟨(n:Int)/2,(m:Int)/2,
    if ((m:Int)+1)/2<((n:Int)+1)/2 ∧ (n:Int)%2=1 then .E else .N⟩

theorem central_inside (m n : Nat) (hm : 0<m) (hmn : m≤n) :
    central m n∈rectangle m n := by
  rw [rectangle_inside]
  unfold central
  split_ifs <;> simp [Inside] <;> omega

theorem radius_upper (m n : Nat) (hm : 0<m) (hmn : m≤n) (v : V)
    (hv : v∈rectangle m n) :
    (distance (central m n) v:Int)≤radiusValue m n := by
  rw [distance_relative]
  have hi := (rectangle_inside m n v).mp hv
  rcases v with ⟨x,y,a⟩
  by_cases hAB : ((m:Int)+1)/2<((n:Int)+1)/2
  · by_cases hodd : (n:Int)%2=1
    · simpa [central,hAB,hodd] using upperE (m:Int) (n:Int) x y a (by omega) (by omega) hAB hodd hi
    · have heven : (n:Int)%2=0 := by omega
      simpa [central,hAB,hodd] using upperNWide (m:Int) (n:Int) x y a (by omega) (by omega) hAB heven hi
  · have he : ((m:Int)+1)/2=((n:Int)+1)/2 := by omega
    simpa [central,hAB] using upperNEqual (m:Int) (n:Int) x y a (by omega) (by omega) he hi

theorem exact_radius (m n : Nat) (hm : 0<m) (hmn : m≤n) :
    (∃ u∈rectangle m n,∀ v∈rectangle m n,(distance u v:Int)≤radiusValue m n) ∧
    (∀ u∈rectangle m n,∃ v∈rectangle m n,radiusValue m n≤(distance u v:Int)) :=
  ⟨⟨central m n,central_inside m n hm hmn,radius_upper m n hm hmn⟩,
    radius_lower m n hm hmn⟩

theorem one_tower_threshold (m n t r : Nat) (hm : 0<m) (hmn : m≤n) (hr : 0<r) :
    (∃ u∈rectangle m n,∀ v∈rectangle m n,r≤intrinsicSignal m n u v t) ↔
      (r:Int)+radiusValue m n≤(t:Int) := by
  have hn : 0<n := by omega
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨v,hv,hd⟩ := radius_lower m n hm hmn u hu
    have hs := h v hv
    rw [rectangle_signal m n hm hn u v hu hv] at hs
    omega
  · intro h
    refine ⟨central m n,central_inside m n hm hmn,?_⟩
    intro v hv
    rw [rectangle_signal m n hm hn _ _ (central_inside m n hm hmn) hv]
    have hd := radius_upper m n hm hmn v hv
    omega

theorem empty_not_feasible (m n t r : Nat) (hm : 0<m) (hmn : m≤n) (hr : 0<r) :
    ¬Covers (rectangle m n) ∅ t r := by
  intro h
  have he := h.2 (central m n) (central_inside m n hm hmn)
  simp at he
  omega

theorem P2_main (m n t r : Nat) (hm : 0<m) (hmn : m≤n) (hr : 0<r) :
    (∃ u∈rectangle m n,∀ v∈rectangle m n,(distance u v:Int)≤radiusValue m n) ∧
    (∀ u∈rectangle m n,∃ v∈rectangle m n,radiusValue m n≤(distance u v:Int)) ∧
    ((∃ T : Finset V,Covers (rectangle m n) T t r ∧ T.card=1) ↔
      (r:Int)+radiusValue m n≤(t:Int)) ∧
    ¬Covers (rectangle m n) ∅ t r := by
  refine ⟨(exact_radius m n hm hmn).1,(exact_radius m n hm hmn).2,?_,empty_not_feasible m n t r hm hmn hr⟩
  rw [←one_tower_threshold m n t r hm hmn hr]
  have hn : 0<n := by omega
  constructor
  · rintro ⟨T,hT,hcard⟩
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hcard
    have hc := (covers_intrinsic m n hm hn {u} t r).mp hT
    refine ⟨u,hc.1 (by simp),?_⟩
    intro v hv
    simpa using hc.2 v hv
  · rintro ⟨u,hu,h⟩
    refine ⟨{u},(covers_intrinsic m n hm hn {u} t r).mpr ⟨by simpa using hu,?_⟩,by simp⟩
    intro v hv
    simpa using h v hv

end TruncatedSquare.Proof.Radius
#print axioms TruncatedSquare.Proof.Radius.exact_radius
#print axioms TruncatedSquare.Proof.Radius.one_tower_threshold
#print axioms TruncatedSquare.Proof.Radius.P2_main
