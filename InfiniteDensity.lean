import InfiniteCapacity
namespace TruncatedSquare.Proof.Infinite
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Capacity TruncatedSquare.Proof.Shell
open scoped BigOperators

theorem vertices_mono_le (n m : Nat) (h : n≤m) : vertices n⊆vertices m := by
  intro v hv
  have hh := (mem_vertices v n).mp hv
  apply (mem_vertices v m).mpr
  omega

theorem density_lower (T : V → Bool) (k r : Nat) (hT : covers T k r)
    (q n : Nat) (hn : 16*(q+1)*(k+1)≤n) :
    q*r*(octagonVertices (n+1)).card ≤
      (q+1)*cap (k+1) r*towerCount T (octagonVertices (n+1)) := by
  have hnk : 4*(k+1)≤n := (Nat.mul_le_mul_right (k+1) (show 4≤16*(q+1) by omega)).trans hn
  let m := n-k
  have hm : m+k=n := by dsimp [m]; omega
  have hw := finite_window_bound T k r m hT
  rw [hm] at hw
  have ht := towerCount_mono T (inner_vertices_in_faces n)
  have hc := face_card_upper (n+1)
  have hscale := Nat.mul_le_mul_left (q+1) hw
  have hcount := Nat.mul_le_mul_left ((q+1)*cap (k+1) r) ht
  have hupper := Nat.mul_le_mul_left (q*r) hc
  have hdiff : (2*(n+1)+1)^2 ≤ (2*m+1)^2+8*(k+1)*(n+2) := by
    have hh : n=m+k := hm.symm
    rw [hh]
    ring_nf
    omega
  have hh : q*(2*(n+1)+1)^2≤(q+1)*(2*m+1)^2 := by
    have h16 : 16*q*(k+1)≤n := (Nat.mul_le_mul_right (k+1) (show 16*q≤16*(q+1) by omega)).trans hn
    have hmul : 16*q*(k+1)=2*(8*q*(k+1)) := by ring
    rw [hmul] at h16
    have hsmall : 8*q*(k+1)≤m := by omega
    have h1 := Nat.mul_le_mul_right (n+2) hsmall
    have h3 : n+2≤2*m+1 := by omega
    have h4 := Nat.mul_le_mul (show m≤m by rfl) h3
    have h5 : m*(2*m+1)≤(2*m+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    have h6 := Nat.mul_le_mul_left q hdiff
    nlinarith only [h1,h4,h5,h6]
  have hlast := Nat.mul_le_mul_left (4*r) hh
  nlinarith only [hscale,hcount,hupper,hlast]

theorem P10_main (k r : Nat) :
    ((∃ T, covers T k r) ↔ r≤cap (k+1) (k+1)) ∧
    (∀ T, covers T k r → ∀ q, ∃ N, ∀ n≥N,
      q*r*(octagonVertices (n+1)).card ≤
      (q+1)*cap (k+1) r*towerCount T (octagonVertices (n+1))) ∧
    (∀ s j, (1:ℚ)/ballCount (s+1)<((j+2:Nat):ℚ)/cap (s+2) (j+2)) ∧
    ((∃ T, covers T 0 r) ↔ r≤1) := by
  refine ⟨feasible_iff k r,?_,?_,?_⟩
  · intro T hT q
    exact ⟨16*(q+1)*(k+1),fun n hn => density_lower T k r hT q n hn⟩
  · intro s j
    simpa using strict_real_bound 1 s j (by decide)
  · rw [feasible_iff]
    have he : cap 1 1=1 := by decide
    rw [he]

end TruncatedSquare.Proof.Infinite
#print axioms TruncatedSquare.Proof.Infinite.density_lower
#print axioms TruncatedSquare.Proof.Infinite.P10_main
