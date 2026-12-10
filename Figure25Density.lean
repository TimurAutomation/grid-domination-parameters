import TileDensity
namespace TruncatedSquare.Proof.Tile
open TruncatedSquare.Geometry TruncatedSquare.Proof.DensityThreeTwo TruncatedSquare.Proof.Fig25
open scoped BigOperators

theorem tile_mass_from_finite (w h : Nat) (s : Int) (mask : Finset V) (M : Nat)
    (hw : 0<w) (hh : 0<h)
    (hc : ∀ i : Fin w, ∀ j : Fin h,
      rectSum (selected w h s mask) i.val (-(j.val:Int)) w h=M) :
    ∀ x y, rectSum (selected w h s mask) x y w h=M := by
  intro x y
  let z := (x-((-y)/(h:Int))*s)%(w:Int)
  let t := (-y)%(h:Int)
  have hz0 : 0≤z := Int.emod_nonneg _ (by omega)
  have hzw : z<w := Int.emod_lt_of_pos _ (by omega)
  have ht0 : 0≤t := Int.emod_nonneg _ (by omega)
  have hth : t<h := Int.emod_lt_of_pos _ (by omega)
  let i : Fin w := ⟨z.toNat,by omega⟩
  let j : Fin h := ⟨t.toNat,by omega⟩
  have hi : (i.val:Int)=z := by dsimp [i]; omega
  have hj : (j.val:Int)=t := by dsimp [j]; omega
  have he := hc i j
  rw [hi,hj] at he
  rw [rect_shift (selected w h s mask) (selected w h s mask) x y z (-t) w h]
  · exact he
  · intro v
    unfold selected
    rw [reduce_shift _ _ _ x y (by omega) (by omega)]

theorem tile2 : ∀ x y, rectSum (selected 5 4 (-1) mask2) x y 5 4=9 := by
  apply tile_mass_from_finite _ _ _ _ _ (by decide) (by decide)
  change ∀ i : Fin 5, ∀ j : Fin 4, rectSum (selected 5 4 (-1) mask2) i.val (-(j.val:Int)) 5 4=9
  rw [←fast_eq2]
  decide +kernel

theorem tile3 : ∀ x y, rectSum (selected 14 1 (-4) mask3) x y 14 1=8 := by
  apply tile_mass_from_finite _ _ _ _ _ (by decide) (by decide)
  change ∀ i : Fin 14, ∀ j : Fin 1, rectSum (selected 14 1 (-4) mask3) i.val (-(j.val:Int)) 14 1=8
  rw [←fast_eq3]
  decide +kernel

theorem tile4 : ∀ x y, rectSum (selected 18 3 3 mask4) x y 18 3=36 := by
  apply tile_mass_from_finite _ _ _ _ _ (by decide) (by decide)
  change ∀ i : Fin 18, ∀ j : Fin 3, rectSum (selected 18 3 3 mask4) i.val (-(j.val:Int)) 18 3=36
  rw [←fast_eq4]
  decide +kernel

theorem square_towers (T : V → Bool) (n : Nat) :
    towerCount T (vertices n) = rectSum T (-(n:Int)) (-(n:Int)) (2*n+1) (2*n+1) := by
  rw [tower_sum_eq]
  unfold window rectSum
  rw [Finset.sum_image]
  · have hp := Finset.sum_product (Finset.range (2*n+1)) (Finset.range (2*n+1))
        (fun p : Nat × Nat => k T ((p.1:Int)-n,(p.2:Int)-n))
    simpa [sub_eq_add_neg,add_comm] using hp
  · intro a ha b hb he
    apply Prod.ext
    · have h' := congrArg Prod.fst he
      dsimp at h'
      omega
    · have h' := congrArg Prod.snd he
      dsimp at h'
      omega

/-- Linear absolute numerator error on actual source face windows.
This implies convergence to M/(4*w*h) as n grows, not just quotient density. -/
theorem source_face_error (T : V → Bool) (w h M : Nat) (hw : 0<w) (hh : 0<h)
    (hT : ∀ x y, rectSum T x y w h=M) (n : Nat) :
    4*w*h*towerCount T (octagonVertices (n+1)) ≤
      M*(octagonVertices (n+1)).card+(32*M+48*w*h*(w+h))*(n+1) ∧
    M*(octagonVertices (n+1)).card ≤
      4*w*h*towerCount T (octagonVertices (n+1))+(32*M+48*w*h*(w+h))*(n+1) := by
  have hu := (rect_error T w h M hw hh hT (-((n+1:Nat):Int)) (-((n+1:Nat):Int)) (2*(n+1)+1)).1
  have hl := (rect_error T w h M hw hh hT (-(n:Int)) (-(n:Int)) (2*n+1)).2
  rw [← square_towers T (n+1)] at hu
  rw [← square_towers T n] at hl
  have htu := Nat.mul_le_mul_left (4*w*h) (towerCount_mono T (faces_in_outer_vertices (n+1)))
  have htl := Nat.mul_le_mul_left (4*w*h) (towerCount_mono T (inner_vertices_in_faces n))
  have hcu := Nat.mul_le_mul_left M (face_card_upper (n+1))
  have hcl := Nat.mul_le_mul_left M (face_card_lower n)
  have hd : 2*(n+1)+1≤3*(n+1) := by omega
  have hscale := Nat.mul_le_mul_left (16*w*h*(w+h)) hd
  have hu4 := Nat.mul_le_mul_left 4 hu
  have hl4 := Nat.mul_le_mul_left 4 hl
  constructor
  · nlinarith only [htu,hcl,hscale,hu4]
  · have hd' : 2*n+1≤3*(n+1) := by omega
    have hscale' := Nat.mul_le_mul_left (16*w*h*(w+h)) hd'
    nlinarith only [htl,hcu,hscale',hl4]
end TruncatedSquare.Proof.Tile
#print axioms TruncatedSquare.Proof.Tile.tile_mass_from_finite
#print axioms TruncatedSquare.Proof.Tile.tile2
#print axioms TruncatedSquare.Proof.Tile.tile3
#print axioms TruncatedSquare.Proof.Tile.tile4
#print axioms TruncatedSquare.Proof.Tile.source_face_error
