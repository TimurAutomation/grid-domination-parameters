import Figure25Lift
namespace TruncatedSquare.Proof.Fig25
open TruncatedSquare.Geometry
open scoped BigOperators

def move (k : Nat) (v : V) : V := if k=0 then left v else if k=1 then right v else bridge v
def follow (u : V) : List Nat → V
  | [] => u
  | k::ks => move k (follow u ks)
theorem move_adj (k : Nat) (v : V) : Adj v (move k v) := by
  unfold move
  split_ifs <;> simp [Adj]
theorem follow_reach (u : V) (p : List Nat) : Reach u p.length (follow u p) := by
  induction p with
  | nil => rfl
  | cons k ks ih =>
    exact Or.inr ⟨follow u ks,ih,move_adj k _⟩
theorem reach_mono (u v : V) (a b : Nat) (h : a≤b) (hr : Reach u a v) : Reach u b v := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    simpa [he] using hr
  | succ b ih =>
    by_cases h' : a≤b
    · exact Or.inl (ih h')
    · have he : a=b+1 := by omega
      simpa [he] using hr

def paths : List (List Nat) := [[],[0],[1],[2],[0,0],[2,0],[2,1],[0,2],[1,2],[2,0,0],[0,2,0],[1,2,0],[0,2,1],[1,2,1],[0,0,2],[2,0,2],[2,1,2]]
def layer (a : Port) (k : Nat) : List V :=
  (paths.filter (fun p => decide (p.length≤k))).map (follow ⟨0,0,a⟩)
theorem layer_nodup (a : Port) (k : Nat) (hk : k≤3) : (layer a k).Nodup := by
  have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases he with rfl|rfl|rfl|rfl <;> cases a <;> decide
theorem layer_subset (a : Port) (k : Nat) : (layer a k).toFinset ⊆ ball ⟨0,0,a⟩ k := by
  intro v hv
  have hv' : v∈layer a k := List.mem_toFinset.mp hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv'
  have h := List.mem_filter.mp hp
  exact (mem_ball _ _ _).mpr (reach_mono _ _ _ _ (of_decide_eq_true h.2) (follow_reach _ _))

theorem list_sum_finset (l : List V) (hn : l.Nodup) (f : V → Nat) :
    (l.map f).sum=∑ v∈l.toFinset,f v := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hh := List.nodup_cons.mp hn
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hh.1),ih hh.2]

def layerScore (T : V → Bool) (x y : Int) (a : Port) (k : Nat) : Nat :=
  ((layer a k).map (fun v => (T (shift x y v)).toNat)).sum
def witnessScore (T : V → Bool) (x y : Int) (a : Port) : Nat :=
  layerScore T x y a 0+layerScore T x y a 1+layerScore T x y a 2+layerScore T x y a 3
theorem layer_bound (T : V → Bool) (x y : Int) (a : Port) (k : Nat) (hk : k≤3) :
    layerScore T x y a k ≤ ∑ v∈ball ⟨0,0,a⟩ k,(T (shift x y v)).toNat := by
  unfold layerScore
  rw [list_sum_finset _ (layer_nodup a k hk)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (layer_subset a k) (fun _ _ _ => Nat.zero_le _)
theorem witness_bound (T : V → Bool) (x y : Int) (a : Port) :
    witnessScore T x y a≤reception T ⟨x,y,a⟩ := by
  rw [reception_shift]
  have h0 := layer_bound T x y a 0 (by decide)
  have h1 := layer_bound T x y a 1 (by decide)
  have h2 := layer_bound T x y a 2 (by decide)
  have h3 := layer_bound T x y a 3 (by decide)
  simp only [ball,Finset.sum_singleton] at h0
  unfold witnessScore reception
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3
end TruncatedSquare.Proof.Fig25
#print axioms TruncatedSquare.Proof.Fig25.layer_subset
#print axioms TruncatedSquare.Proof.Fig25.witness_bound
