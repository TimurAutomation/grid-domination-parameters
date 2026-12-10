import DensityFourOneRupCore
import Figure25Witness
namespace TruncatedSquare.Proof.DensityFourOneBridge
open TruncatedSquare.Geometry TruncatedSquare.Proof.Fig25 TruncatedSquare.Proof.DensityFourOneRup

def physicalBall (u : V) : List V :=
  (layer u.a 3).map (shift u.x u.y)
theorem physical_exact (u : V) : (physicalBall u).toFinset = ball u 3 := by
  rcases u with ⟨x,y,a⟩
  have he : shift x y ⟨0,0,a⟩ = ⟨x,y,a⟩ := by simp [shift]
  have hs : (layer a 3).toFinset = ball ⟨0,0,a⟩ 3 := by
    apply Finset.eq_of_subset_of_card_le (layer_subset a 3)
    rw [(small_ball_counts ⟨0,0,a⟩).2.2.2]
    cases a <;> decide +kernel
  have hb := ball_shift x y ⟨0,0,a⟩ 3
  rw [he] at hb
  change ((layer a 3).map (shift x y)).toFinset = ball ⟨x,y,a⟩ 3
  rw [hb,←hs]
  ext v
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem physical_mem (u v : V) : v ∈ physicalBall u ↔ v ∈ ball u 3 := by
  rw [←physical_exact]
  exact List.mem_toFinset.symm

def covered (T : V → Bool) : Prop :=
  ∀ u, ∃ v ∈ ball u 3, T v = true
def guardOffsets : List (Int × Int) :=
  [(-1,0),(1,0),(0,-1),(0,1),(-1,-1),(-1,1),(1,-1),(1,1),(0,-2),(2,0)]
def forbidden (u : V) : List V :=
  guardOffsets.map (fun d => ⟨u.x+d.1,u.y+d.2,.N⟩)
def guard (T : V → Bool) (u : V) : Prop :=
  T u=true ∧ ∀ v ∈ forbidden u,T v=false
def other (u : V) : List V := (physicalBall u).filter (fun v => v.a != .N)
def zero (T : V → Bool) (u : V) : Prop :=
  ∀ v ∈ physicalBall u, ∀ w ∈ physicalBall u,
    v≠w → (v.a≠.N ∨ w.a≠.N) → T v=false ∨ T w=false
def one (T : V → Bool) (u : V) : Prop :=
  (∃ v ∈ other u,T v=true) ∧
  ∀ v ∈ other u, ∀ w ∈ other u,v≠w → T v=false ∨ T w=false
def sites : List V := [⟨-1,-2,.N⟩,⟨-1,0,.N⟩,⟨0,-1,.N⟩,⟨1,-2,.N⟩,⟨1,0,.N⟩]
def guardSites (m : Nat) : List V :=
  [⟨0,0,.N⟩] ++ (if m.testBit 0 then [⟨-2,-2,.N⟩] else []) ++
    (if m.testBit 1 then [⟨2,-2,.N⟩] else [])
def oneSites (m : Nat) : List V :=
  (if m.testBit 0 then [⟨-1,-2,.N⟩] else []) ++
    (if m.testBit 1 then [⟨1,-2,.N⟩] else [])
def zeroSites (m : Nat) : List V := sites.filter (fun v => !(oneSites m).contains v)
def localHyp (T : V→Bool) (m : Nat) : Prop :=
  covered T ∧ (∀ u ∈ guardSites m,guard T u) ∧
  (∀ u ∈ zeroSites m,zero T u) ∧ (∀ u ∈ oneSites m,one T u)

inductive Witness where
  | cover (u : V)
  | guard (u : V)
  | forbid (u v : V)
  | zeroPair (u v w : V)
  | onePair (u v w : V)
  | oneCover (u : V)

def decoded (f : Nat→V) (c : List (Nat×Bool)) : List (V×Bool) :=
  c.map (fun l => (f l.1,l.2))

def valid (f : Nat→V) (m : Nat) (c : List (Nat×Bool)) : Witness → Bool
  | .cover u => (physicalBall u).all (fun v => (decoded f c).contains (v,true))
  | .guard u => (guardSites m).contains u && (decoded f c).contains (u,true)
  | .forbid u v => (guardSites m).contains u && (forbidden u).contains v && (decoded f c).contains (v,false)
  | .zeroPair u v w => (zeroSites m).contains u && (physicalBall u).contains v &&
      (physicalBall u).contains w && (v != w) && (v.a != .N || w.a != .N) &&
      (decoded f c).contains (v,false) && (decoded f c).contains (w,false)
  | .onePair u v w => (oneSites m).contains u && (other u).contains v &&
      (other u).contains w && (v != w) &&
      (decoded f c).contains (v,false) && (decoded f c).contains (w,false)
  | .oneCover u => (oneSites m).contains u &&
      (other u).all (fun v => (decoded f c).contains (v,true))

theorem clause_of_mem (a : Nat→Bool) (c : List (Nat×Bool)) (l : Nat×Bool)
    (hl : l∈c) (ht : a l.1=l.2) : clause a c := by
  induction c with
  | nil => simp at hl
  | cons x xs ih =>
    rcases List.mem_cons.mp hl with rfl|hm
    · exact Or.inl ht
    · exact Or.inr (ih hm)

theorem decoded_true (f : Nat→V) (T : V→Bool) (c : List (Nat×Bool))
    (v : V) (b : Bool) (h : (v,b) ∈ decoded f c) (ht : T v=b) :
    clause (T ∘ f) c := by
  obtain ⟨l,hl,he⟩ := List.mem_map.mp h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  apply clause_of_mem _ _ l hl
  change T (f l.1)=l.2
  change f l.1=v at h1
  change l.2=b at h2
  rw [h1,h2]
  exact ht

theorem valid_sound (f : Nat→V) (m : Nat) (T : V→Bool)
    (hT : localHyp T m) (c : List (Nat×Bool)) (w : Witness)
    (h : valid f m c w=true) : clause (T ∘ f) c := by
  rcases hT with ⟨hc,hg,hz,ho⟩
  cases w with
  | cover u =>
    obtain ⟨v,hv,ht⟩ := hc u
    have hh := List.all_eq_true.mp h v ((physical_mem u v).mpr hv)
    exact decoded_true f T c v true (List.contains_iff_mem.mp hh) ht
  | guard u =>
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem] at h
    exact decoded_true f T c u true h.2 (hg u h.1).1
  | forbid u v =>
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem] at h
    exact decoded_true f T c v false h.2 ((hg u h.1.1).2 v h.1.2)
  | zeroPair u v w =>
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,Bool.or_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,hne⟩,ha⟩,hcv⟩,hcw⟩
    rcases hz u hu v hv w hw hne ha with ht|ht
    · exact decoded_true f T c v false hcv ht
    · exact decoded_true f T c w false hcw ht
  | onePair u v w =>
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,hne⟩,hcv⟩,hcw⟩
    rcases (ho u hu).2 v hv w hw hne with ht|ht
    · exact decoded_true f T c v false hcv ht
    · exact decoded_true f T c w false hcw ht
  | oneCover u =>
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem] at h
    obtain ⟨v,hv,ht⟩ := (ho u h.1).1
    exact decoded_true f T c v true (List.contains_iff_mem.mp (List.all_eq_true.mp h.2 v hv)) ht

theorem checked_bridge (f : Nat→V) (m : Nat) (T : V→Bool) (hT : localHyp T m)
    (entries : List (List (Nat×Bool)×Witness))
    (h : entries.all (fun e => valid f m e.1 e.2)=true) :
    ∀ c ∈ entries.map Prod.fst,clause (T ∘ f) c := by
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact valid_sound f m T hT e.1 e.2 (List.all_eq_true.mp h e he)

end TruncatedSquare.Proof.DensityFourOneBridge
#print axioms TruncatedSquare.Proof.DensityFourOneBridge.physical_exact
#print axioms TruncatedSquare.Proof.DensityFourOneBridge.checked_bridge
