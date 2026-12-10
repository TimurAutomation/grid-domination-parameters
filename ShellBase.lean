import ShellRecurrence
import Mathlib.Data.Int.Interval
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

def ports : Finset Port := {.N,.E,.S,.W}
def baseCodes : Finset ((Int × Int) × Port) :=
  ((Finset.Icc (-6:Int) 6).product (Finset.Icc (-6:Int) 6)).product ports

def vertexCode : ((Int × Int) × Port) ↪ V :=
  ⟨fun p => ⟨p.1.1,p.1.2,p.2⟩,by
    rintro ⟨⟨x,y⟩,a⟩ ⟨⟨u,v⟩,b⟩ h
    cases h
    rfl⟩

def baseShell (k : Nat) : Finset ((Int × Int) × Port) :=
  baseCodes.filter (fun p => D (vertexCode p)=(k:Int))

theorem base_magnitudes (v : V) (h : D v<18) : mag v.x≤6 ∧ mag v.y≤6 := by
  rcases v with ⟨x,y,a⟩
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  have h1 := cost_nonneg .N (horizontal x)
  have h2 := cost_nonneg (opposite (horizontal x)) a
  have h3 := cost_nonneg .N (vertical y)
  have h4 := cost_nonneg (opposite (vertical y)) a
  have h5 := cost_nonneg (opposite (vertical y)) a
  have h6 := cost_nonneg (opposite (horizontal x)) a
  have hm : 0≤min (cost .N (horizontal x)+cost (opposite (vertical y)) a)
      (cost .N (vertical y)+cost (opposite (horizontal x)) a) :=
    le_min (by omega) (by omega)
  simp only [D] at h
  change mag x≤6 ∧ mag y≤6
  split_ifs at h <;> omega

theorem base_coords (x : Int) (h : mag x≤6) : -6≤x ∧ x≤6 := by
  unfold mag at h
  split_ifs at h <;> omega

theorem mem_ports (a : Port) : a∈ports := by cases a <;> decide

set_option maxRecDepth 4096 in
theorem base_shell_exact (k : Nat) (hk : k<18) :
    shell k=(baseShell k).map vertexCode := by
  ext v
  constructor
  · intro hv
    have hd := (mem_shell v k).mp hv
    have hm := base_magnitudes v (by omega)
    have hx := base_coords v.x hm.1
    have hy := base_coords v.y hm.2
    apply Finset.mem_map.mpr
    refine ⟨((v.x,v.y),v.a),?_,by cases v; rfl⟩
    change ((v.x,v.y),v.a) ∈ baseCodes.filter (fun p => D (vertexCode p)=(k:Int))
    apply Finset.mem_filter.mpr
    refine ⟨?_,hd⟩
    change ((v.x,v.y),v.a)∈((Finset.Icc (-6:Int) 6).product (Finset.Icc (-6:Int) 6)).product ports
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr hx,Finset.mem_Icc.mpr hy⟩,mem_ports v.a⟩
  · intro hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hv
    change p∈baseCodes.filter (fun p => D (vertexCode p)=(k:Int)) at hp
    exact (mem_shell _ k).mpr (Finset.mem_filter.mp hp).2

def shellCount (k : Nat) : Nat :=
  if k=0 then 1 else 8*(k/3)+(if k%3=0 then 0 else if k%3=1 then 3 else 5)

theorem shellCount_shift (k : Nat) (hk : 0<k) :
    shellCount (k+12)=shellCount k+32 := by
  unfold shellCount
  have h1 : (k+12)/3=k/3+4 := by omega
  have h2 : (k+12)%3=k%3 := by omega
  rw [h1,h2]
  simp [Nat.ne_of_gt hk]
  split_ifs <;> omega

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.base_shell_exact
#print axioms TruncatedSquare.Proof.Shell.shellCount_shift
