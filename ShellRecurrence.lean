import ShellCodes
import MetricExact
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

def shell (k : Nat) : Finset V := (ball root k).filter (fun v => D v=(k:Int))

theorem mem_shell (v : V) (k : Nat) : v∈shell k ↔ D v=(k:Int) := by
  simp only [shell,Finset.mem_filter,exact_ball]
  omega

def codes : Finset Code :=
  ({false,true} : Finset Bool).product
    (({false,true} : Finset Bool).product
      (({false,true} : Finset Bool).product ({.N,.E,.S,.W} : Finset Port)))

theorem codes_card : codes.card=32 := by decide

theorem mem_codes (c : Code) : c∈codes := by
  obtain ⟨i,e,f,a⟩ := c
  cases i <;> cases e <;> cases f <;> cases a <;> decide

theorem shell_nonorigin (k : Nat) (hk : 6≤k) (v : V) (hv : v∈shell k) :
    ¬(mag v.x=0 ∧ mag v.y=0) := by
  intro h
  have hh := origin_upper v h
  have he := (mem_shell v k).mp hv
  omega

theorem make_injective (k : Int) (hk : 18≤k) : Function.Injective (make k) := by
  intro c d h
  have h1 := (make_spec k c hk).2.2
  have h2 := (make_spec k d hk).2.2
  exact h1.symm.trans ((congrArg decode h).trans h2)

theorem shell_partition (k : Nat) (hk : 6≤k) :
    shell (k+12)=(shell k).image expand ∪ codes.image (make ((k:Int)+12)) := by
  ext v
  simp only [Finset.mem_union,Finset.mem_image,mem_shell]
  constructor
  · intro hd
    by_cases h : expandable v
    · obtain ⟨hn,he⟩ := shrink_valid v h
      have hh := expand_dist (shrink v) hn
      rw [he] at hh
      exact Or.inl ⟨shrink v,by omega,he⟩
    · have hr := (residual_exact v (by omega)).mp h
      exact Or.inr ⟨decode v,mem_codes _,make_decode _ _ hr (by omega)⟩
  · rintro (⟨w,hw,rfl⟩|⟨c,hc,rfl⟩)
    · have hn := shell_nonorigin k hk w ((mem_shell w k).mpr hw)
      have hh := expand_dist w hn
      omega
    · have hh := (make_spec ((k:Int)+12) c (by omega)).2.1
      omega

theorem shell_disjoint (k : Nat) (hk : 6≤k) :
    Disjoint ((shell k).image expand) (codes.image (make ((k:Int)+12))) := by
  rw [Finset.disjoint_left]
  intro v hv h'
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv
  obtain ⟨c,hc,hf⟩ := Finset.mem_image.mp h'
  have hn := expand_valid w (shell_nonorigin k hk w hw)
  have hr := make_spec ((k:Int)+12) c (by omega)
  rw [he] at hn
  rw [hf] at hr
  exact ((residual_exact v (by omega)).mpr hr.1) hn

theorem shell_recurrence (k : Nat) (hk : 6≤k) :
    (shell (k+12)).card=(shell k).card+32 := by
  rw [shell_partition k hk,Finset.card_union_of_disjoint (shell_disjoint k hk),
      Finset.card_image_of_injective _ expand_injective,
      Finset.card_image_of_injective _ (make_injective _ (by omega)),codes_card]

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.shell_recurrence
