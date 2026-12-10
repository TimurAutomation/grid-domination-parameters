import ShellBase
namespace TruncatedSquare.Proof.Shell
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem base_0 : (baseShell 0).card=shellCount 0 := by decide
theorem base_1 : (baseShell 1).card=shellCount 1 := by decide
theorem base_2 : (baseShell 2).card=shellCount 2 := by decide
theorem base_3 : (baseShell 3).card=shellCount 3 := by decide
theorem base_4 : (baseShell 4).card=shellCount 4 := by decide
theorem base_5 : (baseShell 5).card=shellCount 5 := by decide
end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.base_0
#print axioms TruncatedSquare.Proof.Shell.base_1
#print axioms TruncatedSquare.Proof.Shell.base_2
#print axioms TruncatedSquare.Proof.Shell.base_3
#print axioms TruncatedSquare.Proof.Shell.base_4
#print axioms TruncatedSquare.Proof.Shell.base_5
