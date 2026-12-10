import ShellBase
namespace TruncatedSquare.Proof.Shell
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem base_6 : (baseShell 6).card=shellCount 6 := by decide
theorem base_7 : (baseShell 7).card=shellCount 7 := by decide
theorem base_8 : (baseShell 8).card=shellCount 8 := by decide
theorem base_9 : (baseShell 9).card=shellCount 9 := by decide
theorem base_10 : (baseShell 10).card=shellCount 10 := by decide
theorem base_11 : (baseShell 11).card=shellCount 11 := by decide
end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.base_6
#print axioms TruncatedSquare.Proof.Shell.base_7
#print axioms TruncatedSquare.Proof.Shell.base_8
#print axioms TruncatedSquare.Proof.Shell.base_9
#print axioms TruncatedSquare.Proof.Shell.base_10
#print axioms TruncatedSquare.Proof.Shell.base_11
