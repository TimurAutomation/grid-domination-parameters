import ShellBase
namespace TruncatedSquare.Proof.Shell
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem base_12 : (baseShell 12).card=shellCount 12 := by decide
theorem base_13 : (baseShell 13).card=shellCount 13 := by decide
theorem base_14 : (baseShell 14).card=shellCount 14 := by decide
theorem base_15 : (baseShell 15).card=shellCount 15 := by decide
theorem base_16 : (baseShell 16).card=shellCount 16 := by decide
theorem base_17 : (baseShell 17).card=shellCount 17 := by decide
end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.base_12
#print axioms TruncatedSquare.Proof.Shell.base_13
#print axioms TruncatedSquare.Proof.Shell.base_14
#print axioms TruncatedSquare.Proof.Shell.base_15
#print axioms TruncatedSquare.Proof.Shell.base_16
#print axioms TruncatedSquare.Proof.Shell.base_17
