module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkL_50 : block chkL 50 1 = true := by decide +kernel
theorem chkL_51 : block chkL 51 1 = true := by decide +kernel
theorem chkL_52 : block chkL 52 1 = true := by decide +kernel
end C27
