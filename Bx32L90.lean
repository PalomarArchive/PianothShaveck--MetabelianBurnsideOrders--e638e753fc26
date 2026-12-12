module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkL_90 : block chkL 90 1 = true := by decide +kernel
theorem chkL_91 : block chkL 91 1 = true := by decide +kernel
theorem chkL_92 : block chkL 92 1 = true := by decide +kernel
theorem chkL_93 : block chkL 93 1 = true := by decide +kernel
end C32
