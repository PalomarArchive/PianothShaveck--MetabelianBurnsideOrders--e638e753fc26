module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkL_0 : block chkL 0 1 = true := by decide +kernel
theorem chkL_1 : block chkL 1 1 = true := by decide +kernel
theorem chkL_2 : block chkL 2 1 = true := by decide +kernel
theorem chkL_3 : block chkL 3 1 = true := by decide +kernel
theorem chkL_4 : block chkL 4 1 = true := by decide +kernel
theorem chkL_5 : block chkL 5 1 = true := by decide +kernel
theorem chkL_6 : block chkL 6 1 = true := by decide +kernel
theorem chkL_7 : block chkL 7 1 = true := by decide +kernel
theorem chkL_8 : block chkL 8 1 = true := by decide +kernel
theorem chkL_9 : block chkL 9 1 = true := by decide +kernel
end C25
