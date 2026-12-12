module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_768 : block chkP 768 16 = true := by decide +kernel
theorem chkP_784 : block chkP 784 16 = true := by decide +kernel
theorem chkP_800 : block chkP 800 16 = true := by decide +kernel
theorem chkP_816 : block chkP 816 16 = true := by decide +kernel
theorem chkP_832 : block chkP 832 16 = true := by decide +kernel
theorem chkP_848 : block chkP 848 16 = true := by decide +kernel
theorem chkP_864 : block chkP 864 16 = true := by decide +kernel
theorem chkP_880 : block chkP 880 16 = true := by decide +kernel
theorem chkP_896 : block chkP 896 16 = true := by decide +kernel
theorem chkP_912 : block chkP 912 16 = true := by decide +kernel
theorem chkP_928 : block chkP 928 16 = true := by decide +kernel
theorem chkP_944 : block chkP 944 16 = true := by decide +kernel
end C32
