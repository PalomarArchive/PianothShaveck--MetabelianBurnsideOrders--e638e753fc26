module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_960 : block chkP 960 16 = true := by decide +kernel
theorem chkP_976 : block chkP 976 16 = true := by decide +kernel
theorem chkP_992 : block chkP 992 16 = true := by decide +kernel
theorem chkP_1008 : block chkP 1008 16 = true := by decide +kernel
end C32
