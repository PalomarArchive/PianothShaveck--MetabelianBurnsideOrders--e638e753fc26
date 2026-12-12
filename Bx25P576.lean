module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_576 : block chkP 576 16 = true := by decide +kernel
theorem chkP_592 : block chkP 592 16 = true := by decide +kernel
theorem chkP_608 : block chkP 608 16 = true := by decide +kernel
theorem chkP_624 : block chkP 624 1 = true := by decide +kernel
end C25
