module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_576 : block chkP 576 16 = true := by decide +kernel
theorem chkP_592 : block chkP 592 16 = true := by decide +kernel
theorem chkP_608 : block chkP 608 16 = true := by decide +kernel
theorem chkP_624 : block chkP 624 16 = true := by decide +kernel
theorem chkP_640 : block chkP 640 16 = true := by decide +kernel
theorem chkP_656 : block chkP 656 16 = true := by decide +kernel
theorem chkP_672 : block chkP 672 16 = true := by decide +kernel
theorem chkP_688 : block chkP 688 16 = true := by decide +kernel
theorem chkP_704 : block chkP 704 16 = true := by decide +kernel
theorem chkP_720 : block chkP 720 16 = true := by decide +kernel
theorem chkP_736 : block chkP 736 16 = true := by decide +kernel
theorem chkP_752 : block chkP 752 16 = true := by decide +kernel
end C32
