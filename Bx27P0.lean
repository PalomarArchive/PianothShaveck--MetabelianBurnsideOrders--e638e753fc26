module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_0 : block chkP 0 16 = true := by decide +kernel
theorem chkP_16 : block chkP 16 16 = true := by decide +kernel
theorem chkP_32 : block chkP 32 16 = true := by decide +kernel
theorem chkP_48 : block chkP 48 16 = true := by decide +kernel
theorem chkP_64 : block chkP 64 16 = true := by decide +kernel
theorem chkP_80 : block chkP 80 16 = true := by decide +kernel
theorem chkP_96 : block chkP 96 16 = true := by decide +kernel
theorem chkP_112 : block chkP 112 16 = true := by decide +kernel
theorem chkP_128 : block chkP 128 16 = true := by decide +kernel
theorem chkP_144 : block chkP 144 16 = true := by decide +kernel
theorem chkP_160 : block chkP 160 16 = true := by decide +kernel
theorem chkP_176 : block chkP 176 16 = true := by decide +kernel
end C27
