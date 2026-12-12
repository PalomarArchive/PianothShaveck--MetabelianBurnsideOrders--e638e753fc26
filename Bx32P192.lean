module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_192 : block chkP 192 16 = true := by decide +kernel
theorem chkP_208 : block chkP 208 16 = true := by decide +kernel
theorem chkP_224 : block chkP 224 16 = true := by decide +kernel
theorem chkP_240 : block chkP 240 16 = true := by decide +kernel
theorem chkP_256 : block chkP 256 16 = true := by decide +kernel
theorem chkP_272 : block chkP 272 16 = true := by decide +kernel
theorem chkP_288 : block chkP 288 16 = true := by decide +kernel
theorem chkP_304 : block chkP 304 16 = true := by decide +kernel
theorem chkP_320 : block chkP 320 16 = true := by decide +kernel
theorem chkP_336 : block chkP 336 16 = true := by decide +kernel
theorem chkP_352 : block chkP 352 16 = true := by decide +kernel
theorem chkP_368 : block chkP 368 16 = true := by decide +kernel
end C32
