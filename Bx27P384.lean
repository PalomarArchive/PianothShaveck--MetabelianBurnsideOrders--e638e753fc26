module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkP_384 : block chkP 384 16 = true := by decide +kernel
theorem chkP_400 : block chkP 400 16 = true := by decide +kernel
theorem chkP_416 : block chkP 416 16 = true := by decide +kernel
theorem chkP_432 : block chkP 432 16 = true := by decide +kernel
theorem chkP_448 : block chkP 448 16 = true := by decide +kernel
theorem chkP_464 : block chkP 464 16 = true := by decide +kernel
theorem chkP_480 : block chkP 480 16 = true := by decide +kernel
theorem chkP_496 : block chkP 496 16 = true := by decide +kernel
theorem chkP_512 : block chkP 512 16 = true := by decide +kernel
theorem chkP_528 : block chkP 528 16 = true := by decide +kernel
theorem chkP_544 : block chkP 544 16 = true := by decide +kernel
theorem chkP_560 : block chkP 560 16 = true := by decide +kernel
end C27
