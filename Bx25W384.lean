module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkW_384 : block chkW 384 16 = true := by decide +kernel
theorem chkW_400 : block chkW 400 16 = true := by decide +kernel
theorem chkW_416 : block chkW 416 16 = true := by decide +kernel
theorem chkW_432 : block chkW 432 16 = true := by decide +kernel
theorem chkW_448 : block chkW 448 16 = true := by decide +kernel
theorem chkW_464 : block chkW 464 16 = true := by decide +kernel
theorem chkW_480 : block chkW 480 16 = true := by decide +kernel
theorem chkW_496 : block chkW 496 16 = true := by decide +kernel
theorem chkW_512 : block chkW 512 16 = true := by decide +kernel
theorem chkW_528 : block chkW 528 16 = true := by decide +kernel
theorem chkW_544 : block chkW 544 16 = true := by decide +kernel
theorem chkW_560 : block chkW 560 16 = true := by decide +kernel
end C25
