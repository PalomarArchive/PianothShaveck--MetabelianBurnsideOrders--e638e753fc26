module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkF_384 : block chkF 384 16 = true := by decide +kernel
theorem chkF_400 : block chkF 400 16 = true := by decide +kernel
theorem chkF_416 : block chkF 416 16 = true := by decide +kernel
theorem chkF_432 : block chkF 432 16 = true := by decide +kernel
theorem chkF_448 : block chkF 448 16 = true := by decide +kernel
theorem chkF_464 : block chkF 464 16 = true := by decide +kernel
theorem chkF_480 : block chkF 480 16 = true := by decide +kernel
theorem chkF_496 : block chkF 496 16 = true := by decide +kernel
theorem chkF_512 : block chkF 512 16 = true := by decide +kernel
theorem chkF_528 : block chkF 528 16 = true := by decide +kernel
theorem chkF_544 : block chkF 544 16 = true := by decide +kernel
theorem chkF_560 : block chkF 560 16 = true := by decide +kernel
end C27
