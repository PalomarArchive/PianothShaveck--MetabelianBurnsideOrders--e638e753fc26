module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_384 : block chkBase 384 32 = true := by decide +kernel
theorem chkBase_416 : block chkBase 416 32 = true := by decide +kernel
theorem chkBase_448 : block chkBase 448 32 = true := by decide +kernel
theorem chkBase_480 : block chkBase 480 32 = true := by decide +kernel
theorem chkBase_512 : block chkBase 512 32 = true := by decide +kernel
theorem chkBase_544 : block chkBase 544 32 = true := by decide +kernel
end C25
