module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_384 : block chkG 384 64 = true := by decide +kernel
theorem chkG_448 : block chkG 448 64 = true := by decide +kernel
theorem chkG_512 : block chkG 512 64 = true := by decide +kernel
end C32
