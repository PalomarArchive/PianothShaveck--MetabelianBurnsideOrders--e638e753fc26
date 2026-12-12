module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_0 : block chkG 0 64 = true := by decide +kernel
theorem chkG_64 : block chkG 64 64 = true := by decide +kernel
theorem chkG_128 : block chkG 128 64 = true := by decide +kernel
end C32
