module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_0 : block chkG 0 64 = true := by decide +kernel
theorem chkG_64 : block chkG 64 64 = true := by decide +kernel
theorem chkG_128 : block chkG 128 64 = true := by decide +kernel
end C25
