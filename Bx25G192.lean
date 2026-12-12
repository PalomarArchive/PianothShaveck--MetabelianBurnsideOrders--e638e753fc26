module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_192 : block chkG 192 64 = true := by decide +kernel
theorem chkG_256 : block chkG 256 64 = true := by decide +kernel
theorem chkG_320 : block chkG 320 64 = true := by decide +kernel
end C25
