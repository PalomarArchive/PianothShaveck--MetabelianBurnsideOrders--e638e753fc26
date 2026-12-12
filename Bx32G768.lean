module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_768 : block chkG 768 64 = true := by decide +kernel
theorem chkG_832 : block chkG 832 64 = true := by decide +kernel
theorem chkG_896 : block chkG 896 64 = true := by decide +kernel
end C32
