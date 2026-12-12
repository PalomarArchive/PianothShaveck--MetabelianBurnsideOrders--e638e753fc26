module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_960 : block chkG 960 64 = true := by decide +kernel
end C32
