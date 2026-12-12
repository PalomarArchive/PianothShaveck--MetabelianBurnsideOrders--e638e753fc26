module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_960 : block chkBase 960 32 = true := by decide +kernel
theorem chkBase_992 : block chkBase 992 32 = true := by decide +kernel
end C32
