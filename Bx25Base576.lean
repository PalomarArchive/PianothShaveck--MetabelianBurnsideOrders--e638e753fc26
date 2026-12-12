module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_576 : block chkBase 576 32 = true := by decide +kernel
theorem chkBase_608 : block chkBase 608 17 = true := by decide +kernel
end C25
