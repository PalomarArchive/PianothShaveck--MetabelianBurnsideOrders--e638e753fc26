module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_576 : block chkG 576 49 = true := by decide +kernel
end C25
