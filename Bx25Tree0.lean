module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkTree_0 : block chkTree 0 25 = true := by decide +kernel
end C25
