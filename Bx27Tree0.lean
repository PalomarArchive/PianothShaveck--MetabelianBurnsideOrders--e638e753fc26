module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkTree_0 : block chkTree 0 27 = true := by decide +kernel
end C27
