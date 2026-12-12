module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkF_960 : block chkF 960 16 = true := by decide +kernel
theorem chkF_976 : block chkF 976 16 = true := by decide +kernel
theorem chkF_992 : block chkF 992 16 = true := by decide +kernel
theorem chkF_1008 : block chkF 1008 16 = true := by decide +kernel
end C32
