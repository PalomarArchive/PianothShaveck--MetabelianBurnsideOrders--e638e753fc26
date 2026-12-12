module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkW_960 : block chkW 960 16 = true := by decide +kernel
theorem chkW_976 : block chkW 976 16 = true := by decide +kernel
theorem chkW_992 : block chkW 992 16 = true := by decide +kernel
theorem chkW_1008 : block chkW 1008 16 = true := by decide +kernel
end C32
