module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_768 : block chkBase 768 32 = true := by decide +kernel
theorem chkBase_800 : block chkBase 800 32 = true := by decide +kernel
theorem chkBase_832 : block chkBase 832 32 = true := by decide +kernel
theorem chkBase_864 : block chkBase 864 32 = true := by decide +kernel
theorem chkBase_896 : block chkBase 896 32 = true := by decide +kernel
theorem chkBase_928 : block chkBase 928 32 = true := by decide +kernel
end C32
