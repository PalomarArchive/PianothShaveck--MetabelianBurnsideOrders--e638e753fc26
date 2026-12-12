module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_0 : block chkBase 0 32 = true := by decide +kernel
theorem chkBase_32 : block chkBase 32 32 = true := by decide +kernel
theorem chkBase_64 : block chkBase 64 32 = true := by decide +kernel
theorem chkBase_96 : block chkBase 96 32 = true := by decide +kernel
theorem chkBase_128 : block chkBase 128 32 = true := by decide +kernel
theorem chkBase_160 : block chkBase 160 32 = true := by decide +kernel
end C27
