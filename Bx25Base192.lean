module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_192 : block chkBase 192 32 = true := by decide +kernel
theorem chkBase_224 : block chkBase 224 32 = true := by decide +kernel
theorem chkBase_256 : block chkBase 256 32 = true := by decide +kernel
theorem chkBase_288 : block chkBase 288 32 = true := by decide +kernel
theorem chkBase_320 : block chkBase 320 32 = true := by decide +kernel
theorem chkBase_352 : block chkBase 352 32 = true := by decide +kernel
end C25
