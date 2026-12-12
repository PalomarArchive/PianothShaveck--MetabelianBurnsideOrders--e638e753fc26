module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkF_0 : block chkF 0 16 = true := by decide +kernel
theorem chkF_16 : block chkF 16 16 = true := by decide +kernel
theorem chkF_32 : block chkF 32 16 = true := by decide +kernel
theorem chkF_48 : block chkF 48 16 = true := by decide +kernel
theorem chkF_64 : block chkF 64 16 = true := by decide +kernel
theorem chkF_80 : block chkF 80 16 = true := by decide +kernel
theorem chkF_96 : block chkF 96 16 = true := by decide +kernel
theorem chkF_112 : block chkF 112 16 = true := by decide +kernel
theorem chkF_128 : block chkF 128 16 = true := by decide +kernel
theorem chkF_144 : block chkF 144 16 = true := by decide +kernel
theorem chkF_160 : block chkF 160 16 = true := by decide +kernel
theorem chkF_176 : block chkF 176 16 = true := by decide +kernel
end C27
