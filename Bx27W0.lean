module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkW_0 : block chkW 0 16 = true := by decide +kernel
theorem chkW_16 : block chkW 16 16 = true := by decide +kernel
theorem chkW_32 : block chkW 32 16 = true := by decide +kernel
theorem chkW_48 : block chkW 48 16 = true := by decide +kernel
theorem chkW_64 : block chkW 64 16 = true := by decide +kernel
theorem chkW_80 : block chkW 80 16 = true := by decide +kernel
theorem chkW_96 : block chkW 96 16 = true := by decide +kernel
theorem chkW_112 : block chkW 112 16 = true := by decide +kernel
theorem chkW_128 : block chkW 128 16 = true := by decide +kernel
theorem chkW_144 : block chkW 144 16 = true := by decide +kernel
theorem chkW_160 : block chkW 160 16 = true := by decide +kernel
theorem chkW_176 : block chkW 176 16 = true := by decide +kernel
end C27
