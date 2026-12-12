module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkW_768 : block chkW 768 16 = true := by decide +kernel
theorem chkW_784 : block chkW 784 16 = true := by decide +kernel
theorem chkW_800 : block chkW 800 16 = true := by decide +kernel
theorem chkW_816 : block chkW 816 16 = true := by decide +kernel
theorem chkW_832 : block chkW 832 16 = true := by decide +kernel
theorem chkW_848 : block chkW 848 16 = true := by decide +kernel
theorem chkW_864 : block chkW 864 16 = true := by decide +kernel
theorem chkW_880 : block chkW 880 16 = true := by decide +kernel
theorem chkW_896 : block chkW 896 16 = true := by decide +kernel
theorem chkW_912 : block chkW 912 16 = true := by decide +kernel
theorem chkW_928 : block chkW 928 16 = true := by decide +kernel
theorem chkW_944 : block chkW 944 16 = true := by decide +kernel
end C32
