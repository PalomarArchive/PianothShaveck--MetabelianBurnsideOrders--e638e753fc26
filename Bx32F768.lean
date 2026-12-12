module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkF_768 : block chkF 768 16 = true := by decide +kernel
theorem chkF_784 : block chkF 784 16 = true := by decide +kernel
theorem chkF_800 : block chkF 800 16 = true := by decide +kernel
theorem chkF_816 : block chkF 816 16 = true := by decide +kernel
theorem chkF_832 : block chkF 832 16 = true := by decide +kernel
theorem chkF_848 : block chkF 848 16 = true := by decide +kernel
theorem chkF_864 : block chkF 864 16 = true := by decide +kernel
theorem chkF_880 : block chkF 880 16 = true := by decide +kernel
theorem chkF_896 : block chkF 896 16 = true := by decide +kernel
theorem chkF_912 : block chkF 912 16 = true := by decide +kernel
theorem chkF_928 : block chkF 928 16 = true := by decide +kernel
theorem chkF_944 : block chkF 944 16 = true := by decide +kernel
end C32
