module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_576 : block chkBase 576 32 = true := by decide +kernel
theorem chkBase_608 : block chkBase 608 32 = true := by decide +kernel
theorem chkBase_640 : block chkBase 640 32 = true := by decide +kernel
theorem chkBase_672 : block chkBase 672 32 = true := by decide +kernel
theorem chkBase_704 : block chkBase 704 32 = true := by decide +kernel
theorem chkBase_736 : block chkBase 736 32 = true := by decide +kernel
end C32
