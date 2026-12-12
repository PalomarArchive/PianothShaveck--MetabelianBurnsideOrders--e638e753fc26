module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkBase_576 : block chkBase 576 32 = true := by decide +kernel
theorem chkBase_608 : block chkBase 608 32 = true := by decide +kernel
theorem chkBase_640 : block chkBase 640 32 = true := by decide +kernel
theorem chkBase_672 : block chkBase 672 32 = true := by decide +kernel
theorem chkBase_704 : block chkBase 704 25 = true := by decide +kernel
end C27
