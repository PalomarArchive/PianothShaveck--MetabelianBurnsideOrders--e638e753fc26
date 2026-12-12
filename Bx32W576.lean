module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkW_576 : block chkW 576 16 = true := by decide +kernel
theorem chkW_592 : block chkW 592 16 = true := by decide +kernel
theorem chkW_608 : block chkW 608 16 = true := by decide +kernel
theorem chkW_624 : block chkW 624 16 = true := by decide +kernel
theorem chkW_640 : block chkW 640 16 = true := by decide +kernel
theorem chkW_656 : block chkW 656 16 = true := by decide +kernel
theorem chkW_672 : block chkW 672 16 = true := by decide +kernel
theorem chkW_688 : block chkW 688 16 = true := by decide +kernel
theorem chkW_704 : block chkW 704 16 = true := by decide +kernel
theorem chkW_720 : block chkW 720 16 = true := by decide +kernel
theorem chkW_736 : block chkW 736 16 = true := by decide +kernel
theorem chkW_752 : block chkW 752 16 = true := by decide +kernel
end C32
