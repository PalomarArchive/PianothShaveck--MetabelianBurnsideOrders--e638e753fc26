module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkR_576 : block chkR 576 8 = true := by decide +kernel
theorem chkR_584 : block chkR 584 8 = true := by decide +kernel
theorem chkR_592 : block chkR 592 8 = true := by decide +kernel
theorem chkR_600 : block chkR 600 8 = true := by decide +kernel
theorem chkR_608 : block chkR 608 8 = true := by decide +kernel
theorem chkR_616 : block chkR 616 8 = true := by decide +kernel
theorem chkR_624 : block chkR 624 1 = true := by decide +kernel
end C25
