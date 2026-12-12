module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkF_576 : block chkF 576 16 = true := by decide +kernel
theorem chkF_592 : block chkF 592 16 = true := by decide +kernel
theorem chkF_608 : block chkF 608 16 = true := by decide +kernel
theorem chkF_624 : block chkF 624 1 = true := by decide +kernel
end C25
