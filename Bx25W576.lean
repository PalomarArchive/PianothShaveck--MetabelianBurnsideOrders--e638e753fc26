module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkW_576 : block chkW 576 16 = true := by decide +kernel
theorem chkW_592 : block chkW 592 16 = true := by decide +kernel
theorem chkW_608 : block chkW 608 16 = true := by decide +kernel
theorem chkW_624 : block chkW 624 1 = true := by decide +kernel
end C25
