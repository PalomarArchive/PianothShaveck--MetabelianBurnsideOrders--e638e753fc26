module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkG_576 : block chkG 576 64 = true := by decide +kernel
theorem chkG_640 : block chkG 640 64 = true := by decide +kernel
theorem chkG_704 : block chkG 704 64 = true := by decide +kernel
end C32
