module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkR_960 : block chkR 960 8 = true := by decide +kernel
theorem chkR_968 : block chkR 968 8 = true := by decide +kernel
theorem chkR_976 : block chkR 976 8 = true := by decide +kernel
theorem chkR_984 : block chkR 984 8 = true := by decide +kernel
theorem chkR_992 : block chkR 992 8 = true := by decide +kernel
theorem chkR_1000 : block chkR 1000 8 = true := by decide +kernel
theorem chkR_1008 : block chkR 1008 8 = true := by decide +kernel
theorem chkR_1016 : block chkR 1016 8 = true := by decide +kernel
end C32
