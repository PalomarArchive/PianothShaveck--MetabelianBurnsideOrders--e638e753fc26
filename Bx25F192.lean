module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem chkF_192 : block chkF 192 16 = true := by decide +kernel
theorem chkF_208 : block chkF 208 16 = true := by decide +kernel
theorem chkF_224 : block chkF 224 16 = true := by decide +kernel
theorem chkF_240 : block chkF 240 16 = true := by decide +kernel
theorem chkF_256 : block chkF 256 16 = true := by decide +kernel
theorem chkF_272 : block chkF 272 16 = true := by decide +kernel
theorem chkF_288 : block chkF 288 16 = true := by decide +kernel
theorem chkF_304 : block chkF 304 16 = true := by decide +kernel
theorem chkF_320 : block chkF 320 16 = true := by decide +kernel
theorem chkF_336 : block chkF 336 16 = true := by decide +kernel
theorem chkF_352 : block chkF 352 16 = true := by decide +kernel
theorem chkF_368 : block chkF 368 16 = true := by decide +kernel
end C25
