module
public import Tests

@[expose] public section
namespace Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem chkL_0 : block chkL 0 2 = true := by decide +kernel
theorem chkL_2 : block chkL 2 2 = true := by decide +kernel
theorem chkL_4 : block chkL 4 2 = true := by decide +kernel
theorem chkL_6 : block chkL 6 2 = true := by decide +kernel
theorem chkL_8 : block chkL 8 2 = true := by decide +kernel
theorem chkL_10 : block chkL 10 2 = true := by decide +kernel
theorem chkL_12 : block chkL 12 2 = true := by decide +kernel
theorem chkL_14 : block chkL 14 2 = true := by decide +kernel
theorem chkL_16 : block chkL 16 2 = true := by decide +kernel
theorem chkL_18 : block chkL 18 2 = true := by decide +kernel
theorem chkL_20 : block chkL 20 2 = true := by decide +kernel
theorem chkL_22 : block chkL 22 2 = true := by decide +kernel
theorem chkL_24 : block chkL 24 2 = true := by decide +kernel
theorem chkL_26 : block chkL 26 2 = true := by decide +kernel
theorem chkL_28 : block chkL 28 2 = true := by decide +kernel
theorem chkL_30 : block chkL 30 2 = true := by decide +kernel
theorem chkL_32 : block chkL 32 2 = true := by decide +kernel
theorem chkL_34 : block chkL 34 2 = true := by decide +kernel
theorem chkL_36 : block chkL 36 2 = true := by decide +kernel
theorem chkL_38 : block chkL 38 2 = true := by decide +kernel
theorem chkL_40 : block chkL 40 2 = true := by decide +kernel
theorem chkL_42 : block chkL 42 2 = true := by decide +kernel
theorem chkL_44 : block chkL 44 2 = true := by decide +kernel
theorem chkL_ok (i : Nat) (hi : i < 46) : chkL i = true := by
  by_cases h : i < 2
  · exact spanCheck chkL 0 2 chkL_0 i (by omega) h
  by_cases h : i < 4
  · exact spanCheck chkL 2 2 chkL_2 i (by omega) h
  by_cases h : i < 6
  · exact spanCheck chkL 4 2 chkL_4 i (by omega) h
  by_cases h : i < 8
  · exact spanCheck chkL 6 2 chkL_6 i (by omega) h
  by_cases h : i < 10
  · exact spanCheck chkL 8 2 chkL_8 i (by omega) h
  by_cases h : i < 12
  · exact spanCheck chkL 10 2 chkL_10 i (by omega) h
  by_cases h : i < 14
  · exact spanCheck chkL 12 2 chkL_12 i (by omega) h
  by_cases h : i < 16
  · exact spanCheck chkL 14 2 chkL_14 i (by omega) h
  by_cases h : i < 18
  · exact spanCheck chkL 16 2 chkL_16 i (by omega) h
  by_cases h : i < 20
  · exact spanCheck chkL 18 2 chkL_18 i (by omega) h
  by_cases h : i < 22
  · exact spanCheck chkL 20 2 chkL_20 i (by omega) h
  by_cases h : i < 24
  · exact spanCheck chkL 22 2 chkL_22 i (by omega) h
  by_cases h : i < 26
  · exact spanCheck chkL 24 2 chkL_24 i (by omega) h
  by_cases h : i < 28
  · exact spanCheck chkL 26 2 chkL_26 i (by omega) h
  by_cases h : i < 30
  · exact spanCheck chkL 28 2 chkL_28 i (by omega) h
  by_cases h : i < 32
  · exact spanCheck chkL 30 2 chkL_30 i (by omega) h
  by_cases h : i < 34
  · exact spanCheck chkL 32 2 chkL_32 i (by omega) h
  by_cases h : i < 36
  · exact spanCheck chkL 34 2 chkL_34 i (by omega) h
  by_cases h : i < 38
  · exact spanCheck chkL 36 2 chkL_36 i (by omega) h
  by_cases h : i < 40
  · exact spanCheck chkL 38 2 chkL_38 i (by omega) h
  by_cases h : i < 42
  · exact spanCheck chkL 40 2 chkL_40 i (by omega) h
  by_cases h : i < 44
  · exact spanCheck chkL 42 2 chkL_42 i (by omega) h
  by_cases h : i < 46
  · exact spanCheck chkL 44 2 chkL_44 i (by omega) h
  contradiction
end Cert
