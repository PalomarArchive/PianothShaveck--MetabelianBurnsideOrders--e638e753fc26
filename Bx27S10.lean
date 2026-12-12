module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq51_0 : block (chkS 51) 0 60 = true := by decide +kernel
theorem sq51_60 : block (chkS 51) 60 61 = true := by decide +kernel
theorem sq51_121 : block (chkS 51) 121 61 = true := by decide +kernel
theorem sq51_182 : block (chkS 51) 182 61 = true := by decide +kernel
theorem done51 : ∀ t < 27*height (gen 51), chkS 51 t = true := by
  have he : 27*height (gen 51) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 51 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 51) 0 60 sq51_0 t hl hh) (fun t hl hh => spanCheck (chkS 51) 60 61 sq51_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 51) 121 61 sq51_121 t hl hh) (fun t hl hh => spanCheck (chkS 51) 182 61 sq51_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq52_0 : block (chkS 52) 0 60 = true := by decide +kernel
theorem sq52_60 : block (chkS 52) 60 61 = true := by decide +kernel
theorem sq52_121 : block (chkS 52) 121 61 = true := by decide +kernel
theorem sq52_182 : block (chkS 52) 182 61 = true := by decide +kernel
theorem done52 : ∀ t < 27*height (gen 52), chkS 52 t = true := by
  have he : 27*height (gen 52) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 52 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 52) 0 60 sq52_0 t hl hh) (fun t hl hh => spanCheck (chkS 52) 60 61 sq52_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 52) 121 61 sq52_121 t hl hh) (fun t hl hh => spanCheck (chkS 52) 182 61 sq52_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
