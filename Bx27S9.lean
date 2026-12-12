module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq49_0 : block (chkS 49) 0 60 = true := by decide +kernel
theorem sq49_60 : block (chkS 49) 60 61 = true := by decide +kernel
theorem sq49_121 : block (chkS 49) 121 61 = true := by decide +kernel
theorem sq49_182 : block (chkS 49) 182 61 = true := by decide +kernel
theorem done49 : ∀ t < 27*height (gen 49), chkS 49 t = true := by
  have he : 27*height (gen 49) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 49 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 49) 0 60 sq49_0 t hl hh) (fun t hl hh => spanCheck (chkS 49) 60 61 sq49_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 49) 121 61 sq49_121 t hl hh) (fun t hl hh => spanCheck (chkS 49) 182 61 sq49_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq50_0 : block (chkS 50) 0 60 = true := by decide +kernel
theorem sq50_60 : block (chkS 50) 60 61 = true := by decide +kernel
theorem sq50_121 : block (chkS 50) 121 61 = true := by decide +kernel
theorem sq50_182 : block (chkS 50) 182 61 = true := by decide +kernel
theorem done50 : ∀ t < 27*height (gen 50), chkS 50 t = true := by
  have he : 27*height (gen 50) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 50 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 50) 0 60 sq50_0 t hl hh) (fun t hl hh => spanCheck (chkS 50) 60 61 sq50_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 50) 121 61 sq50_121 t hl hh) (fun t hl hh => spanCheck (chkS 50) 182 61 sq50_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
