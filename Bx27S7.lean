module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq44_0 : block (chkS 44) 0 40 = true := by decide +kernel
theorem sq44_40 : block (chkS 44) 40 41 = true := by decide +kernel
theorem done44 : ∀ t < 27*height (gen 44), chkS 44 t = true := by
  have he : 27*height (gen 44) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 44 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 44) 0 40 sq44_0 t hl hh) (fun t hl hh => spanCheck (chkS 44) 40 41 sq44_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq45_0 : block (chkS 45) 0 40 = true := by decide +kernel
theorem sq45_40 : block (chkS 45) 40 41 = true := by decide +kernel
theorem done45 : ∀ t < 27*height (gen 45), chkS 45 t = true := by
  have he : 27*height (gen 45) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 45 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 45) 0 40 sq45_0 t hl hh) (fun t hl hh => spanCheck (chkS 45) 40 41 sq45_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq46_0 : block (chkS 46) 0 60 = true := by decide +kernel
theorem sq46_60 : block (chkS 46) 60 61 = true := by decide +kernel
theorem sq46_121 : block (chkS 46) 121 61 = true := by decide +kernel
theorem sq46_182 : block (chkS 46) 182 61 = true := by decide +kernel
theorem done46 : ∀ t < 27*height (gen 46), chkS 46 t = true := by
  have he : 27*height (gen 46) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 46 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 46) 0 60 sq46_0 t hl hh) (fun t hl hh => spanCheck (chkS 46) 60 61 sq46_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 46) 121 61 sq46_121 t hl hh) (fun t hl hh => spanCheck (chkS 46) 182 61 sq46_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
