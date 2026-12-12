module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq47_0 : block (chkS 47) 0 60 = true := by decide +kernel
theorem sq47_60 : block (chkS 47) 60 61 = true := by decide +kernel
theorem sq47_121 : block (chkS 47) 121 61 = true := by decide +kernel
theorem sq47_182 : block (chkS 47) 182 61 = true := by decide +kernel
theorem done47 : ∀ t < 27*height (gen 47), chkS 47 t = true := by
  have he : 27*height (gen 47) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 47 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 47) 0 60 sq47_0 t hl hh) (fun t hl hh => spanCheck (chkS 47) 60 61 sq47_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 47) 121 61 sq47_121 t hl hh) (fun t hl hh => spanCheck (chkS 47) 182 61 sq47_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq48_0 : block (chkS 48) 0 60 = true := by decide +kernel
theorem sq48_60 : block (chkS 48) 60 61 = true := by decide +kernel
theorem sq48_121 : block (chkS 48) 121 61 = true := by decide +kernel
theorem sq48_182 : block (chkS 48) 182 61 = true := by decide +kernel
theorem done48 : ∀ t < 27*height (gen 48), chkS 48 t = true := by
  have he : 27*height (gen 48) = 243 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 243 → chkS 48 t = true := (joint _ 0 121 243 (joint _ 0 60 121 (fun t hl hh => spanCheck (chkS 48) 0 60 sq48_0 t hl hh) (fun t hl hh => spanCheck (chkS 48) 60 61 sq48_60 t hl hh)) (joint _ 121 182 243 (fun t hl hh => spanCheck (chkS 48) 121 61 sq48_121 t hl hh) (fun t hl hh => spanCheck (chkS 48) 182 61 sq48_182 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
