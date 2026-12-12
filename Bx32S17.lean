module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq86_0 : block (chkS 86) 0 64 = true := by decide +kernel
theorem sq86_64 : block (chkS 86) 64 64 = true := by decide +kernel
theorem sq86_128 : block (chkS 86) 128 64 = true := by decide +kernel
theorem sq86_192 : block (chkS 86) 192 64 = true := by decide +kernel
theorem done86 : ∀ t < 32*height (gen 86), chkS 86 t = true := by
  have he : 32*height (gen 86) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 86 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 86) 0 64 sq86_0 t hl hh) (fun t hl hh => spanCheck (chkS 86) 64 64 sq86_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 86) 128 64 sq86_128 t hl hh) (fun t hl hh => spanCheck (chkS 86) 192 64 sq86_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq87_0 : block (chkS 87) 0 64 = true := by decide +kernel
theorem sq87_64 : block (chkS 87) 64 64 = true := by decide +kernel
theorem sq87_128 : block (chkS 87) 128 64 = true := by decide +kernel
theorem sq87_192 : block (chkS 87) 192 64 = true := by decide +kernel
theorem done87 : ∀ t < 32*height (gen 87), chkS 87 t = true := by
  have he : 32*height (gen 87) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 87 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 87) 0 64 sq87_0 t hl hh) (fun t hl hh => spanCheck (chkS 87) 64 64 sq87_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 87) 128 64 sq87_128 t hl hh) (fun t hl hh => spanCheck (chkS 87) 192 64 sq87_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
