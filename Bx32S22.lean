module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq92_0 : block (chkS 92) 0 64 = true := by decide +kernel
theorem sq92_64 : block (chkS 92) 64 64 = true := by decide +kernel
theorem sq92_128 : block (chkS 92) 128 64 = true := by decide +kernel
theorem sq92_192 : block (chkS 92) 192 64 = true := by decide +kernel
theorem sq92_256 : block (chkS 92) 256 64 = true := by decide +kernel
theorem sq92_320 : block (chkS 92) 320 64 = true := by decide +kernel
theorem sq92_384 : block (chkS 92) 384 64 = true := by decide +kernel
theorem sq92_448 : block (chkS 92) 448 64 = true := by decide +kernel
theorem done92 : ∀ t < 32*height (gen 92), chkS 92 t = true := by
  have he : 32*height (gen 92) = 512 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 512 → chkS 92 t = true := (joint _ 0 256 512 (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 92) 0 64 sq92_0 t hl hh) (fun t hl hh => spanCheck (chkS 92) 64 64 sq92_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 92) 128 64 sq92_128 t hl hh) (fun t hl hh => spanCheck (chkS 92) 192 64 sq92_192 t hl hh))) (joint _ 256 384 512 (joint _ 256 320 384 (fun t hl hh => spanCheck (chkS 92) 256 64 sq92_256 t hl hh) (fun t hl hh => spanCheck (chkS 92) 320 64 sq92_320 t hl hh)) (joint _ 384 448 512 (fun t hl hh => spanCheck (chkS 92) 384 64 sq92_384 t hl hh) (fun t hl hh => spanCheck (chkS 92) 448 64 sq92_448 t hl hh))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
