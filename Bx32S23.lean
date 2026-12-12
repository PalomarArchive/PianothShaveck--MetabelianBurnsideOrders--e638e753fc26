module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq93_0 : block (chkS 93) 0 64 = true := by decide +kernel
theorem sq93_64 : block (chkS 93) 64 64 = true := by decide +kernel
theorem sq93_128 : block (chkS 93) 128 64 = true := by decide +kernel
theorem sq93_192 : block (chkS 93) 192 64 = true := by decide +kernel
theorem sq93_256 : block (chkS 93) 256 64 = true := by decide +kernel
theorem sq93_320 : block (chkS 93) 320 64 = true := by decide +kernel
theorem sq93_384 : block (chkS 93) 384 64 = true := by decide +kernel
theorem sq93_448 : block (chkS 93) 448 64 = true := by decide +kernel
theorem done93 : ∀ t < 32*height (gen 93), chkS 93 t = true := by
  have he : 32*height (gen 93) = 512 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 512 → chkS 93 t = true := (joint _ 0 256 512 (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 93) 0 64 sq93_0 t hl hh) (fun t hl hh => spanCheck (chkS 93) 64 64 sq93_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 93) 128 64 sq93_128 t hl hh) (fun t hl hh => spanCheck (chkS 93) 192 64 sq93_192 t hl hh))) (joint _ 256 384 512 (joint _ 256 320 384 (fun t hl hh => spanCheck (chkS 93) 256 64 sq93_256 t hl hh) (fun t hl hh => spanCheck (chkS 93) 320 64 sq93_320 t hl hh)) (joint _ 384 448 512 (fun t hl hh => spanCheck (chkS 93) 384 64 sq93_384 t hl hh) (fun t hl hh => spanCheck (chkS 93) 448 64 sq93_448 t hl hh))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
