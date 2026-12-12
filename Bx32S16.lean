module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq84_0 : block (chkS 84) 0 64 = true := by decide +kernel
theorem sq84_64 : block (chkS 84) 64 64 = true := by decide +kernel
theorem sq84_128 : block (chkS 84) 128 64 = true := by decide +kernel
theorem sq84_192 : block (chkS 84) 192 64 = true := by decide +kernel
theorem done84 : ∀ t < 32*height (gen 84), chkS 84 t = true := by
  have he : 32*height (gen 84) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 84 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 84) 0 64 sq84_0 t hl hh) (fun t hl hh => spanCheck (chkS 84) 64 64 sq84_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 84) 128 64 sq84_128 t hl hh) (fun t hl hh => spanCheck (chkS 84) 192 64 sq84_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq85_0 : block (chkS 85) 0 64 = true := by decide +kernel
theorem sq85_64 : block (chkS 85) 64 64 = true := by decide +kernel
theorem sq85_128 : block (chkS 85) 128 64 = true := by decide +kernel
theorem sq85_192 : block (chkS 85) 192 64 = true := by decide +kernel
theorem done85 : ∀ t < 32*height (gen 85), chkS 85 t = true := by
  have he : 32*height (gen 85) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 85 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 85) 0 64 sq85_0 t hl hh) (fun t hl hh => spanCheck (chkS 85) 64 64 sq85_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 85) 128 64 sq85_128 t hl hh) (fun t hl hh => spanCheck (chkS 85) 192 64 sq85_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
