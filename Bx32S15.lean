module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq82_0 : block (chkS 82) 0 64 = true := by decide +kernel
theorem sq82_64 : block (chkS 82) 64 64 = true := by decide +kernel
theorem sq82_128 : block (chkS 82) 128 64 = true := by decide +kernel
theorem sq82_192 : block (chkS 82) 192 64 = true := by decide +kernel
theorem done82 : ∀ t < 32*height (gen 82), chkS 82 t = true := by
  have he : 32*height (gen 82) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 82 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 82) 0 64 sq82_0 t hl hh) (fun t hl hh => spanCheck (chkS 82) 64 64 sq82_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 82) 128 64 sq82_128 t hl hh) (fun t hl hh => spanCheck (chkS 82) 192 64 sq82_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq83_0 : block (chkS 83) 0 64 = true := by decide +kernel
theorem sq83_64 : block (chkS 83) 64 64 = true := by decide +kernel
theorem sq83_128 : block (chkS 83) 128 64 = true := by decide +kernel
theorem sq83_192 : block (chkS 83) 192 64 = true := by decide +kernel
theorem done83 : ∀ t < 32*height (gen 83), chkS 83 t = true := by
  have he : 32*height (gen 83) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 83 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 83) 0 64 sq83_0 t hl hh) (fun t hl hh => spanCheck (chkS 83) 64 64 sq83_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 83) 128 64 sq83_128 t hl hh) (fun t hl hh => spanCheck (chkS 83) 192 64 sq83_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
