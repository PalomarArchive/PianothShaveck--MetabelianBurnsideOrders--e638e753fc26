module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq80_0 : block (chkS 80) 0 64 = true := by decide +kernel
theorem sq80_64 : block (chkS 80) 64 64 = true := by decide +kernel
theorem sq80_128 : block (chkS 80) 128 64 = true := by decide +kernel
theorem sq80_192 : block (chkS 80) 192 64 = true := by decide +kernel
theorem done80 : ∀ t < 32*height (gen 80), chkS 80 t = true := by
  have he : 32*height (gen 80) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 80 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 80) 0 64 sq80_0 t hl hh) (fun t hl hh => spanCheck (chkS 80) 64 64 sq80_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 80) 128 64 sq80_128 t hl hh) (fun t hl hh => spanCheck (chkS 80) 192 64 sq80_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq81_0 : block (chkS 81) 0 64 = true := by decide +kernel
theorem sq81_64 : block (chkS 81) 64 64 = true := by decide +kernel
theorem sq81_128 : block (chkS 81) 128 64 = true := by decide +kernel
theorem sq81_192 : block (chkS 81) 192 64 = true := by decide +kernel
theorem done81 : ∀ t < 32*height (gen 81), chkS 81 t = true := by
  have he : 32*height (gen 81) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 81 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 81) 0 64 sq81_0 t hl hh) (fun t hl hh => spanCheck (chkS 81) 64 64 sq81_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 81) 128 64 sq81_128 t hl hh) (fun t hl hh => spanCheck (chkS 81) 192 64 sq81_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
