module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq62_0 : block (chkS 62) 0 64 = true := by decide +kernel
theorem sq62_64 : block (chkS 62) 64 64 = true := by decide +kernel
theorem done62 : ∀ t < 32*height (gen 62), chkS 62 t = true := by
  have he : 32*height (gen 62) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 62 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 62) 0 64 sq62_0 t hl hh) (fun t hl hh => spanCheck (chkS 62) 64 64 sq62_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq63_0 : block (chkS 63) 0 64 = true := by decide +kernel
theorem sq63_64 : block (chkS 63) 64 64 = true := by decide +kernel
theorem done63 : ∀ t < 32*height (gen 63), chkS 63 t = true := by
  have he : 32*height (gen 63) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 63 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 63) 0 64 sq63_0 t hl hh) (fun t hl hh => spanCheck (chkS 63) 64 64 sq63_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq64_0 : block (chkS 64) 0 64 = true := by decide +kernel
theorem sq64_64 : block (chkS 64) 64 64 = true := by decide +kernel
theorem done64 : ∀ t < 32*height (gen 64), chkS 64 t = true := by
  have he : 32*height (gen 64) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 64 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 64) 0 64 sq64_0 t hl hh) (fun t hl hh => spanCheck (chkS 64) 64 64 sq64_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq65_0 : block (chkS 65) 0 64 = true := by decide +kernel
theorem sq65_64 : block (chkS 65) 64 64 = true := by decide +kernel
theorem done65 : ∀ t < 32*height (gen 65), chkS 65 t = true := by
  have he : 32*height (gen 65) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 65 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 65) 0 64 sq65_0 t hl hh) (fun t hl hh => spanCheck (chkS 65) 64 64 sq65_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq66_0 : block (chkS 66) 0 64 = true := by decide +kernel
theorem sq66_64 : block (chkS 66) 64 64 = true := by decide +kernel
theorem done66 : ∀ t < 32*height (gen 66), chkS 66 t = true := by
  have he : 32*height (gen 66) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 66 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 66) 0 64 sq66_0 t hl hh) (fun t hl hh => spanCheck (chkS 66) 64 64 sq66_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
