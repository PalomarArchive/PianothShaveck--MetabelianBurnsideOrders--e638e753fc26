module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq67_0 : block (chkS 67) 0 64 = true := by decide +kernel
theorem sq67_64 : block (chkS 67) 64 64 = true := by decide +kernel
theorem done67 : ∀ t < 32*height (gen 67), chkS 67 t = true := by
  have he : 32*height (gen 67) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 67 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 67) 0 64 sq67_0 t hl hh) (fun t hl hh => spanCheck (chkS 67) 64 64 sq67_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq68_0 : block (chkS 68) 0 64 = true := by decide +kernel
theorem sq68_64 : block (chkS 68) 64 64 = true := by decide +kernel
theorem done68 : ∀ t < 32*height (gen 68), chkS 68 t = true := by
  have he : 32*height (gen 68) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 68 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 68) 0 64 sq68_0 t hl hh) (fun t hl hh => spanCheck (chkS 68) 64 64 sq68_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq69_0 : block (chkS 69) 0 64 = true := by decide +kernel
theorem sq69_64 : block (chkS 69) 64 64 = true := by decide +kernel
theorem done69 : ∀ t < 32*height (gen 69), chkS 69 t = true := by
  have he : 32*height (gen 69) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 69 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 69) 0 64 sq69_0 t hl hh) (fun t hl hh => spanCheck (chkS 69) 64 64 sq69_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq70_0 : block (chkS 70) 0 64 = true := by decide +kernel
theorem sq70_64 : block (chkS 70) 64 64 = true := by decide +kernel
theorem done70 : ∀ t < 32*height (gen 70), chkS 70 t = true := by
  have he : 32*height (gen 70) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 70 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 70) 0 64 sq70_0 t hl hh) (fun t hl hh => spanCheck (chkS 70) 64 64 sq70_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq71_0 : block (chkS 71) 0 64 = true := by decide +kernel
theorem sq71_64 : block (chkS 71) 64 64 = true := by decide +kernel
theorem done71 : ∀ t < 32*height (gen 71), chkS 71 t = true := by
  have he : 32*height (gen 71) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 71 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 71) 0 64 sq71_0 t hl hh) (fun t hl hh => spanCheck (chkS 71) 64 64 sq71_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
