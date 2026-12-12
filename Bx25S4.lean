module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq28_0 : block (chkS 28) 0 62 = true := by decide +kernel
theorem sq28_62 : block (chkS 28) 62 63 = true := by decide +kernel
theorem done28 : ∀ t < 25*height (gen 28), chkS 28 t = true := by
  have he : 25*height (gen 28) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 28 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 28) 0 62 sq28_0 t hl hh) (fun t hl hh => spanCheck (chkS 28) 62 63 sq28_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq29_0 : block (chkS 29) 0 62 = true := by decide +kernel
theorem sq29_62 : block (chkS 29) 62 63 = true := by decide +kernel
theorem done29 : ∀ t < 25*height (gen 29), chkS 29 t = true := by
  have he : 25*height (gen 29) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 29 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 29) 0 62 sq29_0 t hl hh) (fun t hl hh => spanCheck (chkS 29) 62 63 sq29_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq30_0 : block (chkS 30) 0 62 = true := by decide +kernel
theorem sq30_62 : block (chkS 30) 62 63 = true := by decide +kernel
theorem done30 : ∀ t < 25*height (gen 30), chkS 30 t = true := by
  have he : 25*height (gen 30) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 30 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 30) 0 62 sq30_0 t hl hh) (fun t hl hh => spanCheck (chkS 30) 62 63 sq30_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq31_0 : block (chkS 31) 0 62 = true := by decide +kernel
theorem sq31_62 : block (chkS 31) 62 63 = true := by decide +kernel
theorem done31 : ∀ t < 25*height (gen 31), chkS 31 t = true := by
  have he : 25*height (gen 31) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 31 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 31) 0 62 sq31_0 t hl hh) (fun t hl hh => spanCheck (chkS 31) 62 63 sq31_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq32_0 : block (chkS 32) 0 62 = true := by decide +kernel
theorem sq32_62 : block (chkS 32) 62 63 = true := by decide +kernel
theorem done32 : ∀ t < 25*height (gen 32), chkS 32 t = true := by
  have he : 25*height (gen 32) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 32 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 32) 0 62 sq32_0 t hl hh) (fun t hl hh => spanCheck (chkS 32) 62 63 sq32_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C25
