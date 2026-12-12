module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq27_0 : block (chkS 27) 0 27 = true := by decide +kernel
theorem done27 : ∀ t < 27*height (gen 27), chkS 27 t = true := by
  have he : 27*height (gen 27) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 27 t = true := (fun t hl hh => spanCheck (chkS 27) 0 27 sq27_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq28_0 : block (chkS 28) 0 27 = true := by decide +kernel
theorem done28 : ∀ t < 27*height (gen 28), chkS 28 t = true := by
  have he : 27*height (gen 28) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 28 t = true := (fun t hl hh => spanCheck (chkS 28) 0 27 sq28_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq29_0 : block (chkS 29) 0 27 = true := by decide +kernel
theorem done29 : ∀ t < 27*height (gen 29), chkS 29 t = true := by
  have he : 27*height (gen 29) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 29 t = true := (fun t hl hh => spanCheck (chkS 29) 0 27 sq29_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq30_0 : block (chkS 30) 0 27 = true := by decide +kernel
theorem done30 : ∀ t < 27*height (gen 30), chkS 30 t = true := by
  have he : 27*height (gen 30) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 30 t = true := (fun t hl hh => spanCheck (chkS 30) 0 27 sq30_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq31_0 : block (chkS 31) 0 40 = true := by decide +kernel
theorem sq31_40 : block (chkS 31) 40 41 = true := by decide +kernel
theorem done31 : ∀ t < 27*height (gen 31), chkS 31 t = true := by
  have he : 27*height (gen 31) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 31 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 31) 0 40 sq31_0 t hl hh) (fun t hl hh => spanCheck (chkS 31) 40 41 sq31_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq32_0 : block (chkS 32) 0 40 = true := by decide +kernel
theorem sq32_40 : block (chkS 32) 40 41 = true := by decide +kernel
theorem done32 : ∀ t < 27*height (gen 32), chkS 32 t = true := by
  have he : 27*height (gen 32) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 32 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 32) 0 40 sq32_0 t hl hh) (fun t hl hh => spanCheck (chkS 32) 40 41 sq32_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq33_0 : block (chkS 33) 0 40 = true := by decide +kernel
theorem sq33_40 : block (chkS 33) 40 41 = true := by decide +kernel
theorem done33 : ∀ t < 27*height (gen 33), chkS 33 t = true := by
  have he : 27*height (gen 33) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 33 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 33) 0 40 sq33_0 t hl hh) (fun t hl hh => spanCheck (chkS 33) 40 41 sq33_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq34_0 : block (chkS 34) 0 40 = true := by decide +kernel
theorem sq34_40 : block (chkS 34) 40 41 = true := by decide +kernel
theorem done34 : ∀ t < 27*height (gen 34), chkS 34 t = true := by
  have he : 27*height (gen 34) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 34 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 34) 0 40 sq34_0 t hl hh) (fun t hl hh => spanCheck (chkS 34) 40 41 sq34_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq35_0 : block (chkS 35) 0 40 = true := by decide +kernel
theorem sq35_40 : block (chkS 35) 40 41 = true := by decide +kernel
theorem done35 : ∀ t < 27*height (gen 35), chkS 35 t = true := by
  have he : 27*height (gen 35) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 35 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 35) 0 40 sq35_0 t hl hh) (fun t hl hh => spanCheck (chkS 35) 40 41 sq35_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq36_0 : block (chkS 36) 0 40 = true := by decide +kernel
theorem sq36_40 : block (chkS 36) 40 41 = true := by decide +kernel
theorem done36 : ∀ t < 27*height (gen 36), chkS 36 t = true := by
  have he : 27*height (gen 36) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 36 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 36) 0 40 sq36_0 t hl hh) (fun t hl hh => spanCheck (chkS 36) 40 41 sq36_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
