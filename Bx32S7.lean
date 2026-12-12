module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq26_0 : block (chkS 26) 0 32 = true := by decide +kernel
theorem done26 : ∀ t < 32*height (gen 26), chkS 26 t = true := by
  have he : 32*height (gen 26) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 26 t = true := (fun t hl hh => spanCheck (chkS 26) 0 32 sq26_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq27_0 : block (chkS 27) 0 32 = true := by decide +kernel
theorem done27 : ∀ t < 32*height (gen 27), chkS 27 t = true := by
  have he : 32*height (gen 27) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 27 t = true := (fun t hl hh => spanCheck (chkS 27) 0 32 sq27_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq28_0 : block (chkS 28) 0 32 = true := by decide +kernel
theorem done28 : ∀ t < 32*height (gen 28), chkS 28 t = true := by
  have he : 32*height (gen 28) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 28 t = true := (fun t hl hh => spanCheck (chkS 28) 0 32 sq28_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq29_0 : block (chkS 29) 0 32 = true := by decide +kernel
theorem done29 : ∀ t < 32*height (gen 29), chkS 29 t = true := by
  have he : 32*height (gen 29) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 29 t = true := (fun t hl hh => spanCheck (chkS 29) 0 32 sq29_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq30_0 : block (chkS 30) 0 32 = true := by decide +kernel
theorem done30 : ∀ t < 32*height (gen 30), chkS 30 t = true := by
  have he : 32*height (gen 30) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 30 t = true := (fun t hl hh => spanCheck (chkS 30) 0 32 sq30_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq31_0 : block (chkS 31) 0 32 = true := by decide +kernel
theorem done31 : ∀ t < 32*height (gen 31), chkS 31 t = true := by
  have he : 32*height (gen 31) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 31 t = true := (fun t hl hh => spanCheck (chkS 31) 0 32 sq31_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq32_0 : block (chkS 32) 0 32 = true := by decide +kernel
theorem done32 : ∀ t < 32*height (gen 32), chkS 32 t = true := by
  have he : 32*height (gen 32) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 32 t = true := (fun t hl hh => spanCheck (chkS 32) 0 32 sq32_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq33_0 : block (chkS 33) 0 32 = true := by decide +kernel
theorem done33 : ∀ t < 32*height (gen 33), chkS 33 t = true := by
  have he : 32*height (gen 33) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 33 t = true := (fun t hl hh => spanCheck (chkS 33) 0 32 sq33_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq34_0 : block (chkS 34) 0 32 = true := by decide +kernel
theorem done34 : ∀ t < 32*height (gen 34), chkS 34 t = true := by
  have he : 32*height (gen 34) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 34 t = true := (fun t hl hh => spanCheck (chkS 34) 0 32 sq34_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq35_0 : block (chkS 35) 0 32 = true := by decide +kernel
theorem done35 : ∀ t < 32*height (gen 35), chkS 35 t = true := by
  have he : 32*height (gen 35) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 35 t = true := (fun t hl hh => spanCheck (chkS 35) 0 32 sq35_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq36_0 : block (chkS 36) 0 32 = true := by decide +kernel
theorem done36 : ∀ t < 32*height (gen 36), chkS 36 t = true := by
  have he : 32*height (gen 36) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 36 t = true := (fun t hl hh => spanCheck (chkS 36) 0 32 sq36_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq37_0 : block (chkS 37) 0 32 = true := by decide +kernel
theorem done37 : ∀ t < 32*height (gen 37), chkS 37 t = true := by
  have he : 32*height (gen 37) = 32 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 32 → chkS 37 t = true := (fun t hl hh => spanCheck (chkS 37) 0 32 sq37_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq38_0 : block (chkS 38) 0 64 = true := by decide +kernel
theorem done38 : ∀ t < 32*height (gen 38), chkS 38 t = true := by
  have he : 32*height (gen 38) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 38 t = true := (fun t hl hh => spanCheck (chkS 38) 0 64 sq38_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq39_0 : block (chkS 39) 0 64 = true := by decide +kernel
theorem done39 : ∀ t < 32*height (gen 39), chkS 39 t = true := by
  have he : 32*height (gen 39) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 39 t = true := (fun t hl hh => spanCheck (chkS 39) 0 64 sq39_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq40_0 : block (chkS 40) 0 64 = true := by decide +kernel
theorem done40 : ∀ t < 32*height (gen 40), chkS 40 t = true := by
  have he : 32*height (gen 40) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 40 t = true := (fun t hl hh => spanCheck (chkS 40) 0 64 sq40_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq41_0 : block (chkS 41) 0 64 = true := by decide +kernel
theorem done41 : ∀ t < 32*height (gen 41), chkS 41 t = true := by
  have he : 32*height (gen 41) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 41 t = true := (fun t hl hh => spanCheck (chkS 41) 0 64 sq41_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
