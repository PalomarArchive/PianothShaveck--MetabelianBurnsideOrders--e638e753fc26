module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq37_0 : block (chkS 37) 0 40 = true := by decide +kernel
theorem sq37_40 : block (chkS 37) 40 41 = true := by decide +kernel
theorem done37 : ∀ t < 27*height (gen 37), chkS 37 t = true := by
  have he : 27*height (gen 37) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 37 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 37) 0 40 sq37_0 t hl hh) (fun t hl hh => spanCheck (chkS 37) 40 41 sq37_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq38_0 : block (chkS 38) 0 40 = true := by decide +kernel
theorem sq38_40 : block (chkS 38) 40 41 = true := by decide +kernel
theorem done38 : ∀ t < 27*height (gen 38), chkS 38 t = true := by
  have he : 27*height (gen 38) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 38 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 38) 0 40 sq38_0 t hl hh) (fun t hl hh => spanCheck (chkS 38) 40 41 sq38_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq39_0 : block (chkS 39) 0 40 = true := by decide +kernel
theorem sq39_40 : block (chkS 39) 40 41 = true := by decide +kernel
theorem done39 : ∀ t < 27*height (gen 39), chkS 39 t = true := by
  have he : 27*height (gen 39) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 39 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 39) 0 40 sq39_0 t hl hh) (fun t hl hh => spanCheck (chkS 39) 40 41 sq39_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq40_0 : block (chkS 40) 0 40 = true := by decide +kernel
theorem sq40_40 : block (chkS 40) 40 41 = true := by decide +kernel
theorem done40 : ∀ t < 27*height (gen 40), chkS 40 t = true := by
  have he : 27*height (gen 40) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 40 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 40) 0 40 sq40_0 t hl hh) (fun t hl hh => spanCheck (chkS 40) 40 41 sq40_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq41_0 : block (chkS 41) 0 40 = true := by decide +kernel
theorem sq41_40 : block (chkS 41) 40 41 = true := by decide +kernel
theorem done41 : ∀ t < 27*height (gen 41), chkS 41 t = true := by
  have he : 27*height (gen 41) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 41 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 41) 0 40 sq41_0 t hl hh) (fun t hl hh => spanCheck (chkS 41) 40 41 sq41_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq42_0 : block (chkS 42) 0 40 = true := by decide +kernel
theorem sq42_40 : block (chkS 42) 40 41 = true := by decide +kernel
theorem done42 : ∀ t < 27*height (gen 42), chkS 42 t = true := by
  have he : 27*height (gen 42) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 42 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 42) 0 40 sq42_0 t hl hh) (fun t hl hh => spanCheck (chkS 42) 40 41 sq42_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq43_0 : block (chkS 43) 0 40 = true := by decide +kernel
theorem sq43_40 : block (chkS 43) 40 41 = true := by decide +kernel
theorem done43 : ∀ t < 27*height (gen 43), chkS 43 t = true := by
  have he : 27*height (gen 43) = 81 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 81 → chkS 43 t = true := (joint _ 0 40 81 (fun t hl hh => spanCheck (chkS 43) 0 40 sq43_0 t hl hh) (fun t hl hh => spanCheck (chkS 43) 40 41 sq43_40 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
