module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq52_0 : block (chkS 52) 0 64 = true := by decide +kernel
theorem done52 : ∀ t < 32*height (gen 52), chkS 52 t = true := by
  have he : 32*height (gen 52) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 52 t = true := (fun t hl hh => spanCheck (chkS 52) 0 64 sq52_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq53_0 : block (chkS 53) 0 64 = true := by decide +kernel
theorem done53 : ∀ t < 32*height (gen 53), chkS 53 t = true := by
  have he : 32*height (gen 53) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 53 t = true := (fun t hl hh => spanCheck (chkS 53) 0 64 sq53_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq54_0 : block (chkS 54) 0 64 = true := by decide +kernel
theorem done54 : ∀ t < 32*height (gen 54), chkS 54 t = true := by
  have he : 32*height (gen 54) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 54 t = true := (fun t hl hh => spanCheck (chkS 54) 0 64 sq54_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq55_0 : block (chkS 55) 0 64 = true := by decide +kernel
theorem done55 : ∀ t < 32*height (gen 55), chkS 55 t = true := by
  have he : 32*height (gen 55) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 55 t = true := (fun t hl hh => spanCheck (chkS 55) 0 64 sq55_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq56_0 : block (chkS 56) 0 64 = true := by decide +kernel
theorem done56 : ∀ t < 32*height (gen 56), chkS 56 t = true := by
  have he : 32*height (gen 56) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 56 t = true := (fun t hl hh => spanCheck (chkS 56) 0 64 sq56_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq57_0 : block (chkS 57) 0 64 = true := by decide +kernel
theorem done57 : ∀ t < 32*height (gen 57), chkS 57 t = true := by
  have he : 32*height (gen 57) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 57 t = true := (fun t hl hh => spanCheck (chkS 57) 0 64 sq57_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq58_0 : block (chkS 58) 0 64 = true := by decide +kernel
theorem done58 : ∀ t < 32*height (gen 58), chkS 58 t = true := by
  have he : 32*height (gen 58) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 58 t = true := (fun t hl hh => spanCheck (chkS 58) 0 64 sq58_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq59_0 : block (chkS 59) 0 64 = true := by decide +kernel
theorem done59 : ∀ t < 32*height (gen 59), chkS 59 t = true := by
  have he : 32*height (gen 59) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 59 t = true := (fun t hl hh => spanCheck (chkS 59) 0 64 sq59_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq60_0 : block (chkS 60) 0 64 = true := by decide +kernel
theorem done60 : ∀ t < 32*height (gen 60), chkS 60 t = true := by
  have he : 32*height (gen 60) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 60 t = true := (fun t hl hh => spanCheck (chkS 60) 0 64 sq60_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq61_0 : block (chkS 61) 0 64 = true := by decide +kernel
theorem done61 : ∀ t < 32*height (gen 61), chkS 61 t = true := by
  have he : 32*height (gen 61) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 61 t = true := (fun t hl hh => spanCheck (chkS 61) 0 64 sq61_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
