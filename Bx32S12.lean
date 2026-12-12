module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq72_0 : block (chkS 72) 0 64 = true := by decide +kernel
theorem sq72_64 : block (chkS 72) 64 64 = true := by decide +kernel
theorem done72 : ∀ t < 32*height (gen 72), chkS 72 t = true := by
  have he : 32*height (gen 72) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 72 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 72) 0 64 sq72_0 t hl hh) (fun t hl hh => spanCheck (chkS 72) 64 64 sq72_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq73_0 : block (chkS 73) 0 64 = true := by decide +kernel
theorem sq73_64 : block (chkS 73) 64 64 = true := by decide +kernel
theorem done73 : ∀ t < 32*height (gen 73), chkS 73 t = true := by
  have he : 32*height (gen 73) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 73 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 73) 0 64 sq73_0 t hl hh) (fun t hl hh => spanCheck (chkS 73) 64 64 sq73_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq74_0 : block (chkS 74) 0 64 = true := by decide +kernel
theorem sq74_64 : block (chkS 74) 64 64 = true := by decide +kernel
theorem done74 : ∀ t < 32*height (gen 74), chkS 74 t = true := by
  have he : 32*height (gen 74) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 74 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 74) 0 64 sq74_0 t hl hh) (fun t hl hh => spanCheck (chkS 74) 64 64 sq74_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq75_0 : block (chkS 75) 0 64 = true := by decide +kernel
theorem sq75_64 : block (chkS 75) 64 64 = true := by decide +kernel
theorem done75 : ∀ t < 32*height (gen 75), chkS 75 t = true := by
  have he : 32*height (gen 75) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 75 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 75) 0 64 sq75_0 t hl hh) (fun t hl hh => spanCheck (chkS 75) 64 64 sq75_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq76_0 : block (chkS 76) 0 64 = true := by decide +kernel
theorem sq76_64 : block (chkS 76) 64 64 = true := by decide +kernel
theorem done76 : ∀ t < 32*height (gen 76), chkS 76 t = true := by
  have he : 32*height (gen 76) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 76 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 76) 0 64 sq76_0 t hl hh) (fun t hl hh => spanCheck (chkS 76) 64 64 sq76_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
