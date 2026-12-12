module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq4_0 : block (chkS 4) 0 27 = true := by decide +kernel
theorem done4 : ∀ t < 27*height (gen 4), chkS 4 t = true := by
  have he : 27*height (gen 4) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 4 t = true := (fun t hl hh => spanCheck (chkS 4) 0 27 sq4_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq5_0 : block (chkS 5) 0 27 = true := by decide +kernel
theorem done5 : ∀ t < 27*height (gen 5), chkS 5 t = true := by
  have he : 27*height (gen 5) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 5 t = true := (fun t hl hh => spanCheck (chkS 5) 0 27 sq5_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq6_0 : block (chkS 6) 0 27 = true := by decide +kernel
theorem done6 : ∀ t < 27*height (gen 6), chkS 6 t = true := by
  have he : 27*height (gen 6) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 6 t = true := (fun t hl hh => spanCheck (chkS 6) 0 27 sq6_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq7_0 : block (chkS 7) 0 27 = true := by decide +kernel
theorem done7 : ∀ t < 27*height (gen 7), chkS 7 t = true := by
  have he : 27*height (gen 7) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 7 t = true := (fun t hl hh => spanCheck (chkS 7) 0 27 sq7_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq8_0 : block (chkS 8) 0 27 = true := by decide +kernel
theorem done8 : ∀ t < 27*height (gen 8), chkS 8 t = true := by
  have he : 27*height (gen 8) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 8 t = true := (fun t hl hh => spanCheck (chkS 8) 0 27 sq8_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq9_0 : block (chkS 9) 0 27 = true := by decide +kernel
theorem done9 : ∀ t < 27*height (gen 9), chkS 9 t = true := by
  have he : 27*height (gen 9) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 9 t = true := (fun t hl hh => spanCheck (chkS 9) 0 27 sq9_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq10_0 : block (chkS 10) 0 27 = true := by decide +kernel
theorem done10 : ∀ t < 27*height (gen 10), chkS 10 t = true := by
  have he : 27*height (gen 10) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 10 t = true := (fun t hl hh => spanCheck (chkS 10) 0 27 sq10_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq11_0 : block (chkS 11) 0 27 = true := by decide +kernel
theorem done11 : ∀ t < 27*height (gen 11), chkS 11 t = true := by
  have he : 27*height (gen 11) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 11 t = true := (fun t hl hh => spanCheck (chkS 11) 0 27 sq11_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq12_0 : block (chkS 12) 0 27 = true := by decide +kernel
theorem done12 : ∀ t < 27*height (gen 12), chkS 12 t = true := by
  have he : 27*height (gen 12) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 12 t = true := (fun t hl hh => spanCheck (chkS 12) 0 27 sq12_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq13_0 : block (chkS 13) 0 27 = true := by decide +kernel
theorem done13 : ∀ t < 27*height (gen 13), chkS 13 t = true := by
  have he : 27*height (gen 13) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 13 t = true := (fun t hl hh => spanCheck (chkS 13) 0 27 sq13_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq14_0 : block (chkS 14) 0 27 = true := by decide +kernel
theorem done14 : ∀ t < 27*height (gen 14), chkS 14 t = true := by
  have he : 27*height (gen 14) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 14 t = true := (fun t hl hh => spanCheck (chkS 14) 0 27 sq14_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq15_0 : block (chkS 15) 0 27 = true := by decide +kernel
theorem done15 : ∀ t < 27*height (gen 15), chkS 15 t = true := by
  have he : 27*height (gen 15) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 15 t = true := (fun t hl hh => spanCheck (chkS 15) 0 27 sq15_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq16_0 : block (chkS 16) 0 27 = true := by decide +kernel
theorem done16 : ∀ t < 27*height (gen 16), chkS 16 t = true := by
  have he : 27*height (gen 16) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 16 t = true := (fun t hl hh => spanCheck (chkS 16) 0 27 sq16_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq17_0 : block (chkS 17) 0 27 = true := by decide +kernel
theorem done17 : ∀ t < 27*height (gen 17), chkS 17 t = true := by
  have he : 27*height (gen 17) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 17 t = true := (fun t hl hh => spanCheck (chkS 17) 0 27 sq17_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq18_0 : block (chkS 18) 0 27 = true := by decide +kernel
theorem done18 : ∀ t < 27*height (gen 18), chkS 18 t = true := by
  have he : 27*height (gen 18) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 18 t = true := (fun t hl hh => spanCheck (chkS 18) 0 27 sq18_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq19_0 : block (chkS 19) 0 27 = true := by decide +kernel
theorem done19 : ∀ t < 27*height (gen 19), chkS 19 t = true := by
  have he : 27*height (gen 19) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 19 t = true := (fun t hl hh => spanCheck (chkS 19) 0 27 sq19_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq20_0 : block (chkS 20) 0 27 = true := by decide +kernel
theorem done20 : ∀ t < 27*height (gen 20), chkS 20 t = true := by
  have he : 27*height (gen 20) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 20 t = true := (fun t hl hh => spanCheck (chkS 20) 0 27 sq20_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq21_0 : block (chkS 21) 0 27 = true := by decide +kernel
theorem done21 : ∀ t < 27*height (gen 21), chkS 21 t = true := by
  have he : 27*height (gen 21) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 21 t = true := (fun t hl hh => spanCheck (chkS 21) 0 27 sq21_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq22_0 : block (chkS 22) 0 27 = true := by decide +kernel
theorem done22 : ∀ t < 27*height (gen 22), chkS 22 t = true := by
  have he : 27*height (gen 22) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 22 t = true := (fun t hl hh => spanCheck (chkS 22) 0 27 sq22_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq23_0 : block (chkS 23) 0 27 = true := by decide +kernel
theorem done23 : ∀ t < 27*height (gen 23), chkS 23 t = true := by
  have he : 27*height (gen 23) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 23 t = true := (fun t hl hh => spanCheck (chkS 23) 0 27 sq23_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq24_0 : block (chkS 24) 0 27 = true := by decide +kernel
theorem done24 : ∀ t < 27*height (gen 24), chkS 24 t = true := by
  have he : 27*height (gen 24) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 24 t = true := (fun t hl hh => spanCheck (chkS 24) 0 27 sq24_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq25_0 : block (chkS 25) 0 27 = true := by decide +kernel
theorem done25 : ∀ t < 27*height (gen 25), chkS 25 t = true := by
  have he : 27*height (gen 25) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 25 t = true := (fun t hl hh => spanCheck (chkS 25) 0 27 sq25_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq26_0 : block (chkS 26) 0 27 = true := by decide +kernel
theorem done26 : ∀ t < 27*height (gen 26), chkS 26 t = true := by
  have he : 27*height (gen 26) = 27 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 27 → chkS 26 t = true := (fun t hl hh => spanCheck (chkS 26) 0 27 sq26_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
