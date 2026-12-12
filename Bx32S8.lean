module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq42_0 : block (chkS 42) 0 64 = true := by decide +kernel
theorem done42 : ∀ t < 32*height (gen 42), chkS 42 t = true := by
  have he : 32*height (gen 42) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 42 t = true := (fun t hl hh => spanCheck (chkS 42) 0 64 sq42_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq43_0 : block (chkS 43) 0 64 = true := by decide +kernel
theorem done43 : ∀ t < 32*height (gen 43), chkS 43 t = true := by
  have he : 32*height (gen 43) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 43 t = true := (fun t hl hh => spanCheck (chkS 43) 0 64 sq43_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq44_0 : block (chkS 44) 0 64 = true := by decide +kernel
theorem done44 : ∀ t < 32*height (gen 44), chkS 44 t = true := by
  have he : 32*height (gen 44) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 44 t = true := (fun t hl hh => spanCheck (chkS 44) 0 64 sq44_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq45_0 : block (chkS 45) 0 64 = true := by decide +kernel
theorem done45 : ∀ t < 32*height (gen 45), chkS 45 t = true := by
  have he : 32*height (gen 45) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 45 t = true := (fun t hl hh => spanCheck (chkS 45) 0 64 sq45_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq46_0 : block (chkS 46) 0 64 = true := by decide +kernel
theorem done46 : ∀ t < 32*height (gen 46), chkS 46 t = true := by
  have he : 32*height (gen 46) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 46 t = true := (fun t hl hh => spanCheck (chkS 46) 0 64 sq46_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq47_0 : block (chkS 47) 0 64 = true := by decide +kernel
theorem done47 : ∀ t < 32*height (gen 47), chkS 47 t = true := by
  have he : 32*height (gen 47) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 47 t = true := (fun t hl hh => spanCheck (chkS 47) 0 64 sq47_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq48_0 : block (chkS 48) 0 64 = true := by decide +kernel
theorem done48 : ∀ t < 32*height (gen 48), chkS 48 t = true := by
  have he : 32*height (gen 48) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 48 t = true := (fun t hl hh => spanCheck (chkS 48) 0 64 sq48_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq49_0 : block (chkS 49) 0 64 = true := by decide +kernel
theorem done49 : ∀ t < 32*height (gen 49), chkS 49 t = true := by
  have he : 32*height (gen 49) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 49 t = true := (fun t hl hh => spanCheck (chkS 49) 0 64 sq49_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq50_0 : block (chkS 50) 0 64 = true := by decide +kernel
theorem done50 : ∀ t < 32*height (gen 50), chkS 50 t = true := by
  have he : 32*height (gen 50) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 50 t = true := (fun t hl hh => spanCheck (chkS 50) 0 64 sq50_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq51_0 : block (chkS 51) 0 64 = true := by decide +kernel
theorem done51 : ∀ t < 32*height (gen 51), chkS 51 t = true := by
  have he : 32*height (gen 51) = 64 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 64 → chkS 51 t = true := (fun t hl hh => spanCheck (chkS 51) 0 64 sq51_0 t hl hh)
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
