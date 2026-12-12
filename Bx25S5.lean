module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq33_0 : block (chkS 33) 0 62 = true := by decide +kernel
theorem sq33_62 : block (chkS 33) 62 63 = true := by decide +kernel
theorem done33 : ∀ t < 25*height (gen 33), chkS 33 t = true := by
  have he : 25*height (gen 33) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 33 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 33) 0 62 sq33_0 t hl hh) (fun t hl hh => spanCheck (chkS 33) 62 63 sq33_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq34_0 : block (chkS 34) 0 62 = true := by decide +kernel
theorem sq34_62 : block (chkS 34) 62 63 = true := by decide +kernel
theorem done34 : ∀ t < 25*height (gen 34), chkS 34 t = true := by
  have he : 25*height (gen 34) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 34 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 34) 0 62 sq34_0 t hl hh) (fun t hl hh => spanCheck (chkS 34) 62 63 sq34_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq35_0 : block (chkS 35) 0 62 = true := by decide +kernel
theorem sq35_62 : block (chkS 35) 62 63 = true := by decide +kernel
theorem done35 : ∀ t < 25*height (gen 35), chkS 35 t = true := by
  have he : 25*height (gen 35) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 35 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 35) 0 62 sq35_0 t hl hh) (fun t hl hh => spanCheck (chkS 35) 62 63 sq35_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq36_0 : block (chkS 36) 0 62 = true := by decide +kernel
theorem sq36_62 : block (chkS 36) 62 63 = true := by decide +kernel
theorem done36 : ∀ t < 25*height (gen 36), chkS 36 t = true := by
  have he : 25*height (gen 36) = 125 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 125 → chkS 36 t = true := (joint _ 0 62 125 (fun t hl hh => spanCheck (chkS 36) 0 62 sq36_0 t hl hh) (fun t hl hh => spanCheck (chkS 36) 62 63 sq36_62 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C25
