module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq0_0 : block (chkS 0) 0 39 = true := by decide +kernel
theorem sq0_39 : block (chkS 0) 39 39 = true := by decide +kernel
theorem sq0_78 : block (chkS 0) 78 39 = true := by decide +kernel
theorem sq0_117 : block (chkS 0) 117 39 = true := by decide +kernel
theorem sq0_156 : block (chkS 0) 156 39 = true := by decide +kernel
theorem sq0_195 : block (chkS 0) 195 39 = true := by decide +kernel
theorem sq0_234 : block (chkS 0) 234 39 = true := by decide +kernel
theorem sq0_273 : block (chkS 0) 273 39 = true := by decide +kernel
theorem sq0_312 : block (chkS 0) 312 39 = true := by decide +kernel
theorem sq0_351 : block (chkS 0) 351 39 = true := by decide +kernel
theorem sq0_390 : block (chkS 0) 390 39 = true := by decide +kernel
theorem sq0_429 : block (chkS 0) 429 39 = true := by decide +kernel
theorem sq0_468 : block (chkS 0) 468 39 = true := by decide +kernel
theorem sq0_507 : block (chkS 0) 507 39 = true := by decide +kernel
theorem sq0_546 : block (chkS 0) 546 39 = true := by decide +kernel
theorem sq0_585 : block (chkS 0) 585 40 = true := by decide +kernel
theorem done0 : ∀ t < 25*height (gen 0), chkS 0 t = true := by
  have he : 25*height (gen 0) = 625 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 625 → chkS 0 t = true := (joint _ 0 312 625 (joint _ 0 156 312 (joint _ 0 78 156 (joint _ 0 39 78 (fun t hl hh => spanCheck (chkS 0) 0 39 sq0_0 t hl hh) (fun t hl hh => spanCheck (chkS 0) 39 39 sq0_39 t hl hh)) (joint _ 78 117 156 (fun t hl hh => spanCheck (chkS 0) 78 39 sq0_78 t hl hh) (fun t hl hh => spanCheck (chkS 0) 117 39 sq0_117 t hl hh))) (joint _ 156 234 312 (joint _ 156 195 234 (fun t hl hh => spanCheck (chkS 0) 156 39 sq0_156 t hl hh) (fun t hl hh => spanCheck (chkS 0) 195 39 sq0_195 t hl hh)) (joint _ 234 273 312 (fun t hl hh => spanCheck (chkS 0) 234 39 sq0_234 t hl hh) (fun t hl hh => spanCheck (chkS 0) 273 39 sq0_273 t hl hh)))) (joint _ 312 468 625 (joint _ 312 390 468 (joint _ 312 351 390 (fun t hl hh => spanCheck (chkS 0) 312 39 sq0_312 t hl hh) (fun t hl hh => spanCheck (chkS 0) 351 39 sq0_351 t hl hh)) (joint _ 390 429 468 (fun t hl hh => spanCheck (chkS 0) 390 39 sq0_390 t hl hh) (fun t hl hh => spanCheck (chkS 0) 429 39 sq0_429 t hl hh))) (joint _ 468 546 625 (joint _ 468 507 546 (fun t hl hh => spanCheck (chkS 0) 468 39 sq0_468 t hl hh) (fun t hl hh => spanCheck (chkS 0) 507 39 sq0_507 t hl hh)) (joint _ 546 585 625 (fun t hl hh => spanCheck (chkS 0) 546 39 sq0_546 t hl hh) (fun t hl hh => spanCheck (chkS 0) 585 40 sq0_585 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C25
