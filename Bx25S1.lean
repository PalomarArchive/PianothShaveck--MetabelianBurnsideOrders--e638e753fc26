module
public import Defs25

@[expose] public section
namespace C25
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq1_0 : block (chkS 1) 0 39 = true := by decide +kernel
theorem sq1_39 : block (chkS 1) 39 39 = true := by decide +kernel
theorem sq1_78 : block (chkS 1) 78 39 = true := by decide +kernel
theorem sq1_117 : block (chkS 1) 117 39 = true := by decide +kernel
theorem sq1_156 : block (chkS 1) 156 39 = true := by decide +kernel
theorem sq1_195 : block (chkS 1) 195 39 = true := by decide +kernel
theorem sq1_234 : block (chkS 1) 234 39 = true := by decide +kernel
theorem sq1_273 : block (chkS 1) 273 39 = true := by decide +kernel
theorem sq1_312 : block (chkS 1) 312 39 = true := by decide +kernel
theorem sq1_351 : block (chkS 1) 351 39 = true := by decide +kernel
theorem sq1_390 : block (chkS 1) 390 39 = true := by decide +kernel
theorem sq1_429 : block (chkS 1) 429 39 = true := by decide +kernel
theorem sq1_468 : block (chkS 1) 468 39 = true := by decide +kernel
theorem sq1_507 : block (chkS 1) 507 39 = true := by decide +kernel
theorem sq1_546 : block (chkS 1) 546 39 = true := by decide +kernel
theorem sq1_585 : block (chkS 1) 585 40 = true := by decide +kernel
theorem done1 : ∀ t < 25*height (gen 1), chkS 1 t = true := by
  have he : 25*height (gen 1) = 625 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 625 → chkS 1 t = true := (joint _ 0 312 625 (joint _ 0 156 312 (joint _ 0 78 156 (joint _ 0 39 78 (fun t hl hh => spanCheck (chkS 1) 0 39 sq1_0 t hl hh) (fun t hl hh => spanCheck (chkS 1) 39 39 sq1_39 t hl hh)) (joint _ 78 117 156 (fun t hl hh => spanCheck (chkS 1) 78 39 sq1_78 t hl hh) (fun t hl hh => spanCheck (chkS 1) 117 39 sq1_117 t hl hh))) (joint _ 156 234 312 (joint _ 156 195 234 (fun t hl hh => spanCheck (chkS 1) 156 39 sq1_156 t hl hh) (fun t hl hh => spanCheck (chkS 1) 195 39 sq1_195 t hl hh)) (joint _ 234 273 312 (fun t hl hh => spanCheck (chkS 1) 234 39 sq1_234 t hl hh) (fun t hl hh => spanCheck (chkS 1) 273 39 sq1_273 t hl hh)))) (joint _ 312 468 625 (joint _ 312 390 468 (joint _ 312 351 390 (fun t hl hh => spanCheck (chkS 1) 312 39 sq1_312 t hl hh) (fun t hl hh => spanCheck (chkS 1) 351 39 sq1_351 t hl hh)) (joint _ 390 429 468 (fun t hl hh => spanCheck (chkS 1) 390 39 sq1_390 t hl hh) (fun t hl hh => spanCheck (chkS 1) 429 39 sq1_429 t hl hh))) (joint _ 468 546 625 (joint _ 468 507 546 (fun t hl hh => spanCheck (chkS 1) 468 39 sq1_468 t hl hh) (fun t hl hh => spanCheck (chkS 1) 507 39 sq1_507 t hl hh)) (joint _ 546 585 625 (fun t hl hh => spanCheck (chkS 1) 546 39 sq1_546 t hl hh) (fun t hl hh => spanCheck (chkS 1) 585 40 sq1_585 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C25
