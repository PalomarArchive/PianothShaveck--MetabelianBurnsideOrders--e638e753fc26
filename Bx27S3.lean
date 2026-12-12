module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq3_0 : block (chkS 3) 0 45 = true := by decide +kernel
theorem sq3_45 : block (chkS 3) 45 46 = true := by decide +kernel
theorem sq3_91 : block (chkS 3) 91 45 = true := by decide +kernel
theorem sq3_136 : block (chkS 3) 136 46 = true := by decide +kernel
theorem sq3_182 : block (chkS 3) 182 45 = true := by decide +kernel
theorem sq3_227 : block (chkS 3) 227 46 = true := by decide +kernel
theorem sq3_273 : block (chkS 3) 273 45 = true := by decide +kernel
theorem sq3_318 : block (chkS 3) 318 46 = true := by decide +kernel
theorem sq3_364 : block (chkS 3) 364 45 = true := by decide +kernel
theorem sq3_409 : block (chkS 3) 409 46 = true := by decide +kernel
theorem sq3_455 : block (chkS 3) 455 45 = true := by decide +kernel
theorem sq3_500 : block (chkS 3) 500 46 = true := by decide +kernel
theorem sq3_546 : block (chkS 3) 546 45 = true := by decide +kernel
theorem sq3_591 : block (chkS 3) 591 46 = true := by decide +kernel
theorem sq3_637 : block (chkS 3) 637 46 = true := by decide +kernel
theorem sq3_683 : block (chkS 3) 683 46 = true := by decide +kernel
theorem done3 : ∀ t < 27*height (gen 3), chkS 3 t = true := by
  have he : 27*height (gen 3) = 729 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 729 → chkS 3 t = true := (joint _ 0 364 729 (joint _ 0 182 364 (joint _ 0 91 182 (joint _ 0 45 91 (fun t hl hh => spanCheck (chkS 3) 0 45 sq3_0 t hl hh) (fun t hl hh => spanCheck (chkS 3) 45 46 sq3_45 t hl hh)) (joint _ 91 136 182 (fun t hl hh => spanCheck (chkS 3) 91 45 sq3_91 t hl hh) (fun t hl hh => spanCheck (chkS 3) 136 46 sq3_136 t hl hh))) (joint _ 182 273 364 (joint _ 182 227 273 (fun t hl hh => spanCheck (chkS 3) 182 45 sq3_182 t hl hh) (fun t hl hh => spanCheck (chkS 3) 227 46 sq3_227 t hl hh)) (joint _ 273 318 364 (fun t hl hh => spanCheck (chkS 3) 273 45 sq3_273 t hl hh) (fun t hl hh => spanCheck (chkS 3) 318 46 sq3_318 t hl hh)))) (joint _ 364 546 729 (joint _ 364 455 546 (joint _ 364 409 455 (fun t hl hh => spanCheck (chkS 3) 364 45 sq3_364 t hl hh) (fun t hl hh => spanCheck (chkS 3) 409 46 sq3_409 t hl hh)) (joint _ 455 500 546 (fun t hl hh => spanCheck (chkS 3) 455 45 sq3_455 t hl hh) (fun t hl hh => spanCheck (chkS 3) 500 46 sq3_500 t hl hh))) (joint _ 546 637 729 (joint _ 546 591 637 (fun t hl hh => spanCheck (chkS 3) 546 45 sq3_546 t hl hh) (fun t hl hh => spanCheck (chkS 3) 591 46 sq3_591 t hl hh)) (joint _ 637 683 729 (fun t hl hh => spanCheck (chkS 3) 637 46 sq3_637 t hl hh) (fun t hl hh => spanCheck (chkS 3) 683 46 sq3_683 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
