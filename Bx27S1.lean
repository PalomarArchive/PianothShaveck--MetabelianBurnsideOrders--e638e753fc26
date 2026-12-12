module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq1_0 : block (chkS 1) 0 45 = true := by decide +kernel
theorem sq1_45 : block (chkS 1) 45 46 = true := by decide +kernel
theorem sq1_91 : block (chkS 1) 91 45 = true := by decide +kernel
theorem sq1_136 : block (chkS 1) 136 46 = true := by decide +kernel
theorem sq1_182 : block (chkS 1) 182 45 = true := by decide +kernel
theorem sq1_227 : block (chkS 1) 227 46 = true := by decide +kernel
theorem sq1_273 : block (chkS 1) 273 45 = true := by decide +kernel
theorem sq1_318 : block (chkS 1) 318 46 = true := by decide +kernel
theorem sq1_364 : block (chkS 1) 364 45 = true := by decide +kernel
theorem sq1_409 : block (chkS 1) 409 46 = true := by decide +kernel
theorem sq1_455 : block (chkS 1) 455 45 = true := by decide +kernel
theorem sq1_500 : block (chkS 1) 500 46 = true := by decide +kernel
theorem sq1_546 : block (chkS 1) 546 45 = true := by decide +kernel
theorem sq1_591 : block (chkS 1) 591 46 = true := by decide +kernel
theorem sq1_637 : block (chkS 1) 637 46 = true := by decide +kernel
theorem sq1_683 : block (chkS 1) 683 46 = true := by decide +kernel
theorem done1 : ∀ t < 27*height (gen 1), chkS 1 t = true := by
  have he : 27*height (gen 1) = 729 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 729 → chkS 1 t = true := (joint _ 0 364 729 (joint _ 0 182 364 (joint _ 0 91 182 (joint _ 0 45 91 (fun t hl hh => spanCheck (chkS 1) 0 45 sq1_0 t hl hh) (fun t hl hh => spanCheck (chkS 1) 45 46 sq1_45 t hl hh)) (joint _ 91 136 182 (fun t hl hh => spanCheck (chkS 1) 91 45 sq1_91 t hl hh) (fun t hl hh => spanCheck (chkS 1) 136 46 sq1_136 t hl hh))) (joint _ 182 273 364 (joint _ 182 227 273 (fun t hl hh => spanCheck (chkS 1) 182 45 sq1_182 t hl hh) (fun t hl hh => spanCheck (chkS 1) 227 46 sq1_227 t hl hh)) (joint _ 273 318 364 (fun t hl hh => spanCheck (chkS 1) 273 45 sq1_273 t hl hh) (fun t hl hh => spanCheck (chkS 1) 318 46 sq1_318 t hl hh)))) (joint _ 364 546 729 (joint _ 364 455 546 (joint _ 364 409 455 (fun t hl hh => spanCheck (chkS 1) 364 45 sq1_364 t hl hh) (fun t hl hh => spanCheck (chkS 1) 409 46 sq1_409 t hl hh)) (joint _ 455 500 546 (fun t hl hh => spanCheck (chkS 1) 455 45 sq1_455 t hl hh) (fun t hl hh => spanCheck (chkS 1) 500 46 sq1_500 t hl hh))) (joint _ 546 637 729 (joint _ 546 591 637 (fun t hl hh => spanCheck (chkS 1) 546 45 sq1_546 t hl hh) (fun t hl hh => spanCheck (chkS 1) 591 46 sq1_591 t hl hh)) (joint _ 637 683 729 (fun t hl hh => spanCheck (chkS 1) 637 46 sq1_637 t hl hh) (fun t hl hh => spanCheck (chkS 1) 683 46 sq1_683 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
