module
public import Defs27

@[expose] public section
namespace C27
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq2_0 : block (chkS 2) 0 45 = true := by decide +kernel
theorem sq2_45 : block (chkS 2) 45 46 = true := by decide +kernel
theorem sq2_91 : block (chkS 2) 91 45 = true := by decide +kernel
theorem sq2_136 : block (chkS 2) 136 46 = true := by decide +kernel
theorem sq2_182 : block (chkS 2) 182 45 = true := by decide +kernel
theorem sq2_227 : block (chkS 2) 227 46 = true := by decide +kernel
theorem sq2_273 : block (chkS 2) 273 45 = true := by decide +kernel
theorem sq2_318 : block (chkS 2) 318 46 = true := by decide +kernel
theorem sq2_364 : block (chkS 2) 364 45 = true := by decide +kernel
theorem sq2_409 : block (chkS 2) 409 46 = true := by decide +kernel
theorem sq2_455 : block (chkS 2) 455 45 = true := by decide +kernel
theorem sq2_500 : block (chkS 2) 500 46 = true := by decide +kernel
theorem sq2_546 : block (chkS 2) 546 45 = true := by decide +kernel
theorem sq2_591 : block (chkS 2) 591 46 = true := by decide +kernel
theorem sq2_637 : block (chkS 2) 637 46 = true := by decide +kernel
theorem sq2_683 : block (chkS 2) 683 46 = true := by decide +kernel
theorem done2 : ∀ t < 27*height (gen 2), chkS 2 t = true := by
  have he : 27*height (gen 2) = 729 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 729 → chkS 2 t = true := (joint _ 0 364 729 (joint _ 0 182 364 (joint _ 0 91 182 (joint _ 0 45 91 (fun t hl hh => spanCheck (chkS 2) 0 45 sq2_0 t hl hh) (fun t hl hh => spanCheck (chkS 2) 45 46 sq2_45 t hl hh)) (joint _ 91 136 182 (fun t hl hh => spanCheck (chkS 2) 91 45 sq2_91 t hl hh) (fun t hl hh => spanCheck (chkS 2) 136 46 sq2_136 t hl hh))) (joint _ 182 273 364 (joint _ 182 227 273 (fun t hl hh => spanCheck (chkS 2) 182 45 sq2_182 t hl hh) (fun t hl hh => spanCheck (chkS 2) 227 46 sq2_227 t hl hh)) (joint _ 273 318 364 (fun t hl hh => spanCheck (chkS 2) 273 45 sq2_273 t hl hh) (fun t hl hh => spanCheck (chkS 2) 318 46 sq2_318 t hl hh)))) (joint _ 364 546 729 (joint _ 364 455 546 (joint _ 364 409 455 (fun t hl hh => spanCheck (chkS 2) 364 45 sq2_364 t hl hh) (fun t hl hh => spanCheck (chkS 2) 409 46 sq2_409 t hl hh)) (joint _ 455 500 546 (fun t hl hh => spanCheck (chkS 2) 455 45 sq2_455 t hl hh) (fun t hl hh => spanCheck (chkS 2) 500 46 sq2_500 t hl hh))) (joint _ 546 637 729 (joint _ 546 591 637 (fun t hl hh => spanCheck (chkS 2) 546 45 sq2_546 t hl hh) (fun t hl hh => spanCheck (chkS 2) 591 46 sq2_591 t hl hh)) (joint _ 637 683 729 (fun t hl hh => spanCheck (chkS 2) 637 46 sq2_637 t hl hh) (fun t hl hh => spanCheck (chkS 2) 683 46 sq2_683 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C27
