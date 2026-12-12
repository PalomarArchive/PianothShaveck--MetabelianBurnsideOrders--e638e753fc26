module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq3_0 : block (chkS 3) 0 64 = true := by decide +kernel
theorem sq3_64 : block (chkS 3) 64 64 = true := by decide +kernel
theorem sq3_128 : block (chkS 3) 128 64 = true := by decide +kernel
theorem sq3_192 : block (chkS 3) 192 64 = true := by decide +kernel
theorem sq3_256 : block (chkS 3) 256 64 = true := by decide +kernel
theorem sq3_320 : block (chkS 3) 320 64 = true := by decide +kernel
theorem sq3_384 : block (chkS 3) 384 64 = true := by decide +kernel
theorem sq3_448 : block (chkS 3) 448 64 = true := by decide +kernel
theorem sq3_512 : block (chkS 3) 512 64 = true := by decide +kernel
theorem sq3_576 : block (chkS 3) 576 64 = true := by decide +kernel
theorem sq3_640 : block (chkS 3) 640 64 = true := by decide +kernel
theorem sq3_704 : block (chkS 3) 704 64 = true := by decide +kernel
theorem sq3_768 : block (chkS 3) 768 64 = true := by decide +kernel
theorem sq3_832 : block (chkS 3) 832 64 = true := by decide +kernel
theorem sq3_896 : block (chkS 3) 896 64 = true := by decide +kernel
theorem sq3_960 : block (chkS 3) 960 64 = true := by decide +kernel
theorem done3 : ∀ t < 32*height (gen 3), chkS 3 t = true := by
  have he : 32*height (gen 3) = 1024 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 1024 → chkS 3 t = true := (joint _ 0 512 1024 (joint _ 0 256 512 (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 3) 0 64 sq3_0 t hl hh) (fun t hl hh => spanCheck (chkS 3) 64 64 sq3_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 3) 128 64 sq3_128 t hl hh) (fun t hl hh => spanCheck (chkS 3) 192 64 sq3_192 t hl hh))) (joint _ 256 384 512 (joint _ 256 320 384 (fun t hl hh => spanCheck (chkS 3) 256 64 sq3_256 t hl hh) (fun t hl hh => spanCheck (chkS 3) 320 64 sq3_320 t hl hh)) (joint _ 384 448 512 (fun t hl hh => spanCheck (chkS 3) 384 64 sq3_384 t hl hh) (fun t hl hh => spanCheck (chkS 3) 448 64 sq3_448 t hl hh)))) (joint _ 512 768 1024 (joint _ 512 640 768 (joint _ 512 576 640 (fun t hl hh => spanCheck (chkS 3) 512 64 sq3_512 t hl hh) (fun t hl hh => spanCheck (chkS 3) 576 64 sq3_576 t hl hh)) (joint _ 640 704 768 (fun t hl hh => spanCheck (chkS 3) 640 64 sq3_640 t hl hh) (fun t hl hh => spanCheck (chkS 3) 704 64 sq3_704 t hl hh))) (joint _ 768 896 1024 (joint _ 768 832 896 (fun t hl hh => spanCheck (chkS 3) 768 64 sq3_768 t hl hh) (fun t hl hh => spanCheck (chkS 3) 832 64 sq3_832 t hl hh)) (joint _ 896 960 1024 (fun t hl hh => spanCheck (chkS 3) 896 64 sq3_896 t hl hh) (fun t hl hh => spanCheck (chkS 3) 960 64 sq3_960 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
