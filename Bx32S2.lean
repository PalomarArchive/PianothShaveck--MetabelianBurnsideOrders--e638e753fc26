module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq2_0 : block (chkS 2) 0 64 = true := by decide +kernel
theorem sq2_64 : block (chkS 2) 64 64 = true := by decide +kernel
theorem sq2_128 : block (chkS 2) 128 64 = true := by decide +kernel
theorem sq2_192 : block (chkS 2) 192 64 = true := by decide +kernel
theorem sq2_256 : block (chkS 2) 256 64 = true := by decide +kernel
theorem sq2_320 : block (chkS 2) 320 64 = true := by decide +kernel
theorem sq2_384 : block (chkS 2) 384 64 = true := by decide +kernel
theorem sq2_448 : block (chkS 2) 448 64 = true := by decide +kernel
theorem sq2_512 : block (chkS 2) 512 64 = true := by decide +kernel
theorem sq2_576 : block (chkS 2) 576 64 = true := by decide +kernel
theorem sq2_640 : block (chkS 2) 640 64 = true := by decide +kernel
theorem sq2_704 : block (chkS 2) 704 64 = true := by decide +kernel
theorem sq2_768 : block (chkS 2) 768 64 = true := by decide +kernel
theorem sq2_832 : block (chkS 2) 832 64 = true := by decide +kernel
theorem sq2_896 : block (chkS 2) 896 64 = true := by decide +kernel
theorem sq2_960 : block (chkS 2) 960 64 = true := by decide +kernel
theorem done2 : ∀ t < 32*height (gen 2), chkS 2 t = true := by
  have he : 32*height (gen 2) = 1024 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 1024 → chkS 2 t = true := (joint _ 0 512 1024 (joint _ 0 256 512 (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 2) 0 64 sq2_0 t hl hh) (fun t hl hh => spanCheck (chkS 2) 64 64 sq2_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 2) 128 64 sq2_128 t hl hh) (fun t hl hh => spanCheck (chkS 2) 192 64 sq2_192 t hl hh))) (joint _ 256 384 512 (joint _ 256 320 384 (fun t hl hh => spanCheck (chkS 2) 256 64 sq2_256 t hl hh) (fun t hl hh => spanCheck (chkS 2) 320 64 sq2_320 t hl hh)) (joint _ 384 448 512 (fun t hl hh => spanCheck (chkS 2) 384 64 sq2_384 t hl hh) (fun t hl hh => spanCheck (chkS 2) 448 64 sq2_448 t hl hh)))) (joint _ 512 768 1024 (joint _ 512 640 768 (joint _ 512 576 640 (fun t hl hh => spanCheck (chkS 2) 512 64 sq2_512 t hl hh) (fun t hl hh => spanCheck (chkS 2) 576 64 sq2_576 t hl hh)) (joint _ 640 704 768 (fun t hl hh => spanCheck (chkS 2) 640 64 sq2_640 t hl hh) (fun t hl hh => spanCheck (chkS 2) 704 64 sq2_704 t hl hh))) (joint _ 768 896 1024 (joint _ 768 832 896 (fun t hl hh => spanCheck (chkS 2) 768 64 sq2_768 t hl hh) (fun t hl hh => spanCheck (chkS 2) 832 64 sq2_832 t hl hh)) (joint _ 896 960 1024 (fun t hl hh => spanCheck (chkS 2) 896 64 sq2_896 t hl hh) (fun t hl hh => spanCheck (chkS 2) 960 64 sq2_960 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
