module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq4_0 : block (chkS 4) 0 64 = true := by decide +kernel
theorem sq4_64 : block (chkS 4) 64 64 = true := by decide +kernel
theorem sq4_128 : block (chkS 4) 128 64 = true := by decide +kernel
theorem sq4_192 : block (chkS 4) 192 64 = true := by decide +kernel
theorem sq4_256 : block (chkS 4) 256 64 = true := by decide +kernel
theorem sq4_320 : block (chkS 4) 320 64 = true := by decide +kernel
theorem sq4_384 : block (chkS 4) 384 64 = true := by decide +kernel
theorem sq4_448 : block (chkS 4) 448 64 = true := by decide +kernel
theorem sq4_512 : block (chkS 4) 512 64 = true := by decide +kernel
theorem sq4_576 : block (chkS 4) 576 64 = true := by decide +kernel
theorem sq4_640 : block (chkS 4) 640 64 = true := by decide +kernel
theorem sq4_704 : block (chkS 4) 704 64 = true := by decide +kernel
theorem sq4_768 : block (chkS 4) 768 64 = true := by decide +kernel
theorem sq4_832 : block (chkS 4) 832 64 = true := by decide +kernel
theorem sq4_896 : block (chkS 4) 896 64 = true := by decide +kernel
theorem sq4_960 : block (chkS 4) 960 64 = true := by decide +kernel
theorem done4 : ∀ t < 32*height (gen 4), chkS 4 t = true := by
  have he : 32*height (gen 4) = 1024 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 1024 → chkS 4 t = true := (joint _ 0 512 1024 (joint _ 0 256 512 (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 4) 0 64 sq4_0 t hl hh) (fun t hl hh => spanCheck (chkS 4) 64 64 sq4_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 4) 128 64 sq4_128 t hl hh) (fun t hl hh => spanCheck (chkS 4) 192 64 sq4_192 t hl hh))) (joint _ 256 384 512 (joint _ 256 320 384 (fun t hl hh => spanCheck (chkS 4) 256 64 sq4_256 t hl hh) (fun t hl hh => spanCheck (chkS 4) 320 64 sq4_320 t hl hh)) (joint _ 384 448 512 (fun t hl hh => spanCheck (chkS 4) 384 64 sq4_384 t hl hh) (fun t hl hh => spanCheck (chkS 4) 448 64 sq4_448 t hl hh)))) (joint _ 512 768 1024 (joint _ 512 640 768 (joint _ 512 576 640 (fun t hl hh => spanCheck (chkS 4) 512 64 sq4_512 t hl hh) (fun t hl hh => spanCheck (chkS 4) 576 64 sq4_576 t hl hh)) (joint _ 640 704 768 (fun t hl hh => spanCheck (chkS 4) 640 64 sq4_640 t hl hh) (fun t hl hh => spanCheck (chkS 4) 704 64 sq4_704 t hl hh))) (joint _ 768 896 1024 (joint _ 768 832 896 (fun t hl hh => spanCheck (chkS 4) 768 64 sq4_768 t hl hh) (fun t hl hh => spanCheck (chkS 4) 832 64 sq4_832 t hl hh)) (joint _ 896 960 1024 (fun t hl hh => spanCheck (chkS 4) 896 64 sq4_896 t hl hh) (fun t hl hh => spanCheck (chkS 4) 960 64 sq4_960 t hl hh)))))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
