module
public import Defs32

@[expose] public section
namespace C32
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem sq77_0 : block (chkS 77) 0 64 = true := by decide +kernel
theorem sq77_64 : block (chkS 77) 64 64 = true := by decide +kernel
theorem done77 : ∀ t < 32*height (gen 77), chkS 77 t = true := by
  have he : 32*height (gen 77) = 128 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 128 → chkS 77 t = true := (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 77) 0 64 sq77_0 t hl hh) (fun t hl hh => spanCheck (chkS 77) 64 64 sq77_64 t hl hh))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq78_0 : block (chkS 78) 0 64 = true := by decide +kernel
theorem sq78_64 : block (chkS 78) 64 64 = true := by decide +kernel
theorem sq78_128 : block (chkS 78) 128 64 = true := by decide +kernel
theorem sq78_192 : block (chkS 78) 192 64 = true := by decide +kernel
theorem done78 : ∀ t < 32*height (gen 78), chkS 78 t = true := by
  have he : 32*height (gen 78) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 78 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 78) 0 64 sq78_0 t hl hh) (fun t hl hh => spanCheck (chkS 78) 64 64 sq78_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 78) 128 64 sq78_128 t hl hh) (fun t hl hh => spanCheck (chkS 78) 192 64 sq78_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
theorem sq79_0 : block (chkS 79) 0 64 = true := by decide +kernel
theorem sq79_64 : block (chkS 79) 64 64 = true := by decide +kernel
theorem sq79_128 : block (chkS 79) 128 64 = true := by decide +kernel
theorem sq79_192 : block (chkS 79) 192 64 = true := by decide +kernel
theorem done79 : ∀ t < 32*height (gen 79), chkS 79 t = true := by
  have he : 32*height (gen 79) = 256 := by decide +kernel
  rw [he]
  have hh : ∀ t, 0 ≤ t → t < 256 → chkS 79 t = true := (joint _ 0 128 256 (joint _ 0 64 128 (fun t hl hh => spanCheck (chkS 79) 0 64 sq79_0 t hl hh) (fun t hl hh => spanCheck (chkS 79) 64 64 sq79_64 t hl hh)) (joint _ 128 192 256 (fun t hl hh => spanCheck (chkS 79) 128 64 sq79_128 t hl hh) (fun t hl hh => spanCheck (chkS 79) 192 64 sq79_192 t hl hh)))
  exact fun t ht => hh t (Nat.zero_le _) ht
end C32
