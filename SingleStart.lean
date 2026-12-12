module
public import Compression

@[expose] public section
open OMA.S_mo_485088
namespace Binary
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] (f : Lab n V)

/-- For a fixed direction, after flatness the power test needs one start. -/
theorem singleStart (hy : Vertical f) (hw : Wrap f) {g : A n} (hf : Flat f g)
    (hz : Norm f g 1 (secW g) = 0) : Power f g := by
  intro t
  have e : Norm f g 1 (secW g * secW t) = Norm f g 1 (secW t * secW g) := by
    rw [via_x f hy hw hf,via_x f hy hw hf 1 (secW t * secW g),map_mul,map_mul,mul_comm (P n (secW g))]
  have r : Norm f g g (secW t) = Norm f g 1 (secW t) := by simpa using orbit f g 1 (secW t) 1
  rw [nm,nm,sec_proj,sec_proj,one_mul,one_mul,hz,zero_add,r] at e
  exact add_left_cancel ((add_zero _).trans e) |>.symm
end Binary
