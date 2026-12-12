module
public import Algorithms

@[expose] public section
open OMA.S_mo_485088
namespace Binary
variable {n : ℕ} [NeZero n]

theorem period (u v : ℕ) :
    orderOf (pos n u v) = n / Nat.gcd (Nat.gcd u v) n := by
  have hd (k : ℕ) : orderOf (pos n u v) ∣ k ↔ n / Nat.gcd (Nat.gcd u v) n ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right _ _)
      (Nat.gcd_pos_of_pos_right _ (NeZero.pos n)),Nat.gcd_comm (Nat.gcd u v),
      Nat.dvd_gcd_mul_iff_dvd_mul,← Nat.gcd_mul_right,Nat.dvd_gcd_iff]
    have h : xy (pos n u v ^ k) = (((u*k : ℕ) : ZMod n), ((v*k : ℕ) : ZMod n)) := by
      have m (a : A n) : xy (a^k) = k • xy a := by simp [xy]
      rw [m,xy_pos]
      ext <;> simp [nsmul_eq_mul,mul_comm]
    have e : pos n u v ^ k = 1 ↔ xy (pos n u v ^ k) = xy (1 : A n) :=
      (grid n).injective.eq_iff.symm
    rw [e,h,xy_one]
    change (_,_) = ((0 : ZMod n), (0 : ZMod n)) ↔ _
    rw [Prod.mk.injEq,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_antisymm ((hd _).mpr dvd_rfl) ((hd _).mp dvd_rfl)
#print axioms period
end Binary
