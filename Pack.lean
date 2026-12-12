module
public import Digits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Cert
set_option maxRecDepth 4096
abbrev I := Fin 256
lemma checked {p : ℕ → Bool} {n : ℕ} (h : check p n = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact h.2
    exact ih h.1 e
lemma acc (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,Finset.sum_range_succ]

lemma lane_eq (z i : ℕ) : lane z i = z / 65536^i % 65536 := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]; rfl
lemma dmod (z i : ℕ) : dig z i = lane z i % 16 := by
  exact (Nat.mod_mod_of_dvd _ (show 16 ∣ 65536 by decide)).symm
lemma lane_low (z : ℕ) (i : I) : lane (low z) i = dig z i := by
  have e : lane mask i = 15 := by
    have q : check (fun j => lane mask j == 15) 256 = true := by decide +kernel
    exact eq_of_beq (checked q i.isLt)
  unfold lane low at *
  rw [Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,
    show (65536 : ℕ) = 2^16 from rfl, Nat.and_mod_two_pow]
  rw [Nat.shiftRight_eq_div_pow] at e
  rw [e,show (15 : ℕ) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_mod_of_dvd _ (show 16 ∣ 65536 by decide)).trans (by rw [dig,Nat.shiftRight_eq_div_pow])
lemma dig_low (z : ℕ) (i : I) : dig (low z) i = dig z i := by
  rw [dmod,lane_low,Nat.mod_eq_of_lt (show dig z i < 16 from Nat.mod_lt _ (by decide))]

def Bnd (z b : ℕ) := ∀ i : I, lane z i ≤ b
lemma compact {z : ℕ} (h : low z = z) : Bnd z 15 := by
  intro i
  rw [← h,lane_low]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 16))
lemma simple (z : ℕ) : Bnd (low z) 15 := by
  intro i; rw [lane_low]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 16))

lemma noCarry {k : ℕ} (a z : ℕ → ℕ) (h : ∀ i : I,
    (∑ j ∈ Finset.range k, a j * lane (z j) i) < 65536) (i : I) :
    lane (∑ j ∈ Finset.range k, a j * z j) i =
        ∑ j ∈ Finset.range k, a j * lane (z j) i := by
  let S (l : ℕ) := ∑ j ∈ Finset.range k, a j * (z j / 65536^l)
  let R (l : ℕ) := ∑ j ∈ Finset.range k, a j * lane (z j) l
  have step (l : ℕ) : S l = R l + 65536 * S (l+1) := by
    unfold S R
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [lane_eq,pow_succ,← Nat.div_div_eq_div_mul,mul_left_comm 65536,
      ← Nat.mul_add,Nat.mod_add_div]
  have aux (l : ℕ) (hl : l ≤ i.val) : S 0 / 65536^l = S l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega), step l,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (h ⟨l,by omega⟩),zero_add]
  rw [lane_eq,show (∑ j ∈ Finset.range k, a j * z j) = S 0 by simp [S],
    aux _ le_rfl,step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i)]

end Cert
