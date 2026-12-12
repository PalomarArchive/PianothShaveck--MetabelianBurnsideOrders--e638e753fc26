module
public import Digits32
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section
namespace C32
set_option maxRecDepth 4096
abbrev I := Fin 1024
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
  | succ n ih => rw [Finset.sum_range_succ,← ih]; rfl

lemma lane_eq (z i : ℕ) : lane z i = z / 1099511627776^i % 1099511627776 := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]; rfl
def Bnd (z b : ℕ) := ∀ i : I, lane z i ≤ b
lemma band (z m : ℕ) (i : I) : lane (z &&& m) i ≤ lane m i := by
  simp only [lane,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow]
  rw [show (1099511627776 : ℕ) = 2^40 from rfl, Nat.and_mod_two_pow]
  exact Nat.and_le_right

lemma mask_ok (i : I) : lane mask i = 31 := by
  have q : check (fun j => lane mask j == 31) 1024 = true := by decide +kernel
  exact eq_of_beq (checked q i.isLt)
lemma simple (z : ℕ) : Bnd (cut z) 31 :=
  fun i => (band z mask i).trans (mask_ok i).le
lemma compact {z : ℕ} (h : cut z = z) : Bnd z 31 := h ▸ simple z
lemma quo_ok (z : ℕ) : Bnd (quo z) 32767 := by
  have e : check (fun j => lane (ones*32767) j == 32767) 1024 = true := by decide +kernel
  intro i
  exact (band _ (ones*32767) i).trans (le_of_eq (eq_of_beq (checked e i.isLt)))
lemma digit {z : ℕ} (h : Bnd z 31) (i : I) : dig z i = lane z i := by
  have e : lane z i % 32 = lane z i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i))
  exact (Nat.mod_mod_of_dvd _ (show (32 : ℕ) ∣ 1099511627776 by decide)).symm.trans e

lemma noCarry {k : ℕ} (a z : ℕ → ℕ) (h : ∀ i : I,
    (∑ j ∈ Finset.range k, a j * lane (z j) i) < 1099511627776) (i : I) :
    lane (∑ j ∈ Finset.range k, a j * z j) i =
        ∑ j ∈ Finset.range k, a j * lane (z j) i := by
  let S (l : ℕ) := ∑ j ∈ Finset.range k, a j * (z j / 1099511627776^l)
  let R (l : ℕ) := ∑ j ∈ Finset.range k, a j * lane (z j) l
  have step (l : ℕ) : S l = R l + 1099511627776 * S (l+1) := by
    unfold S R
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [lane_eq,pow_succ,← Nat.div_div_eq_div_mul,mul_left_comm 1099511627776,
      ← Nat.mul_add,Nat.mod_add_div]
  have aux (l : ℕ) (hl : l ≤ i.val) : S 0 / 1099511627776^l = S l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega), step l,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (h ⟨l,by omega⟩),zero_add]
  rw [lane_eq,show (∑ j ∈ Finset.range k, a j * z j) = S 0 by simp [S],
    aux _ le_rfl,step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i)]

end C32
