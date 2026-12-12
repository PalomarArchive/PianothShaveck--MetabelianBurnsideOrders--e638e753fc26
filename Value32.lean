module
public import Pack32
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section
namespace C32
variable {V : Type} [AddCommGroup V]
def killed (a : I → V) := ∀ i, 32 • a i = 0
def val (a : I → V) (z : ℕ) := ∑ i : I, lane z i • a i
def lin (a : I → V) (z : ℕ) := ∑ i : I, dig z i • a i
lemma smod (a : V) {n : ℕ} (h : n • a = 0) (k : ℕ) : (k%n) • a = k • a := by
  calc
    _ = (k%n) • a + (k/n) • (n • a) := by rw [h,smul_zero,add_zero]
    _ = _ := by rw [← mul_smul,mul_comm (k/n),← add_smul,Nat.mod_add_div]
lemma val_lin (a : I → V) {z : ℕ} (h : Bnd z 31) : val a z = lin a z := by
  simp only [val,lin,digit h]
@[simp] lemma val_zero (a : I → V) : val a 0 = 0 := by simp [val,lane_eq]
lemma val_unit (a : I → V) (i : I) : val a (u i) = a i := by
  have unit : u i = 1099511627776^i.val := by rw [u,Nat.shiftLeft_eq,one_mul,pow_mul]; rfl
  have e (j : I) : lane (u i) j = if j=i then 1 else 0 := by
    rw [lane_eq,unit]
    rcases lt_trichotomy j i with h|rfl|h
    · rw [if_neg h.ne]
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (show j.val + 1 ≤ i.val from h)
      rw [ek, Nat.add_assoc,pow_add,Nat.mul_div_cancel_left _ (by exact pow_pos (by decide) _),
        pow_add,pow_one,Nat.mul_mod_right]
    · rw [if_pos rfl,Nat.div_self (pow_pos (by decide) _)]
    · rw [if_neg h.ne', Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  simp [val,e,ite_smul]

lemma combine {k b d : ℕ} (a : I → V) (r m : ℕ → ℕ)
    (hr : ∀ i < k, r i ≤ d) (hm : ∀ i < k, Bnd (m i) b) (lim : k*(d*b) < 1099511627776) :
    let z := accum (fun i => r i * m i) k
    Bnd z (k*(d*b)) ∧ val a z = ∑ i ∈ Finset.range k, r i • val a (m i) := by
  have bd (i : I) : (∑ j ∈ Finset.range k, r j * lane (m j) i) ≤ k*(d*b) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, d*b := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul (hr j (Finset.mem_range.mp hj)) (hm j (Finset.mem_range.mp hj) i)
      _ = _ := by simp
  dsimp only
  rw [acc]
  have e := noCarry r m (k:=k) (fun i => lt_of_le_of_lt (bd i) lim)
  refine ⟨fun i => (e i).le.trans (bd i),?_⟩
  simp only [val, e, Finset.sum_smul, mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

lemma collect {k b : ℕ} (a : I → V) (m : ℕ → ℕ)
    (hm : ∀ i < k, Bnd (m i) b) (lim : k*b < 1099511627776) :
    Bnd (accum m k) (k*b) ∧ val a (accum m k) = ∑ i ∈ Finset.range k, val a (m i) := by
  simpa only [one_mul,one_smul] using
    combine a (fun _ => 1) m (d:=1) (fun _ _ => le_rfl) hm (by simpa using lim)

lemma scale {b d z : ℕ} (a : I → V) (h : Bnd z b) (lim : d*b < 1099511627776) :
    Bnd (d*z) (d*b) ∧ val a (d*z) = d • val a z := by
  simpa [acc] using combine a (fun _ => d) (fun _ => z) (k:=1) (d:=d)
    (fun _ _ => le_rfl) (fun _ _ => h) (by simpa using lim)

lemma val_low {a : I → V} (ha : killed a) (z : ℕ) : val a (low z) = val a z := by
  let r := cut (z-32*quo z)
  have he : low z = if z == r + 32 * quo z then r else z := rfl
  rw [he]; split
  next hz =>
    have qq := scale (d:=32) a (quo_ok z) (by decide)
    have hq : val a (32 * quo z) = 0 := by
      rw [qq.2, val, Finset.smul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm,ha i,smul_zero]
    have bound (j : ℕ) (_ : j < 2) : Bnd (if j=0 then r else 32*quo z) (32*32767) := by
      split
      · exact fun i => le_trans (simple _ i) (by decide)
      exact qq.1
    have e := (collect a _ bound (by decide)).2
    have h : val a (r + 32*quo z) = val a r + val a (32 * quo z) := by
      rw [show r + 32 * quo z =
        accum (fun j => if j=0 then r else 32*quo z) 2 by simp [acc,Finset.sum_range_succ],e]
      simp [Finset.sum_range_succ]
    rw [hq, add_zero,← eq_of_beq hz] at h
    exact h.symm
  rfl

lemma mix_val {a : I → V} (ha : killed a) (z : ℕ) {m : ℕ → ℕ}
    (hm : ∀ i < 1024, Bnd (m i) 31) :
    val a (mix z m) = lin (fun i => val a (m i)) z := by
  rw [mix,val_low ha]
  have e := combine a (dig z) m (d:=31)
    (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 32))) hm (by decide)
  change val a (accum (fun i => dig z i * m i) 1024) = _
  rw [e.2,Finset.sum_range]
  rfl
end C32
