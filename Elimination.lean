module
public import Algorithms
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/- Algebraic invariants for the optional external elimination algorithms.
   None of these algorithms is trusted by Cert.order_16. -/
namespace Elimination
variable {V : Type} [AddCommGroup V] {n : ℕ}

theorem plusPivot (pivot row : V) (c : ℕ) :
    (pivot = 0 ∧ row + c • pivot = 0) ↔ (pivot = 0 ∧ row = 0) := by
  by_cases h : pivot = 0 <;> simp [h]

theorem modScale (v : V) (hv : n • v = 0) (k : ℕ) : (k % n) • v = k • v := by
  calc
    _ = (k%n) • v + (k/n) • (n • v) := by simp [hv]
    _ = _ := by rw [← mul_smul,mul_comm (k/n),← add_smul,Nat.mod_add_div]

theorem unitScale (v : V) (hv : n • v = 0) {u r : ℕ} (h : r*u % n = 1) :
    u • v = 0 ↔ v = 0 := by
  refine ⟨fun e => ?_,by rintro rfl; simp⟩
  have t := modScale v hv (r*u)
  rw [h,one_smul,mul_smul,e,smul_zero] at t
  exact t

theorem swapColumns {I : Type} [Fintype I] (σ : I ≃ I) (r : I → ℕ) (v : I → V) :
    (∑ i, r (σ i) • v (σ i)) = ∑ i, r i • v i :=
  Equiv.sum_comp σ (fun i => r i • v i)

/-- Substitution of a unit pivot after normalization and elimination. -/
def splitPivot {U : Type} (pivot : U → V) (other : U → Prop) :
    {z : V × U // z.1 + pivot z.2 = 0 ∧ other z.2} ≃ {u // other u} where
  toFun z := ⟨z.val.2,z.property.2⟩
  invFun u := ⟨(-pivot u.val,u.val),by simp [u.property]⟩
  left_inv z := Subtype.ext (Prod.ext (eq_neg_of_add_eq_zero_left z.property.1).symm rfl)
  right_inv _ := rfl

/-- After a pivot d | n has been normalized, precisely its n/d multiples
    cancel the pivot coordinate. All tails generated in the kernel
    are supplied by one annihilator row and later rows. -/
theorem annihilatorTail {d : ℕ} (hd : d ∣ n) (hp : 0 < d)
    (tail : V) (later : AddSubgroup V) (z : V) :
    (∃ k : ℕ, n ∣ d*k ∧ z - k • tail ∈ later) ↔
      (∃ j : ℕ, z - j • ((n/d) • tail) ∈ later) := by
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨j,rfl⟩ := (Nat.div_dvd_iff_dvd_mul hd hp).mpr hk
    exact ⟨j,by rwa [← mul_smul,mul_comm j]⟩
  · rintro ⟨j,h⟩
    exact ⟨n/d*j,(Nat.div_dvd_iff_dvd_mul hd hp).mp (dvd_mul_right _ _),
      by rwa [mul_comm,mul_smul]⟩

/-- Division of a whole residual by p. Each free coordinate contributes
    p lifts of a prescribed residue modulo m. -/
def lifts {p m : ℕ} (_hp : 0 < p) (hm : 0 < m) : Fin (p*m) ≃ Fin m × Fin p where
  toFun x := ⟨⟨x.val%m,Nat.mod_lt _ hm⟩,
    ⟨x.val/m,(Nat.div_lt_iff_lt_mul hm).mpr x.isLt⟩⟩
  invFun y := ⟨y.1.val + m*y.2.val,by
    have := Nat.mul_le_mul_right m y.2.isLt
    rw [Nat.succ_mul] at this
    have h := y.1.isLt
    rw [mul_comm m]; omega⟩
  left_inv x := Fin.ext (Nat.mod_add_div _ _)
  right_inv y := by
    apply Prod.ext <;> apply Fin.ext
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt y.1.isLt)
    · exact (Nat.add_mul_div_left _ _ hm).trans (by rw [Nat.div_eq_of_lt y.1.isLt,zero_add])

theorem divideRow {I : Type} [Fintype I] {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (r : I → ℕ) (x : I → Fin (p*m)) :
    p*m ∣ (∑ i, (p*r i)*(x i).val) ↔
    m ∣ (∑ i, r i * ((lifts hp hm (x i)).1.val)) := by
  simp only [mul_assoc,← Finset.mul_sum,mul_dvd_mul_iff_left (Nat.ne_of_gt hp)]
  have he : (∑ i, r i * (x i).val) ≡
      (∑ i, r i * ((x i).val%m)) [MOD m] := by
    classical
    generalize (Finset.univ : Finset I) = s
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a s hs ih =>
      rw [Finset.sum_insert hs,Finset.sum_insert hs]
      exact Nat.ModEq.add (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm) ih
  change m ∣ (∑ i, r i * (x i).val) ↔ m ∣ (∑ i, r i * ((x i).val%m))
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,show _ = _ from he]

#print axioms divideRow
#print axioms annihilatorTail
end Elimination
