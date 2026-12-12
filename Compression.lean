module
public import Mathlib.Algebra.BigOperators.Fin
public import Flat

@[expose] public section
open OMA.S_mo_485088
namespace Binary
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V]
variable (f : Lab n V)

lemma orbit (g t : A n) (w : Words 2) (i : ℕ) :
    Norm f g (t*g^i) w = Norm f g t w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← ih]
    generalize t * g ^ i = b
    let F (k : ℕ) := c f (b*g^k) w
    have e := (Finset.sum_range_succ' F n).symm.trans (Finset.sum_range_succ F n)
    have h : F n = F 0 := by simp [F,torsion]
    rw [h] at e
    simpa only [F,pow_succ',← mul_assoc, Norm] using add_right_cancel e

lemma repeat_sum (g t : A n) (w : Words 2) (l k : ℕ) (hl : g^l = 1) :
    (∑ j ∈ Finset.range (l*k), c f (t*g^j) w) =
      k • (∑ j ∈ Finset.range l, c f (t*g^j) w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,add_smul,one_smul]
    simp only [pow_add,pow_mul,hl,one_pow,one_mul]

lemma reindex (g t : A n) (w : Words 2) (r : ℕ) (hr : Nat.Coprime r n) :
    Norm f (g^r) t w = Norm f g t w := by
  let e (i : Fin n) : Fin n := ⟨r*i.val%n,Nat.mod_lt _ (NeZero.pos n)⟩
  have bi : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨?_,rfl⟩
    intro i j h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hr.symm
      (show r*i.val ≡ r*j.val [MOD n] from congrArg Fin.val h)).eq_of_lt_of_lt i.isLt j.isLt)
  unfold Norm
  rw [Finset.sum_range,Finset.sum_range]
  have eq := Equiv.sum_comp (Equiv.ofBijective e bi) (fun j : Fin n => c f (t*g^j.val) w)
  simpa only [Equiv.ofBijective_apply,e,modpow (torsion _),pow_mul] using eq

theorem transfer (hy : Vertical f) (hw : Wrap f) {g : A n}
    (good : Flat f g ∧ Power f g) (r : ℕ) (hr : Nat.Coprime r n) :
    Flat f (g^r) ∧ Power f (g^r) := by
  constructor
  · intro t
    rw [reindex f _ _ _ r hr,reindex f _ _ _ r hr,good.1 t]
  · intro t
    rw [reindex f _ _ _ r hr]
    have z : Norm f g t (secW g ^ r) = 0 := by
      rw [np]; exact Finset.sum_eq_zero fun j _ => good.2 _
    rw [via_x f hy hw good.1,map_pow,sec_proj] at z
    rw [via_x f hy hw good.1,sec_proj]
    exact z

lemma torsion_cost (h : rel n ≤ f.ker) (t : A n) : n • c f t x = 0 := by
  have ht := (gauge f h).2.1
  have hf := (necessary f h 1).1
  have step (a : A n) : n • c f (a*Y n) x = n • c f a x := by
    simpa [Norm] using hf a
  obtain ⟨i,j,e⟩ : ∃ i j, pos n i j = t := ⟨_,_,recover t⟩
  rw [← e]
  clear e
  induction j with
  | zero => simp [pos,ht i]
  | succ j ih => rw [pos,pow_succ,← mul_assoc,step]; exact ih

def line (E : A n → V) (g t : A n) : V :=
  ∑ j ∈ Finset.range n, E (t*g^j)
def strip (E : A n → V) (g t : A n) : V :=
  ∑ i ∈ Finset.range (xy g).1.val, line E g (t*X n^i)
lemma strip_eq (hy : Vertical f) (g t : A n) :
    Norm f g t (secW g) = strip (fun a => c f a x) g t := by
  rw [secW,nm,np,np]
  simp only [norm_y f hy, Finset.sum_const_zero,add_zero]
  rfl
lemma reverse_strip (hy : Vertical f) (g t : A n) :
    Norm f g t (y ^ (xy g).2.val * x ^ (xy g).1.val) =
      strip (fun a => c f a x) g (t * Y n ^ (xy g).2.val) := by
  rw [nm,np,np,map_pow]
  simp only [norm_y f hy,Finset.sum_const_zero,zero_add]
  rfl

/-- A compressed set of displacements and starts can be chosen independently. -/
theorem compressed (G : Set (A n)) (S : A n → Set (A n))
    (cover : ∀ b : A n, ∃ g ∈ G, ∃ r : ℕ, Nat.Coprime r n ∧ b = g^r)
    (starts : ∀ g ∈ G, ∀ b : A n, ∃ t ∈ S g, ∃ i : ℕ, b = t*g^i) :
    rel n ≤ f.ker ↔ Vertical f ∧ Tree f ∧ Wrap f ∧
      ∀ g ∈ G, ∀ t ∈ S g, line (fun a => c f a x) g (t * Y n) =
        line (fun a => c f a x) g t ∧ strip (fun a => c f a x) g t = 0 := by
  rw [reduced]
  refine ⟨fun ⟨hy,ht,hw,hg⟩ => ⟨hy, ht, hw, fun g _ t _ =>
    ⟨(hg g).1 t, (strip_eq f hy g t).symm.trans ((hg g).2 t)⟩⟩,?_⟩
  rintro ⟨hy,ht,hw,h⟩
  refine ⟨hy,ht,hw,fun b => ?_⟩
  obtain ⟨g,hg,r,hr,rfl⟩ := cover b
  apply transfer f hy hw _ r hr
  constructor
  · intro a
    obtain ⟨t,htt,i,rfl⟩ := starts g hg a
    rw [mul_right_comm,orbit,orbit]
    exact (h g hg t htt).1
  · intro a
    obtain ⟨t,htt,i,rfl⟩ := starts g hg a
    rw [orbit,strip_eq f hy]
    exact (h g hg t htt).2

#print axioms compressed
end
end Binary
