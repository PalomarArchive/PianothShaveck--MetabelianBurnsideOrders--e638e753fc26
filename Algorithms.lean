module
public import Compression

@[expose] public section
open OMA.S_mo_485088
namespace Binary
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] (f : Lab n V)

lemma reindexPeriod (g t : A n) (w : Words 2) (r : ℕ) (hr : Nat.Coprime r (orderOf g)) :
    Norm f (g^r) t w = Norm f g t w := by
  let l := orderOf g
  have hd : l ∣ n := orderOf_dvd_of_pow_eq_one (torsion g)
  have hl := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have he : g^l = 1 := pow_orderOf_eq_one _
  have he' : (g^r)^l = 1 := by rw [pow_right_comm,he,one_pow]
  let e (i : Fin l) : Fin l := ⟨r*i.val%l,Nat.mod_lt _ hl⟩
  have bi : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨?_,rfl⟩
    intro i j h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hr.symm
      (show r*i.val ≡ r*j.val [MOD l] from congrArg Fin.val h)).eq_of_lt_of_lt i.isLt j.isLt)
  have expand (u : A n) (hu : u^l = 1) : Norm f u t w =
      (n/l) • ∑ j ∈ Finset.range l, c f (t*u^j) w := by
    have q := repeat_sum f u t w l (n/l) hu
    rw [Nat.mul_div_cancel' hd] at q; exact q
  rw [expand _ he',expand _ he,Finset.sum_range,Finset.sum_range]
  have eq := Equiv.sum_comp (Equiv.ofBijective e bi) (fun j : Fin l => c f (t*g^j.val) w)
  have a : (∑ j : Fin l, c f (t*(g^r)^j.val) w) =
      ∑ j : Fin l, c f (t*g^j.val) w := by
    simpa only [Equiv.ofBijective_apply,e,modpow he,pow_mul] using eq
  rw [a]

theorem transferPeriod (hy : Vertical f) (hw : Wrap f) {g : A n}
    (good : Flat f g ∧ Power f g) (r : ℕ) (hr : Nat.Coprime r (orderOf g)) :
    Flat f (g^r) ∧ Power f (g^r) := by
  constructor
  · intro t
    rw [reindexPeriod f _ _ _ r hr,reindexPeriod f _ _ _ r hr,good.1 t]
  · intro t
    rw [reindexPeriod f _ _ _ r hr]
    have z : Norm f g t (secW g ^ r) = 0 := by
      rw [np]; exact Finset.sum_eq_zero fun j _ => good.2 _
    rw [via_x f hy hw good.1,map_pow,sec_proj] at z
    rw [via_x f hy hw good.1,sec_proj]
    exact z

lemma stripX (hn : 1 < n) (t : A n) :
    strip (fun b => c f b x) (X n) t = c f t (x^n) := by
  have e : (1 : ZMod n).val = 1 := by
    simpa [Nat.mod_eq_of_lt hn] using ZMod.val_natCast n 1
  rw [strip,xy_X]
  simp only [e, Finset.sum_range_one,pow_zero,mul_one]
  rw [cp]
  rfl

theorem smithRows (hn : 1 < n) (G : Set (A n)) (S : A n → Set (A n))
    (hx : X n ∈ G)
    (cover : ∀ b : A n, ∃ g ∈ G, ∃ r : ℕ, Nat.Coprime r (orderOf g) ∧ b = g^r)
    (starts : ∀ g ∈ G, ∀ b : A n, ∃ t ∈ S g, ∃ i : ℕ, b = t*g^i) :
    rel n ≤ f.ker ↔ Vertical f ∧ Tree f ∧
      ∀ g ∈ G, ∀ t ∈ S g, line (fun a => c f a x) g (t * Y n) =
        line (fun a => c f a x) g t ∧ strip (fun a => c f a x) g t = 0 := by
  rw [reduced]
  refine ⟨fun ⟨hy,ht,_,hg⟩ => ⟨hy,ht,fun g _ t _ =>
    ⟨(hg g).1 t, (strip_eq f hy g t).symm.trans ((hg g).2 t)⟩⟩,?_⟩
  rintro ⟨hy,ht,h⟩
  have good (g) (hg : g ∈ G) : Flat f g ∧ Power f g := by
    constructor
    · intro a
      obtain ⟨t,htt,i,rfl⟩ := starts g hg a
      rw [mul_right_comm,orbit,orbit]
      exact (h g hg t htt).1
    · intro a
      obtain ⟨t,htt,i,rfl⟩ := starts g hg a
      rw [orbit,strip_eq f hy]
      exact (h g hg t htt).2
  have hw : Wrap f := by
    intro a; rw [← stripX f hn,← strip_eq f hy]
    exact (good _ hx).2 _
  refine ⟨hy,ht,hw,fun b => ?_⟩
  obtain ⟨g,hg,r,hr,rfl⟩ := cover b
  exact transferPeriod f hy hw (good g hg) r hr

theorem triangularRows (S : A n → Set (A n))
    (starts : ∀ g b : A n, ∃ t ∈ S g, ∃ i : ℕ, b = t*g^i) :
    rel n ≤ f.ker ↔ Vertical f ∧ Tree f ∧ Wrap f ∧
      ∀ g, ∀ t ∈ S g, line (fun a => c f a x) g (t * Y n) =
        line (fun a => c f a x) g t ∧
        Norm f g t (y ^ (xy g).2.val * x ^ (xy g).1.val) = 0 := by
  rw [reduced]
  constructor
  · rintro ⟨hy,ht,hw,hg⟩
    refine ⟨hy,ht,hw,fun g t _ => ⟨(hg g).1 _,?_⟩⟩
    rw [reverse_strip f hy,← strip_eq f hy]; exact (hg g).2 _
  rintro ⟨hy,ht,hw,h⟩
  refine ⟨hy,ht,hw,fun g => ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨t,htt,i,rfl⟩ := starts g a
    rw [mul_right_comm,orbit,orbit]
    exact (h g t htt).1
  · intro a
    let b := Y n ^ (xy g).2.val
    obtain ⟨t,htt,i,he⟩ := starts g (a*b⁻¹)
    have e : a = t * b * g ^ i := by rw [mul_right_comm,← he,inv_mul_cancel_right]
    rw [e,orbit,strip_eq f hy]
    have hz := (h g t htt).2
    rw [reverse_strip f hy] at hz
    exact hz
#print axioms smithRows
#print axioms triangularRows
end
end Binary
