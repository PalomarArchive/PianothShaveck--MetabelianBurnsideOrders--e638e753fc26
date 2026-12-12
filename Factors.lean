module
public import Order

@[expose] public section
-- Reuse the identification proof of MO-485088 up to the kernel equality.
namespace OMA.S_mo_485088.FactorBridge
noncomputable section
variable {D V : Type} [Group D] [AddCommGroup V] {d n m : ℕ}

abbrev bq (d n : ℕ) := QuotientGroup.mk' (powers d n)

lemma nth (x : B d n) : x ^ n = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powers d n) x
  rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact Subgroup.subset_normalClosure ⟨w, rfl⟩

section Calculus
variable (p : Words d →* D) (f : Edges D d →+ V)
lemma stepTrace (w : Words d) : (trace p w).step = p w := by
  let st : Walk D (Edges D d) →* D := ⟨⟨Walk.step, rfl⟩, fun _ _ => rfl⟩
  have eq : st.comp (trace p) = p := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, trace, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun eq w

def C (a : D) (w : Words d) := f ((trace p w).cost a)

lemma cmul (a : D) (u w : Words d) :
    C p f a (u*w) = C p f a u + C p f (a*p u) w := by
  unfold C
  rw [map_mul]
  change f ((trace p u).cost a + (trace p w).cost (a * (trace p u).step)) = _
  rw [map_add, stepTrace]

lemma cgen (a : D) (i : Fin d) :
    C p f a (FreeGroup.of i) = f (FreeAbelianGroup.of (a,i)) := by
  unfold C trace
  rw [FreeGroup.lift_apply_of]

lemma cone (a : D) : C p f a 1 = 0 := by
  unfold C
  rw [map_one]
  exact map_zero f

lemma cpow (a : D) (w : Words d) (k : ℕ) :
    C p f a (w^k) = ∑ j ∈ Finset.range k, C p f (a * p w ^ j) w := by
  induction k with
  | zero => simp [cone]
  | succ k ih => rw [pow_succ, cmul, ih, map_pow, Finset.sum_range_succ]

variable (s : D → Words d) (hs : ∀ a, p (s a) = a)
include hs in
lemma cloop (t a : D) (i : Fin d) :
    C p f t (loop p s a i) =
    C p f t (s a) + C p f (t*a) (FreeGroup.of i) - C p f t (s (a * p (FreeGroup.of i))) := by
  have e : loop p s a i * s (a * p (FreeGroup.of i)) = s a * FreeGroup.of i := by
    rw [loop, inv_mul_cancel_right]
  have h : p (loop p s a i) = 1 := by simp [loop, hs]
  apply eq_sub_of_add_eq
  have tc := congrArg (C p f t) e
  rw [cmul, cmul p f t (s a), h, mul_one, hs] at tc
  exact tc

-- A cocycle is determined by its values on edges.
lemma extend (T : D → Words d → V)
    (ht : ∀ a u w, T a (u*w) = T a u + T (a * p u) w)
    (hg : ∀ a i, T a (FreeGroup.of i) = 0) (w : Words d) (a : D) : T a w = 0 := by
  have one (b : D) : T b 1 = 0 := by
    have h := ht b 1 1
    rw [one_mul, map_one, mul_one] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  induction w using FreeGroup.induction_on generalizing a with
  | one => exact one a
  | of i => exact hg a i
  | inv_of i ih =>
    have h := ht a (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    rw [inv_mul_cancel, one, ih, add_zero] at h
    exact h.symm
  | mul u v hu hv => rw [ht, hu, hv, add_zero]

end Calculus

section Compression
variable (p : Words d →* D) (s : D → Words d) (hs : ∀ a, p (s a) = a)
  (f : Edges D d →+ V)

include hs in
lemma test (k : ℕ) :
    AddSubgroup.closure (rows p s k) ≤ f.ker ↔
      (∀ a, C p f 1 (s a) = 0) ∧ (∀ t w, C p f t (w^k) = 0) := by
  rw [AddSubgroup.closure_le]
  constructor
  · intro h
    refine ⟨fun a => h (Or.inl (Or.inl ⟨a,rfl⟩)), ?_⟩
    intro t w
    let g := p w
    let L := fun (b : D) (v : Words d) =>
      ∑ j ∈ Finset.range k, C p f (t * g^j * b) v
    have lm (b : D) (u v : Words d) :
        L b (u*v) = L b u + L (b * p u) v := by
      simp only [L, cmul, mul_assoc, Finset.sum_add_distrib]
    have lc (b : D) (i : Fin d) : L 1 (loop p s b i) = 0 := by
      have hh : f (∑ j ∈ Finset.range k, (trace p (loop p s b i)).cost (t*g^j)) = 0 :=
        h (Or.inr ⟨(t,g,b,i),rfl⟩)
      simpa only [L, mul_one, C, map_sum] using hh
    let T := fun (b : D) (v : Words d) => L 1 (s b) + L b v - L 1 (s (b*p v))
    have ht (b : D) (u v : Words d) :
        T b (u*v) = T b u + T (b*p u) v := by
      simp only [T, lm, map_mul, mul_assoc]
      abel
    have hg (b : D) (i : Fin d) : T b (FreeGroup.of i) = 0 := by
      have eq := lc b i
      simp only [L, cloop p f s hs, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, mul_one] at eq
      simpa only [T, L, mul_one] using eq
    have z := extend p T ht hg w 1
    have e : L 1 (s g) = 0 := by
      have q : C p f t (s g ^ k) = 0 := h (Or.inl (Or.inr ⟨(t,g),rfl⟩))
      rw [cpow, hs] at q
      simpa only [L, mul_one] using q
    have u : L 1 (s 1) = 0 := by
      have sp : p (s 1) = 1 := hs 1
      have b := extend p T ht hg (s 1) 1
      simp only [T, sp, mul_one, add_sub_cancel_left] at b
      exact b
    change L 1 (s 1) + L 1 w - L 1 (s (1*g)) = 0 at z
    rw [one_mul, u, e, zero_add, sub_zero] at z
    rw [cpow]
    simpa only [L, g, mul_one] using z
  · rintro ⟨a,b⟩ _ ((⟨u,rfl⟩|⟨⟨t,g⟩,rfl⟩)|⟨⟨t,g,c,i⟩,rfl⟩)
    · exact a u
    · exact b t (s g)
    · let u := loop p s c i
      have eu : p u = 1 := by simp [u, loop, hs]
      have h := b t (u * s g)
      have e := b t (s g)
      rw [cpow, hs] at e
      simp only [cpow, map_mul, eu, hs, one_mul, cmul, mul_one,
        Finset.sum_add_distrib, e, add_zero] at h
      change f (∑ j ∈ Finset.range k, (trace p u).cost (t*g^j)) = 0
      rw [map_sum]
      exact h

end Compression

section Identification

variable (K : Subgroup (B d n)) [K.Normal]

abbrev πK := (QuotientGroup.mk' K).comp (bq d n)

variable (s : (B d n ⧸ K) → Words d) (hs : ∀ a, πK K (s a) = a) (h1 : s 1 = 1)

abbrev A := Additive (Group.Abelianization K)
def ab (x : K) : A K := Additive.ofMul (Group.Abelianization.of x)

omit [K.Normal] in
lemma abmul (x y : K) : ab K (x*y) = ab K x + ab K y := by
  unfold ab
  rw [map_mul]
  rfl

omit [K.Normal] in
lemma abone : ab K 1 = 0 := by
  unfold ab
  rw [map_one]
  rfl

omit [K.Normal] in
lemma ontoAb : Function.Surjective (ab K) := by
  intro x
  exact (QuotientGroup.mk'_surjective (commutator K)) (Additive.toMul x)

def sch (hs : ∀ a, πK K (s a) = a) (a : B d n ⧸ K) (w : Words d) : K :=
  ⟨bq d n (s a * w * (s (a * πK K w))⁻¹), by
    have e : πK K (s a * w * (s (a * πK K w))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hs, hs, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp e⟩

def label (hs : ∀ a, πK K (s a) = a) :
    Edges (B d n ⧸ K) d →+ A K :=
  FreeAbelianGroup.lift fun z => ab K (sch K s hs z.1 (FreeGroup.of z.2))

include hs in
lemma telescope (a : B d n ⧸ K) (w : Words d) :
    C (πK K) (label K s hs) a w = ab K (sch K s hs a w) := by
  let T := fun b v => C (πK K) (label K s hs) b v - ab K (sch K s hs b v)
  apply sub_eq_zero.mp
  apply extend (πK K) T _ _ w a
  · intro b u v
    have e : sch K s hs b (u*v) =
        sch K s hs b u * sch K s hs (b * πK K u) v := by
      apply Subtype.ext
      change bq d n _ = bq d n _ * bq d n _
      rw [← map_mul, map_mul (πK K), ← mul_assoc b (πK K u) (πK K v)]
      simp only [mul_assoc, inv_mul_cancel_left]
    simp only [T, cmul, e, abmul]
    abel
  · intro b i
    simp only [T, cgen, label, FreeAbelianGroup.lift_apply_of, sub_self]

include hs h1 in
lemma vanishes :
    AddSubgroup.closure (rows (πK K) s n) ≤ (label K s hs).ker := by
  apply (test _ _ hs _ _).mpr
  constructor
  · intro a
    rw [telescope]
    have e : sch K s hs 1 (s a) = 1 := by
      apply Subtype.ext
      change bq d n _ = 1
      rw [h1, hs, one_mul, one_mul, mul_inv_cancel, map_one]
    rw [e, abone]
  · intro a w
    rw [telescope]
    have hw : πK K (w^n) = 1 := by
      rw [πK, MonoidHom.comp_apply, map_pow, nth, map_one]
    have e : sch K s hs a (w^n) = 1 := by
      apply Subtype.ext
      change bq d n _ = 1
      rw [hw, mul_one, map_mul, map_mul, map_pow, nth, mul_one, map_inv, mul_inv_cancel]
    rw [e, abone]

include hs h1 in
lemma ontoLabel : Function.Surjective (label K s hs) := by
  intro x
  obtain ⟨k, rfl⟩ := ontoAb K x
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (powers d n) k.val
  have hp : πK K w = 1 := by
    change QuotientGroup.mk' K (QuotientGroup.mk' _ w) = 1
    rw [hw]
    exact (QuotientGroup.eq_one_iff _).mpr k.property
  have e : sch K s hs 1 w = k := by
    apply Subtype.ext
    change bq d n _ = k.val
    rw [hp, mul_one, h1, one_mul, inv_one, mul_one]
    exact hw
  exact ⟨(trace (πK K) w).cost 1, (telescope K s hs 1 w).trans (congrArg (ab K) e)⟩

-- Conversely, any edge labels annihilating the rows come from the
-- abelianization of K, by descending the walk action to the Burnside group.
include hs in
lemma factor (f : Edges (B d n ⧸ K) d →+ V)
    (hf : AddSubgroup.closure (rows (πK K) s n) ≤ f.ker) :
    ∃ r : A K →+ V, r.comp (label K s hs) = f := by
  obtain ⟨zero, laws⟩ := (test _ _ hs _ _).mp hf
  let p := πK K
  let ρ : Words d →* Walk (B d n ⧸ K) V :=
    { toFun := fun w => ⟨p w, fun a => C p f a w⟩
      map_one' := by
        change Walk.mk (p 1) (fun a => C p f a 1) = Walk.mk 1 (fun _ => 0)
        simp only [map_one, cone]
      map_mul' := fun u v => by
        change Walk.mk (p (u*v)) (fun a => C p f a (u*v)) =
          Walk.mk (p u * p v) (fun a => C p f a u + C p f (a*p u) v)
        simp only [map_mul, cmul] }
  have hk : powers d n ≤ ρ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w,rfl⟩
    have ep : πK K (w^n) = 1 := by
      rw [πK, MonoidHom.comp_apply, map_pow, nth, map_one]
    change Walk.mk (πK K (w^n)) (fun a => C (πK K) f a (w^n)) = Walk.mk 1 (fun _ => 0)
    simp only [laws, ep]
  let R := QuotientGroup.lift (powers d n) ρ hk
  have st (x : K) : (R x.val).step = 1 := by
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (powers d n) x.val
    rw [← hw]
    change QuotientGroup.mk' K (QuotientGroup.mk' _ w) = 1
    rw [hw]
    exact (QuotientGroup.eq_one_iff _).mpr x.property
  let l : K →* Multiplicative V :=
    { toFun := fun x => Multiplicative.ofAdd ((R x.val).cost 1)
      map_one' := by
        change Multiplicative.ofAdd ((R 1).cost 1) = 1
        rw [map_one]
        rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd ((R (x.val*y.val)).cost 1) = _
        rw [map_mul]
        change Multiplicative.ofAdd ((R x.val).cost 1 + (R y.val).cost (1 * (R x.val).step)) = _
        rw [st, mul_one]
        rfl }
  let r : A K →+ V :=
    { toFun := fun x => ((Group.Abelianization.lift l) x.toMul).toAdd
      map_zero' := by simp
      map_add' := fun x y => by simp }
  refine ⟨r, ?_⟩
  apply FreeAbelianGroup.lift.symm.injective
  funext z
  obtain ⟨a,i⟩ := z
  change r (label K s hs (FreeAbelianGroup.of (a,i))) = f (FreeAbelianGroup.of (a,i))
  rw [label, FreeAbelianGroup.lift_apply_of]
  change ((Group.Abelianization.lift l) (Group.Abelianization.of (sch K s hs a (FreeGroup.of i)))).toAdd = _
  rw [Group.Abelianization.lift_apply_of]
  change C (πK K) f 1 (loop (πK K) s a i) = _
  rw [cloop _ _ _ hs, zero, zero, one_mul, cgen, zero_add, sub_zero]

include hs h1 in
theorem iso : Nonempty ((Edges (B d n ⧸ K) d ⧸ AddSubgroup.closure (rows (πK K) s n)) ≃+ A K) := by
  let U := AddSubgroup.closure (rows (πK K) s n)
  have e : U = (label K s hs).ker := by
    refine le_antisymm (vanishes K s hs h1) ?_
    have hf : U ≤ (QuotientAddGroup.mk' U).ker := by rw [QuotientAddGroup.ker_mk']
    obtain ⟨r,hr⟩ := factor K s hs _ hf
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff x).mp
    change QuotientAddGroup.mk' U x = 0
    rw [← hr, AddMonoidHom.comp_apply, (AddMonoidHom.mem_ker.mp hx), map_zero]
  change Nonempty ((Edges (B d n ⧸ K) d ⧸ U) ≃+ A K)
  rw [e]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (ontoLabel K s hs h1)⟩
end Identification
end
end OMA.S_mo_485088.FactorBridge

open OMA.S_mo_485088
namespace Cert
noncomputable section
local instance nonzero (i : I) : NeZero (dd i) := ⟨(dd_props i).1.ne'⟩
abbrev Product16 := (i : I) → ZMod (dd i)
def isoMap : Product16 →+ Q where
  toFun z := total fun i => (z i).val
  map_zero' := by simp [total]
  map_add' z w := by
    unfold total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (z i + w i).val • basis i = _
    rw [ZMod.val_add,smod _ (ann i),add_smul]

theorem factors16 : Nonempty
    (Additive (Group.Abelianization (Subgroup.derivedSeries (B 2 16) 1)) ≃+ Product16) := by
  have h : Nonempty (Q ≃+ Additive (Group.Abelianization (Subgroup.derivedSeries (B 2 16) 1))) :=
    FactorBridge.iso (Subgroup.derivedSeries (B 2 16) 1) Binary.secW Binary.sec_proj Binary.sec_one
  have he (z : Product16) : isoMap z = encode (fun i => ⟨(z i).val,(z i).val_lt⟩) := rfl
  have bij : Function.Bijective isoMap := by
    constructor
    · intro z w e
      rw [he, he] at e
      have hh := oneToOne e
      funext i
      exact ZMod.val_injective _ (congrArg Fin.val (congrFun hh i))
    · intro q'
      obtain ⟨t,rfl⟩ := onto q'
      refine ⟨fun i => ((t i).val : ZMod (dd i)),?_⟩
      rw [he]
      apply congrArg encode
      funext i
      apply Fin.ext
      exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (t i).isLt)
  obtain ⟨e⟩ := h
  exact ⟨e.symm.trans (AddEquiv.ofBijective isoMap bij).symm⟩

#print axioms factors16
end
end Cert
