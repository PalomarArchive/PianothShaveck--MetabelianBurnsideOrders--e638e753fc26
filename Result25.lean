module
public import Order25
public import Result

@[expose] public section
open OMA.S_mo_485088
namespace C25
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
local instance nonzero (i : I) : NeZero (dd i) := ⟨(dd_props i).1.ne'⟩
abbrev Product25 := (i : I) → ZMod (dd i)
def isoMap : Product25 →+ Q where
  toFun z := total fun i => (z i).val
  map_zero' := by simp [total]
  map_add' z w := by
    unfold total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (z i + w i).val • basis i = _
    rw [ZMod.val_add,smod _ (ann i),add_smul]

theorem factors25 : Nonempty
    (Additive (Group.Abelianization (Subgroup.derivedSeries (B 2 25) 1)) ≃+ Product25) := by
  have h : Nonempty (Q ≃+ Additive (Group.Abelianization (Subgroup.derivedSeries (B 2 25) 1))) :=
    FactorBridge.iso (Subgroup.derivedSeries (B 2 25) 1) Binary.secW Binary.sec_proj Binary.sec_one
  have he (z : Product25) : isoMap z = encode (fun i => ⟨(z i).val,(z i).val_lt⟩) := rfl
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

theorem commutator_structure :
    Nonempty (Additive (commutator (H 2 25 2)) ≃+ Product25) := by
  obtain ⟨f⟩ := _root_.Cert.derived_bridge (B 2 25)
  obtain ⟨g⟩ := factors25
  let e : Additive (Group.Abelianization (Subgroup.derivedSeries (B 2 25) 1)) ≃+
      Additive (commutator (H 2 25 2)) :=
    { toFun := fun x => Additive.ofMul (f x.toMul)
      invFun := fun x => Additive.ofMul (f.symm x.toMul)
      left_inv := fun x => congrArg Additive.ofMul (f.symm_apply_apply x.toMul)
      right_inv := fun x => congrArg Additive.ofMul (f.apply_symm_apply x.toMul)
      map_add' := fun x y => congrArg Additive.ofMul (f.map_mul x.toMul y.toMul) }
  exact ⟨e.symm.trans g⟩

#check order_25
#print axioms OMA.stepOrder
#print axioms order_25
#print axioms commutator_structure
#print axioms GeneralCert.exactOrder
end
end C25
