module
public import Factors
public import Period
public import Criterion

@[expose] public section
open OMA.S_mo_485088
namespace Cert
noncomputable section

theorem derived_bridge (G : Type) [Group G] :
    Nonempty (Group.Abelianization (Subgroup.derivedSeries G 1) ≃*
      commutator (G ⧸ Subgroup.derivedSeries G 2)) := by
  let K := Subgroup.derivedSeries G 1
  let p := QuotientGroup.mk' (Subgroup.derivedSeries G 2)
  let f := p.comp K.subtype
  have hr : f.range = commutator (G ⧸ Subgroup.derivedSeries G 2) := by
    have hh : f.range = (commutator G).map p := by
      ext z
      exact ⟨fun ⟨w, hw⟩ => ⟨w.val,w.property,hw⟩,fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩⟩
    rw [hh,map_commutator_eq,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
    rfl
  have hk : f.ker = commutator K := by
    have he : ⁅K,K⁆.subgroupOf K = commutator K := by
      rw [← Subgroup.map_subtype_commutator]
      ext x
      change (x : G) ∈ (commutator K).map K.subtype ↔ _
      exact ⟨fun ⟨y, hy, e⟩ => (K.subtype_injective e) ▸ hy,
        fun h => ⟨x, h, rfl⟩⟩
    rw [← he]
    ext x
    change p x.val = 1 ↔ x.val ∈ Subgroup.derivedSeries G 2
    exact QuotientGroup.eq_one_iff _
  change Nonempty ((K ⧸ commutator K) ≃* _)
  rw [← hr]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivRange f)⟩

theorem commutator_structure :
    Nonempty (Additive (commutator (H 2 16 2)) ≃+ Product16) := by
  obtain ⟨f⟩ := derived_bridge (B 2 16)
  obtain ⟨g⟩ := factors16
  let e : Additive (Group.Abelianization (Subgroup.derivedSeries (B 2 16) 1)) ≃+
      Additive (commutator (H 2 16 2)) :=
    { toFun := fun x => Additive.ofMul (f x.toMul)
      invFun := fun x => Additive.ofMul (f.symm x.toMul)
      left_inv := fun x => congrArg Additive.ofMul (f.symm_apply_apply x.toMul)
      right_inv := fun x => congrArg Additive.ofMul (f.apply_symm_apply x.toMul)
      map_add' := fun x y => congrArg Additive.ofMul (f.map_mul x.toMul y.toMul) }
  exact ⟨e.symm.trans g⟩

#check order_16
#print axioms OMA.stepOrder
#print axioms order_16
#print axioms commutator_structure
#print axioms GeneralCert.exactOrder
end
end Cert
