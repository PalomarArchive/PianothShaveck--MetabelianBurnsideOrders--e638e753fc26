module
public import SingleStart
public import Rows32
public import All32

@[expose] public section
open OMA.S_mo_485088 Binary
namespace C32
noncomputable section
abbrev A32 := A 32
def pt (i : ℕ) := pos 32 (i%32) (i/32)
def ix (a : A32) : I := ⟨(xy a).1.val + 32*(xy a).2.val, by
  have e := (xy a).1.val_lt
  have f := (xy a).2.val_lt
  omega⟩
lemma pt_ix (a : A32) : pt (ix a) = a := by
  have e := (xy a).1.val_lt
  unfold pt ix
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt e,zero_add]
  exact recover a
lemma ix_pt {i : ℕ} (h : i < 1024) : (ix (pt i)).val = i := by
  simp only [pt,ix,xy_pos,ZMod.val_natCast]
  omega
lemma point_move (t g j : ℕ) : pt (go t g j) = pt t * pt g ^ j := by
  apply (grid 32).injective
  change xy (pt (go t g j)) = xy (pt t * pt g ^ j)
  have e : xy (pt g ^ j) = j • xy (pt g) := by simp [xy]
  rw [xy_mul,e]
  have h (a b : ℕ) : pt (xyI a b) = pos 32 (a%32) (b%32) := by
    unfold pt xyI
    rw [show (a%32+32*(b%32))%32 = a%32 by omega,
        show (a%32+32*(b%32))/32 = b%32 by omega]
  have cast (a : ℕ) : ((a%32 : ℕ) : ZMod 32) = a := by
    simpa only [ZMod.val_natCast] using ZMod.natCast_zmod_val (a : ZMod 32)
  rw [go,h,xy_pos]
  unfold pt
  rw [xy_pos,xy_pos]
  ext <;> simp [cast,nsmul_eq_mul,mul_comm]
@[simp] lemma pt0 : pt 0 = 1 := by simp [pt,pos]
@[simp] lemma pt1 : pt 1 = X 32 := by
  change X 32 ^ 1 * Y 32 ^ 0 = _
  simp
@[simp] lemma pt32 : pt 32 = Y 32 := by
  change X 32 ^ 0 * Y 32 ^ 1 = _
  simp
lemma gen_bound (k : ℕ) (hk : k < 94) : gen k < 1024 := by
  have e := chkL_ok k hk
  simp only [chkL,Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1
lemma cover (b : A32) : ∃ k < 94, ∃ r : ℕ, Nat.Coprime r 32 ∧ b = pt (gen k)^r := by
  have h := chkG_ok _ (ix b).isLt
  simp only [chkG,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨_,h.1.1,multG (ix b),?_,?_⟩
  · have hp : Nat.Prime 2 := by decide
    have h2 : (multG (ix b)).Coprime 2 := (hp.coprime_iff_not_dvd.mpr
      (by rw [Nat.dvd_iff_mod_eq_zero]; exact h.1.2)).symm
    exact h2.pow_right 5
  · have e := congrArg pt h.2
    rw [point_move,pt0,one_mul,pt_ix] at e
    exact e.symm

lemma starts (g : ℕ) (b : A32) : ∃ t < 32 * height g, ∃ i : ℕ, b = pt t * pt g ^ i := by
  let v := g / 32
  by_cases hv : v = 0
  · have eq : height g = 32 := by simp [height, show g/32=0 from hv]
    exact ⟨ix b,by rw [eq]; exact (ix b).isLt,0,by simp [pt_ix]⟩
  let i := (xy b).2.val / v
  let a := b * (pt g ^ i)⁻¹
  have ha : a * pt g ^ i = b := inv_mul_cancel_right _ _
  have hay : (xy a).2 = (((xy b).2.val % v : ℕ) : ZMod 32) := by
    have e := congrArg (fun z => (xy z).2) ha
    have p : xy (pt g ^ i) = i • xy (pt g) := by simp [xy]
    change (xy (a * pt g ^ i)).2 = (xy b).2 at e
    rw [xy_mul,p] at e
    change (xy a).2 + i • (xy (pt g)).2 = _ at e
    simp only [pt,xy_pos,nsmul_eq_mul] at e
    apply add_right_cancel (b:= (i : ZMod 32) * (v : ZMod 32))
    rw [show (xy a).2 + (i : ZMod 32) * (v : ZMod 32) = (xy b).2 from e,
       ← Nat.cast_mul,← Nat.cast_add, mul_comm i v, Nat.mod_add_div,ZMod.natCast_zmod_val]
  refine ⟨ix a,?_,i,by rw [pt_ix,ha]⟩
  have eq : height g = v := by simp [height,show g/32 ≠ 0 from hv,v]
  have e := (xy a).1.val_lt
  have f : (xy a).2.val < v := by
    rw [hay,ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.pos_of_ne_zero hv))
  rw [eq]
  unfold ix
  dsimp only
  omega
end
end C32
