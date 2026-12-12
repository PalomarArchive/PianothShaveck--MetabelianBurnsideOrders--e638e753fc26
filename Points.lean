module
public import Compression
public import Rows
public import TestsL

@[expose] public section
open OMA.S_mo_485088 Binary
namespace Cert
noncomputable section
abbrev A16 := A 16
def pt (i : ℕ) := pos 16 (i%16) (i/16)
def ix (a : A16) : I := ⟨(xy a).1.val + 16*(xy a).2.val, by
  have e := (xy a).1.val_lt
  have f := (xy a).2.val_lt
  omega⟩
lemma pt_ix (a : A16) : pt (ix a) = a := by
  have e := (xy a).1.val_lt
  unfold pt ix
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt e,zero_add]
  exact recover a
lemma ix_pt {i : ℕ} (h : i < 256) : (ix (pt i)).val = i := by
  simp only [pt,ix,xy_pos,ZMod.val_natCast]
  omega
lemma point_move (t g j : ℕ) : pt (go t g j) = pt t * pt g ^ j := by
  apply (grid 16).injective
  change xy (pt (go t g j)) = xy (pt t * pt g ^ j)
  have e : xy (pt g ^ j) = j • xy (pt g) := by simp [xy]
  rw [xy_mul,e]
  have h (a b : ℕ) : pt (xyI a b) = pos 16 (a%16) (b%16) := by
    unfold pt xyI
    rw [show (a%16+16*(b%16))%16 = a%16 by omega,
        show (a%16+16*(b%16))/16 = b%16 by omega]
  have cast (a : ℕ) : ((a%16 : ℕ) : ZMod 16) = a := by
    simpa only [ZMod.val_natCast] using ZMod.natCast_zmod_val (a : ZMod 16)
  rw [go,h,xy_pos]
  unfold pt
  rw [xy_pos,xy_pos]
  ext <;> simp [cast,nsmul_eq_mul,mul_comm]
@[simp] lemma pt0 : pt 0 = 1 := by simp [pt,pos]
@[simp] lemma pt1 : pt 1 = X 16 := by
  change X 16 ^ 1 * Y 16 ^ 0 = _
  simp
@[simp] lemma pt16 : pt 16 = Y 16 := by
  change X 16 ^ 0 * Y 16 ^ 1 = _
  simp
lemma gen_bound (k : ℕ) (hk : k < 46) : gen k < 256 := by
  have e := chkL_ok k hk
  simp only [chkL,Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1.1
lemma cover (b : A16) : ∃ k < 46, ∃ r : ℕ, Nat.Coprime r 16 ∧ b = pt (gen k)^r := by
  have h := chkG_ok _ (ix b).isLt
  simp only [chkG,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨_,h.1.1,multG (ix b),?_,?_⟩
  · have h2 : (multG (ix b)).Coprime 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; simp [h.1.2]
    exact h2.pow_right 4
  · have e := congrArg pt h.2
    rw [point_move,pt0,one_mul,pt_ix] at e
    exact e.symm

lemma starts (g : ℕ) (b : A16) : ∃ t < 16 * height g, ∃ i : ℕ, b = pt t * pt g ^ i := by
  let v := g / 16
  by_cases hv : v = 0
  · have eq : height g = 16 := by simp [height, show g/16=0 from hv]
    exact ⟨ix b,by rw [eq]; exact (ix b).isLt,0,by simp [pt_ix]⟩
  let i := (xy b).2.val / v
  let a := b * (pt g ^ i)⁻¹
  have ha : a * pt g ^ i = b := inv_mul_cancel_right _ _
  have hay : (xy a).2 = (((xy b).2.val % v : ℕ) : ZMod 16) := by
    have e := congrArg (fun z => (xy z).2) ha
    have p : xy (pt g ^ i) = i • xy (pt g) := by simp [xy]
    change (xy (a * pt g ^ i)).2 = (xy b).2 at e
    rw [xy_mul,p] at e
    change (xy a).2 + i • (xy (pt g)).2 = _ at e
    simp only [pt,xy_pos,nsmul_eq_mul] at e
    apply add_right_cancel (b:= (i : ZMod 16) * (v : ZMod 16))
    rw [show (xy a).2 + (i : ZMod 16) * (v : ZMod 16) = (xy b).2 from e,
       ← Nat.cast_mul,← Nat.cast_add, mul_comm i v, Nat.mod_add_div,ZMod.natCast_zmod_val]
  refine ⟨ix a,?_,i,by rw [pt_ix,ha]⟩
  have eq : height g = v := by simp [height,show g/16 ≠ 0 from hv,v]
  have e := (xy a).1.val_lt
  have f : (xy a).2.val < v := by
    rw [hay,ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.pos_of_ne_zero hv))
  rw [eq]
  unfold ix
  dsimp only
  omega
end
end Cert
