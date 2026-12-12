module
public import Semantics32

@[expose] public section
open OMA.S_mo_485088 Binary
namespace C32
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
abbrev Q := Edges A32 2 ⧸ rel 32
abbrev q : Lab 32 Q := QuotientAddGroup.mk' (rel 32)
lemma okq : rel 32 ≤ q.ker := by unfold q; rw [QuotientAddGroup.ker_mk']
def a (i : I) : Q := c q (pt i) x
lemma ka : killed a := fun _ => torsion_cost q okq _
lemma ra : represents a u q := by
  intro t ht
  exact val_unit a ⟨t,ht⟩
def basis (i : I) := val a (ww i)
lemma ann (i : I) : dd i • basis i = 0 := by
  have hc : mix (pp i) rr = low (dd i * ww i) := eq_of_beq (chkP_ok _ i.isLt)
  have he := congrArg (val a) hc.symm
  have hb : dd i * 31 < 1099511627776 := by have := (dd_props i).2.2; omega
  rw [val_low ka,(scale a (ww_ok i i.isLt) hb).2,mix_val ka _ rr_ok] at he
  refine he.trans ?_
  exact Finset.sum_eq_zero fun j _ => by dsimp only; rw [upperRow ka ra okq j,smul_zero]
lemma span (i : I) : lin basis (vv i) = a i := by
  have hc : mix (vv i) ww = u i := eq_of_beq (chkW_ok _ i.isLt)
  have he := congrArg (val a) hc
  rw [mix_val ka _ ww_ok, val_unit] at he
  exact he

abbrev Z := I → ZMod 32
def unitV (i : I) : Z := fun j => if i = j then 1 else 0
lemma ku : killed unitV := by
  intro i; ext j
  change (32:ℕ) • (unitV i j) = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
def dual : Lab 32 Z := FreeAbelianGroup.lift fun p =>
  if p.2 = 0 then val unitV (ff (ix p.1)) else 0
lemma representsDual : represents unitV ff dual := by
  intro t ht
  rw [show c dual (pt t) x = dual (FreeAbelianGroup.of (pt t,0)) from
    ch_gen (P 32) dual (pt t) 0]
  simp [dual,FreeAbelianGroup.lift_apply_of,ix_pt ht]
lemma dualOK : rel 32 ≤ dual.ker := by
  apply lowerRows ku representsDual
  intro t
  rw [show c dual t y = dual (FreeAbelianGroup.of (t,1)) from ch_gen (P 32) dual t 1]
  simp [dual,FreeAbelianGroup.lift_apply_of]
def phi : Q →+ Z := QuotientAddGroup.lift (rel 32) dual dualOK
lemma phi_a (i : I) : phi (a i) = val unitV (ff i) := (representsDual i i.isLt).symm
lemma phi_basis (i : I) : phi (basis i) = (32/dd i) • unitV i := by
  have hc : mix (ww i) ff = low ((32/dd i)*u i) := eq_of_beq (chkF_ok _ i.isLt)
  have he := congrArg (val unitV) hc
  have hb : 32/dd i * 31 < 1099511627776 := by
    have := Nat.div_le_self 32 (dd i); omega
  rw [val_low ku,(scale unitV (u_legal i i.isLt) hb).2,val_unit,
    mix_val ku _ ff_ok] at he
  rw [basis, val_lin a (ww_ok i i.isLt)]
  simp only [lin,map_sum,map_nsmul,phi_a]
  exact he

def total (r : I → ℕ) := ∑ i : I, r i • basis i
lemma every (z : Q) : ∃ r : I → ℕ, total r = z := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (rel 32) z
  change ∃ r, total r = q w
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨fun _ => 0,by simp [total]⟩
  | of p =>
    obtain ⟨b,i⟩ := p
    have e : q (FreeAbelianGroup.of (b,i)) = c q b (FreeGroup.of i) :=
      (ch_gen (P 32) q b i).symm
    rw [e]
    fin_cases i
    · refine ⟨fun i => dig (vv (ix b)) i,?_⟩
      have es := span (ix b)
      rw [a,pt_ix] at es
      exact es
    · exact ⟨fun _ => 0, by
        change total _ = c q b y
        rw [(gauge q okq).1 b]
        simp [total]⟩
  | neg p ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨fun i => (dd i-1)*r i,?_⟩
    rw [map_neg,← hr,eq_neg_iff_add_eq_zero]
    unfold total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    have e : (dd i-1)*r i + r i = r i*dd i := by
      rw [mul_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (dd_props i).1]
    rw [← add_smul,e,mul_smul,ann,smul_zero]
  | add v w hv hw =>
    obtain ⟨r,hr⟩ := hv
    obtain ⟨s,hs⟩ := hw
    exact ⟨fun i => r i + s i, by rw [map_add,← hr,← hs]; simp [total,add_smul,Finset.sum_add_distrib]⟩

abbrev Digits := (i : I) → Fin (dd i)
def encode (z : Digits) := total fun i => (z i).val
lemma onto : Function.Surjective encode := by
  intro z
  obtain ⟨r,rfl⟩ := every z
  refine ⟨fun i => ⟨r i % dd i, Nat.mod_lt _ (dd_props i).1⟩,?_⟩
  unfold encode total
  apply Finset.sum_congr rfl
  intro i _; exact smod _ (ann i) _
lemma readOff (z : Digits) (i : I) : phi (encode z) i = ↑((z i).val * (32/dd i)) := by
  simp [encode,total,map_sum,phi_basis,Finset.sum_apply,unitV,
    nsmul_eq_mul, mul_ite]
lemma oneToOne : Function.Injective encode := by
  intro z w he
  funext i
  have h := congrArg (fun v => (phi v i).val) he
  change (phi (encode z) i).val = (phi (encode w) i).val at h
  have hd := dd_props i
  have e := Nat.mul_div_cancel' hd.2.1
  have hp : 0 < 32 / dd i := Nat.div_pos hd.2.2 hd.1
  have bd (r : Fin (dd i)) : r.val * (32 / dd i) < 32 :=
    (Nat.mul_lt_mul_of_pos_right r.isLt hp).trans_eq e
  rw [readOff,readOff,ZMod.val_natCast,ZMod.val_natCast,
      Nat.mod_eq_of_lt (bd _),Nat.mod_eq_of_lt (bd _)] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp h)

def count : ℕ → ℕ
  | 0 => 1
  | k+1 => count k * dd k
lemma count_eq (k : ℕ) : count k = ∏ j ∈ Finset.range k, dd j := by
  induction k with
  | zero => simp [count]
  | succ k ih => rw [count, ih, Finset.prod_range_succ]

theorem derived_order : Nat.card Q = 2^2007 := by
  have h := Nat.card_congr (Equiv.ofBijective encode ⟨oneToOne,onto⟩)
  rw [← h, Nat.card_pi]
  simp only [Nat.card_fin]
  rw [← Finset.prod_range,← count_eq]
  decide +kernel

theorem order_32 : Nat.card (H 2 32 2) = 2^2017 := by
  rw [metabelian]
  change 32*32*Nat.card Q = _
  rw [derived_order]
  decide +kernel

#print axioms order_32
#print axioms oneToOne
#print axioms onto
end
end C32
