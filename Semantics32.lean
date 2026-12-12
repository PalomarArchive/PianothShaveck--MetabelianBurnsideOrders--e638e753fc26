module
public import Points32

@[expose] public section
open OMA.S_mo_485088 Binary
namespace C32
noncomputable section
variable {V : Type} [AddCommGroup V]
lemma ff_ok : Legal ff := by
  intro i hi
  have h := chkBase_ok i hi
  simp only [chkBase,small,Bool.and_eq_true,beq_iff_eq] at h
  exact compact h.1.1.2
lemma ww_ok : Legal ww := by
  intro i hi
  have h := chkBase_ok i hi
  simp only [chkBase,small,Bool.and_eq_true,beq_iff_eq] at h
  exact compact h.1.1.1
lemma rr_ok : Legal rr := by
  intro i hi
  have h := chkBase_ok i hi
  simp only [chkBase,small,Bool.and_eq_true,beq_iff_eq] at h
  exact compact h.1.2

variable {m : ℕ → ℕ} {a : I → V} {f : Lab 32 V}
def represents (a : I → V) (m : ℕ → ℕ) (f : Lab 32 V) :=
  ∀ t < 1024, val a (m t) = c f (pt t) x

lemma readLine (hm : Legal m) (hr : represents a m f) (g t : ℕ) :
    val a (along m g t) = Norm f (pt g) (pt t) x := by
  rw [(showLine a hm g t).2]
  apply Finset.sum_congr rfl
  intro j _
  rw [hr _ (go_lt _ _ _),point_move]

lemma readStrip (hm : Legal m) (hr : represents a m f) (g t : ℕ) :
    val a (across m g t) = strip (fun b => c f b x) (pt g) (pt t) := by
  have hx : (xy (pt g)).1.val = g%32 := by simp [pt,ZMod.val_natCast]
  rw [showStrip a hm,strip,hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [readLine hm hr, point_move,pt1]
  rfl

lemma checkSquare (ha : killed a) (hm : Legal m) (hr : represents a m f) (g t : ℕ) :
    val a (low (square m g t)) = 0 ↔
      Norm f (pt g) (pt t * Y 32) x = Norm f (pt g) (pt t) x := by
  rw [val_low ha,showSquare a hm]
  have z : 32 • val a (along m g t) = 0 := by
    unfold val
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm,ha i,smul_zero]
  have e : 31 • val a (along m g t) = -val a (along m g t) :=
    eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact z)
  rw [e,readLine hm hr,readLine hm hr,point_move,pt32,pow_one,← sub_eq_add_neg,sub_eq_zero]

lemma upperRow (ha : killed a) (hr : represents a u f) (h : rel 32 ≤ f.ker)
    (i : I) : val a (rr i) = 0 := by
  have he := chkR_ok _ i.isLt
  simp only [chkR,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  rw [he.2,row]
  split
  next ht =>
    rw [hr _ (by omega)]
    have e : pt (code i) = X 32 ^ code i := by
      simp [pt,pos,Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt ht]
    rw [e]; exact (gauge f h).2.1 _
  next =>
    dsimp only
    split
    · rw [val_low ha,readStrip u_legal hr,← strip_eq f (gauge f h).1]
      exact (necessary f h _).2 _
    · rw [checkSquare ha u_legal hr]
      exact (necessary f h _).1 _

lemma lowerRows (ha : killed a) (hr : represents a ff f) (hy : Vertical f) :
    rel 32 ≤ f.ker := by
  have hw : Wrap f := by
    intro t
    have e := chkBase_ok _ (ix t).isLt
    simp only [chkBase,Bool.and_eq_true,beq_iff_eq] at e
    have eq := congrArg (val a) e.2
    rw [val_zero,val_low ha,readLine ff_ok hr,pt_ix,pt1] at eq
    rw [cp]; exact eq
  rw [reduced]
  refine ⟨hy,?_,hw,?_⟩
  · intro i
    have e : pt (i%32) = X 32 ^ i := by
      unfold pt pos
      rw [show i%32/32=0 by omega, pow_zero,mul_one,Nat.mod_mod,modpow (torsion _)]
    rw [← e,← hr _ (by omega),eq_of_beq (chkTree_ok _ (Nat.mod_lt i (by decide))),val_zero]
  · intro b
    obtain ⟨k,hk,r,hc,rfl⟩ := cover b
    apply transfer f hy hw _ r hc
    have h := chkL_ok k hk
    simp only [chkL,Bool.and_eq_true] at h
    let g := gen k
    have hf : Flat f (pt g) := by
      intro t
      obtain ⟨s,hs,i,rfl⟩ := starts g t
      rw [mul_right_comm,orbit,orbit]
      apply (checkSquare ha ff_ok hr g s).mp
      have hh := allS k hk s hs
      simp only [chkS,eager_eq] at hh
      have z : low (square ff g s) = 0 := eq_of_beq hh
      rw [z,val_zero]
    refine ⟨hf,singleStart f hy hw hf ?_⟩
    rw [strip_eq f hy]
    have he := h.2
    rw [eager_eq] at he
    have ez := congrArg (val a) (eq_of_beq he)
    rw [val_zero,val_low ha,readStrip ff_ok hr,pt0] at ez
    exact ez

#print axioms upperRow
#print axioms lowerRows
end
end C32
