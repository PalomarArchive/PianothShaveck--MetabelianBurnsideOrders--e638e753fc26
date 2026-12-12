module
public import Algorithms
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section
open OMA.S_mo_485088 Binary
namespace GeneralCert
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {n : ℕ} [NeZero n]
local instance finiteGrid : Fintype (A n) := Fintype.ofEquiv _ (grid n).symm
abbrev Z (n : ℕ) := A n → ZMod n
abbrev M (n : ℕ) := A n → Z n
abbrev Q (n : ℕ) [NeZero n] := Edges (A n) 2 ⧸ rel n
abbrev q (n : ℕ) [NeZero n] : Lab n (Q n) := QuotientAddGroup.mk' (rel n)
lemma okq (n : ℕ) [NeZero n] : rel n ≤ (q n).ker := by unfold q; rw [QuotientAddGroup.ker_mk']
def a (i : A n) : Q n := c (q n) i x
omit [NeZero n] in
lemma smod {U : Type} [AddCommGroup U] (b : U) (h : n • b = 0) (k : ℕ) :
    (k%n) • b = k • b := by
  calc
    _ = (k%n) • b + (k/n) • (n • b) := by rw [h,smul_zero,add_zero]
    _ = _ := by rw [← mul_smul,mul_comm (k/n),← add_smul,Nat.mod_add_div]
def eval (n : ℕ) [NeZero n] : Z n →+ Q n where
  toFun r := ∑ i, (r i).val • a i
  map_zero' := by simp
  map_add' r s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (r i + s i).val • a i = _
    rw [ZMod.val_add,smod _ (show n • a i = 0 from torsion_cost (q n) (okq n) i),add_smul]
def e (i : A n) : Z n := fun j => if i = j then 1 else 0
lemma eval_e (i : A n) : eval n (e i) = a i := by
  have one : (1 : ZMod n).val = 1 % n := by simpa using ZMod.val_natCast n 1
  change (∑ j, (e i j).val • a j) = _
  rw [Finset.sum_eq_single i]
  · simp only [e,if_true,one]
    rw [smod _ (show n • a i = 0 from torsion_cost (q n) (okq n) i),one_smul]
  · intro j _ hj
    simp [e,Ne.symm hj]
  · simp

def mulRow (r : Z n) (m : M n) := ∑ j, (r j).val • m j
def genuine (r : Z n) : Prop :=
  (∃ i : ℕ, r = e (X n ^ i)) ∨
  (∃ g t, r = line e g (t*Y n) - line e g t) ∨ (∃ g t, r = strip e g t)

lemma eval_line (g t : A n) : eval n (line e g t) = Norm (q n) g t x := by
  simp only [line,map_sum,eval_e]; rfl
lemma killed (r : Z n) (h : genuine r) : eval n r = 0 := by
  rcases h with ⟨i,rfl⟩|⟨g,t,rfl⟩|⟨g,t,rfl⟩
  · rw [eval_e]; exact (gauge (q n) (okq n)).2.1 _
  · rw [map_sub,eval_line,eval_line,sub_eq_zero]
    exact (necessary (q n) (okq n) g).1 _
  · have eq := (necessary (q n) (okq n) g).2 t
    rw [strip_eq _ (gauge (q n) (okq n)).1] at eq
    simp only [strip,map_sum,eval_line]
    exact eq

structure Witness (n : ℕ) [NeZero n] where
  D : A n → ℕ
  W : M n
  V : M n
  F : M n
  U : M n
  R : M n
  divisor : ∀ i, 0 < D i ∧ D i ∣ n
  selected : ∀ i, genuine (R i)
  inverse : ∀ i, mulRow (V i) W = e i
  relations : ∀ i, mulRow (U i) R = D i • W i
  separates : ∀ i, mulRow (W i) F = (n / D i) • e i
  tree : ∀ i : ℕ, F (X n ^ i) = 0
  flat : ∀ g t, line F g (t*Y n) = line F g t
  powers : ∀ g t, strip F g t = 0

variable (s : Witness n)
def basis (i : A n) := eval n (s.W i)
lemma ann (i : A n) : s.D i • basis s i = 0 := by
  have he := congrArg (eval n) (s.relations i).symm
  rw [map_nsmul,mulRow,map_sum] at he
  refine he.trans (Finset.sum_eq_zero fun j _ => ?_)
  rw [map_nsmul,killed _ (s.selected j),smul_zero]
lemma span (i : A n) : (∑ j, (s.V i j).val • basis s j) = a i := by
  have he := congrArg (eval n) (s.inverse i)
  simp only [mulRow,map_sum,map_nsmul,eval_e] at he
  exact he
def dual : Lab n (Z n) := FreeAbelianGroup.lift fun p =>
  if p.2 = 0 then s.F p.1 else 0
lemma dx (i : A n) : c (dual s) i x = s.F i := by
  rw [show c (dual s) i x = dual s (FreeAbelianGroup.of (i,0)) from
    ch_gen (P n) (dual s) i 0]
  simp [dual,FreeAbelianGroup.lift_apply_of]
lemma dualOK : rel n ≤ (dual s).ker := by
  have hy : Vertical (dual s) := by
    intro t
    rw [show c (dual s) t y = dual s (FreeAbelianGroup.of (t,1)) from
      ch_gen (P n) (dual s) t 1]
    simp [dual,FreeAbelianGroup.lift_apply_of]
  have hw : Wrap (dual s) := by
    intro t
    by_cases hn : 1 < n
    · rw [← stripX _ hn]; simp only [dx]; exact s.powers _ _
    · have eq : n=1 := by have := NeZero.pos n; omega
      subst n
      exact Subsingleton.elim _ _
  rw [reduced]
  refine ⟨hy,fun i => (dx s _).trans (s.tree i),hw,fun g => ⟨?_,?_⟩⟩
  · intro t
    simp only [Norm,dx]; exact s.flat g t
  · intro t
    rw [strip_eq _ hy]; simp only [dx]; exact s.powers _ _
def phi : Q n →+ Z n := QuotientAddGroup.lift (rel n) (dual s) (dualOK s)
lemma phi_a (i : A n) : phi s (a i) = s.F i := dx s i
lemma phi_basis (i : A n) : phi s (basis s i) = (n/s.D i) • e i := by
  change phi s (∑ j, (s.W i j).val • a j) = _
  simp only [map_sum,map_nsmul,phi_a]; exact s.separates _

def total (r : A n → ℕ) := ∑ i, r i • basis s i
lemma every (z : Q n) : ∃ r : A n → ℕ, total s r = z := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (rel n) z
  change ∃ r, total s r = q n w
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨fun _ => 0,by simp [total]⟩
  | of p =>
    obtain ⟨b,i⟩ := p
    have e : q n (FreeAbelianGroup.of (b,i)) = c (q n) b (FreeGroup.of i) :=
      (ch_gen (P n) (q n) b i).symm
    rw [e]
    fin_cases i
    · exact ⟨fun j => (s.V b j).val,span s b⟩
    · exact ⟨fun _ => 0, by
        change total s _ = c (q n) b y
        rw [(gauge (q n) (okq n)).1 b]
        simp [total]⟩
  | neg p ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨fun i => (s.D i-1)*r i,?_⟩
    rw [map_neg,← hr,eq_neg_iff_add_eq_zero]
    unfold total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    have e : (s.D i-1)*r i + r i = r i*s.D i := by
      rw [mul_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (s.divisor i).1]
    rw [← add_smul,e,mul_smul,ann,smul_zero]
  | add v w hv hw =>
    obtain ⟨r,hr⟩ := hv
    obtain ⟨t,ht⟩ := hw
    exact ⟨fun i => r i + t i, by rw [map_add,← hr,← ht]; simp [total,add_smul,Finset.sum_add_distrib]⟩

abbrev Digits := (i : A n) → Fin (s.D i)
def encode (z : Digits s) := total s fun i => (z i).val
lemma onto : Function.Surjective (encode s) := by
  intro z
  obtain ⟨r,rfl⟩ := every s z
  refine ⟨fun i => ⟨r i % s.D i, Nat.mod_lt _ (s.divisor i).1⟩,?_⟩
  unfold encode total
  apply Finset.sum_congr rfl
  intro i _; exact smod _ (ann s i) _
lemma readOff (z : Digits s) (i : A n) : phi s (encode s z) i = ↑((z i).val * (n/s.D i)) := by
  simp [encode,total,map_sum,phi_basis,Finset.sum_apply,e,nsmul_eq_mul,mul_ite]
lemma oneToOne : Function.Injective (encode s) := by
  intro z w he
  funext i
  have h := congrArg (fun v => (phi s v i).val) he
  change (phi s (encode s z) i).val = (phi s (encode s w) i).val at h
  have hd := s.divisor i
  have eq := Nat.mul_div_cancel' hd.2
  have hp : 0 < n / s.D i := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd.2) hd.1
  have bd (r : Fin (s.D i)) : r.val * (n / s.D i) < n :=
    (Nat.mul_lt_mul_of_pos_right r.isLt hp).trans_eq eq
  rw [readOff,readOff,ZMod.val_natCast,ZMod.val_natCast,
      Nat.mod_eq_of_lt (bd _),Nat.mod_eq_of_lt (bd _)] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp h)

theorem exactOrder : Nat.card (H 2 n 2) = n*n * ∏ i, s.D i := by
  have h := Nat.card_congr (Equiv.ofBijective (encode s) ⟨oneToOne s,onto s⟩)
  rw [metabelian]
  change n*n*Nat.card (Q n) = _
  rw [← h, Nat.card_pi]
  simp only [Nat.card_fin]
#print axioms exactOrder
end
end GeneralCert
