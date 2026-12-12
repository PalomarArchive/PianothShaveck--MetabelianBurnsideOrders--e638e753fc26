module
public import Torus

@[expose] public section
open OMA.S_mo_485088
namespace Binary
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V]
abbrev Lab (n : ℕ) (V : Type) [AddCommGroup V] := Edges (A n) 2 →+ V
variable (f : Lab n V)
abbrev c := charge (P n) f
lemma cm (a : A n) (u v : Words 2) :
    c f a (u*v) = c f a u + c f (a * P n u) v := ch_mul _ _ _ _ _
lemma cp (a : A n) (w : Words 2) (k : ℕ) :
    c f a (w^k) = ∑ j ∈ Finset.range k, c f (a * P n w ^ j) w := ch_pow _ _ _ _ _
lemma c1 (a : A n) : c f a 1 = 0 := by simpa using cp f a 1 0
lemma cmod (w : Words 2) (hz : ∀ a, c f a (w^n) = 0) (a : A n) (i : ℕ) :
    c f a (w^(i%n)) = c f a (w^i) := by
  have vanish (a : A n) (k : ℕ) : c f a ((w^n)^k) = 0 := by simp [cp f a (w^n),hz]
  conv_rhs => rw [← Nat.mod_add_div i n, pow_add, pow_mul, cm, vanish, add_zero]

def Norm (g t : A n) (w : Words 2) := ∑ j ∈ Finset.range n, c f (t*g^j) w
lemma nm (g t : A n) (u v : Words 2) :
    Norm f g t (u*v) = Norm f g t u + Norm f g (t * P n u) v := by
  simp only [Norm,cm, Finset.sum_add_distrib, mul_right_comm t _ (P n u)]
lemma np (g t : A n) (w : Words 2) (k : ℕ) :
    Norm f g t (w^k) = ∑ j ∈ Finset.range k, Norm f g (t * P n w ^ j) w := by
  induction k with
  | zero => simp [Norm,c1]
  | succ k ih => rw [pow_succ,nm,ih,map_pow,Finset.sum_range_succ]

def Flat (g : A n) := ∀ t, Norm f g (t * Y n) x = Norm f g t x
def Wrap := ∀ t, c f t (x^n) = 0
def Vertical := ∀ t, c f t y = 0
def Tree := ∀ i : ℕ, c f (X n^i) x = 0
def Power (g : A n) := ∀ t, Norm f g t (secW g) = 0

lemma gauge (h : rel n ≤ f.ker) :
    Vertical f ∧ Tree f ∧ Wrap f := by
  obtain ⟨hs,hp⟩ := (ch_test (P n) secW sec_proj f n).mp h
  have base (i j : ℕ) : c f 1 (x^i * y^j) = 0 := by
    have e : c f 1 (secW (pos n i j)) = 0 := hs _
    simp only [secW,xy_pos,ZMod.val_natCast,cm,map_pow,modpow (torsion _),
      cmod f x (fun a => hp a x), cmod f y (fun a => hp a y)] at e
    rw [cm,map_pow]; exact e
  refine ⟨?_,?_,fun a => hp a x⟩
  · intro a
    obtain ⟨i,j,ha⟩ : ∃ i j, pos n i j = a := ⟨_,_,recover a⟩
    have q := base i (j+1)
    rw [pow_succ,← mul_assoc,cm,base,zero_add,one_mul,map_mul,map_pow,map_pow] at q
    rw [← ha]; exact q
  · intro i
    have e (k : ℕ) : c f 1 (x^k) = 0 := by simpa using base k 0
    have q := e (i+1)
    rw [pow_succ, cm, e, zero_add, one_mul,map_pow] at q
    exact q

lemma norm_y (hy : Vertical f) (g t : A n) : Norm f g t y = 0 := by
  unfold Vertical at hy
  simp [Norm,hy]

lemma necessary (h : rel n ≤ f.ker) (g : A n) : Flat f g ∧ Power f g := by
  have hy := (gauge f h).1
  have hp := ((ch_test (P n) secW sec_proj f n).mp h).2
  have zero (t : A n) (u : Words 2) (e : P n u = g) : Norm f g t u = 0 := by
    have hv : c f t (u^n) = 0 := hp t u
    rw [cp,e] at hv; exact hv
  refine ⟨?_,fun t => zero t _ (sec_proj g)⟩
  intro t
  let v := secW ((X n*Y n)⁻¹*g)
  have ex : P n (x*y) = X n * Y n := map_mul _ _ _
  have ey : P n (y*x) = X n * Y n := (map_mul _ _ _).trans (mul_comm _ _)
  have eq := (zero t (y*x*v) (by rw [map_mul,ey]; simp only [v,sec_proj,mul_inv_cancel_left])).trans
    (zero t (x*y*v) (by rw [map_mul,ex]; simp only [v,sec_proj,mul_inv_cancel_left])).symm
  rw [nm,nm f g t (x*y),ex,ey] at eq
  have ee := add_right_cancel eq
  rw [nm,nm f g t x,norm_y f hy,norm_y f hy,zero_add,add_zero] at ee
  exact ee

lemma via_x (hy : Vertical f) (hw : Wrap f) {g : A n} (hf : Flat f g)
    (t : A n) (w : Words 2) :
    Norm f g t w = Norm f g t (x ^ (xy (P n w)).1.val) := by
  let R (b : A n) := Norm f g t (x ^ (xy b).1.val)
  have nx (i : ℕ) : Norm f g t (x^i) = R (X n ^ i) := by
    have e : xy (X n ^ i) = ((i : ZMod n),0) := by simpa [pos] using xy_pos (n:=n) i 0
    simp only [R,e,ZMod.val_natCast,Norm,cmod f x hw]
  have jump (b : A n) : R b + Norm f g (t*b) x = R (b * X n) := by
    let i := (xy b).1.val
    let j := (xy b).2.val
    have shift (k : ℕ) : Norm f g (t * (X n ^ i * Y n ^ k)) x =
        Norm f g (t * X n ^ i) x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,← mul_assoc,← mul_assoc,hf _,mul_assoc,ih]
    have eq : Norm f g (t*b) x = Norm f g (t * X n ^ i) x := by
      have q := shift j
      rw [show X n ^ i * Y n ^ j = b from recover b] at q; exact q
    rw [eq]
    have u := nx (i+1)
    rw [pow_succ,nm,map_pow] at u
    have right : R (X n ^ (i+1)) = R (b * X n) := by
      have r : xy (X n ^ (i+1)) = (((i+1 : ℕ) : ZMod n),0) := by
        simpa [pos] using xy_pos (n:=n) (i+1) 0
      simp [R,r,i]
    exact u.trans right
  let T (b : A n) (z : Words 2) := R b + Norm f g (t*b) z - R (b * P n z)
  have ht (a : A n) (u v : Words 2) : T a (u*v) = T a u + T (a * P n u) v := by
    simp only [T,nm,map_mul,mul_assoc]
    abel
  have hg (b : A n) (i : Fin 2) : T b (FreeGroup.of i) = 0 := by
    fin_cases i
    · exact sub_eq_zero.mpr (jump b)
    · change R b + Norm f g (t*b) y - R (b*Y n) = 0
      rw [norm_y f hy,add_zero]
      simp [R]
  have ans : R 1 + Norm f g (t*1) w - R (1 * P n w) = 0 :=
    ch_extend (P n) T ht hg w 1
  have r1 : R 1 = 0 := by simp [R,Norm,c1]
  rw [r1,zero_add,mul_one,one_mul] at ans
  exact sub_eq_zero.mp ans

theorem reduced : rel n ≤ f.ker ↔ Vertical f ∧ Tree f ∧ Wrap f ∧
    ∀ g, Flat f g ∧ Power f g := by
  refine ⟨fun h => ⟨(gauge f h).1,(gauge f h).2.1,(gauge f h).2.2,necessary f h⟩,?_⟩
  rintro ⟨hy,ht,hw,hg⟩
  rw [ch_test (P n) secW sec_proj]
  constructor
  · intro a
    change c f 1 (secW a) = 0
    have xv (i : ℕ) : c f 1 (x^i) = 0 := by
      rw [cp]; exact Finset.sum_eq_zero fun j _ => by rw [one_mul]; exact ht j
    have yv (b : A n) (i : ℕ) : c f b (y^i) = 0 := by
      rw [cp]; exact Finset.sum_eq_zero fun j _ => hy _
    rw [secW,cm,xv,yv,zero_add]
  · intro t w
    change c f t (w^n) = 0
    rw [cp]
    let g := P n w
    have z := (hg g).2 t
    rw [via_x f hy hw (hg g).1,sec_proj] at z
    exact (via_x f hy hw (hg g).1 t w).trans z

#print axioms reduced
end
end Binary
