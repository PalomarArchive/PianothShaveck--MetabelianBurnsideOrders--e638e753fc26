module
public import Value32

@[expose] public section
namespace C32
variable {V : Type} [AddCommGroup V]
lemma go_lt (t g j : ℕ) : go t g j < 1024 := by unfold go xyI; omega
lemma dd_props (i : ℕ) : 0 < dd i ∧ dd i ∣ 32 ∧ dd i ≤ 32 := by
  unfold dd; split_ifs <;> decide
def Legal (m : ℕ → ℕ) := ∀ i < 1024, Bnd (m i) 31
lemma u_legal : Legal u := by
  have e : check (fun i => cut (u i) == u i) 1024 = true := by decide +kernel
  exact fun _ hi => compact (eq_of_beq (checked e hi))
variable (a : I → V) {m : ℕ → ℕ}
theorem showLine (hm : Legal m) (g t : ℕ) :
    Bnd (along m g t) 992 ∧
    val a (along m g t) = ∑ j ∈ Finset.range 32, val a (m (go t g j)) :=
  collect a _ (fun j _ => hm _ (go_lt t g j)) (by decide)
theorem showStrip (hm : Legal m) (g t : ℕ) :
    val a (across m g t) =
       ∑ i ∈ Finset.range (g%32), val a (along m g (go t 1 i)) :=
  (collect a (fun i => along m g (go t 1 i)) (k:=g%32)
    (fun i _ => (showLine a hm g _).1) (by omega)).2
theorem showSquare (hm : Legal m) (g t : ℕ) :
    val a (square m g t) =
    val a (along m g (go t 32 1)) + 31 • val a (along m g t) := by
  let z := along m g (go t 32 1)
  let w := 31 * along m g t
  have sw : Bnd w 30752 ∧ val a w = 31 • val a (along m g t) :=
    scale a (showLine a hm g t).1 (by decide)
  have both (i : ℕ) (_ : i < 2) : Bnd (if i=0 then z else w) 30752 := by
    split
    · exact fun j => le_trans ((showLine a hm g (go t 32 1)).1 j) (by decide)
    exact sw.1
  have e := (collect a _ both (by decide)).2
  simp only [acc,Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, if_true, if_false, Nat.succ_ne_zero, sw.2] at e
  exact e
end C32
