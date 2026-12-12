module
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Orders and commutator subgroups of four relatively free groups

Each interval of indices describes a block of equal cyclic factors.
Factors of order one are retained to match the horizontal edge set.
The equalities concern the full metabelian groups.
-/
@[expose] public section

namespace Burnside
noncomputable section

/-- The rank-two free Burnside group, obtained by imposing all nth powers. -/
abbrev Free (n : ℕ) := FreeGroup (Fin 2) ⧸
  Subgroup.normalClosure (Set.range fun w : FreeGroup (Fin 2) => w ^ n)
/-- The largest metabelian quotient of the rank-two free Burnside group. -/
abbrev Meta (n : ℕ) := Free n ⧸ Subgroup.derivedSeries (Free n) 2

theorem result16 : Nat.card (Meta 16) = 2^374 ∧
    Nonempty (Additive (commutator (Meta 16)) ≃+
      ((i : Fin 256) → ZMod (if i.val < 106 then 1 else if i.val < 135 then 2 else if i.val < 185 then 4 else if i.val < 232 then 8 else 16))) :=
  by sorry

theorem result25 : Nat.card (Meta 25) = 5^526 ∧
    Nonempty (Additive (commutator (Meta 25)) ≃+
      ((i : Fin 625) → ZMod (if i.val < 241 then 1 else if i.val < 487 then 5 else 25))) :=
  by sorry

theorem result27 : Nat.card (Meta 27) = 3^888 ∧
    Nonempty (Additive (commutator (Meta 27)) ≃+
      ((i : Fin 729) → ZMod (if i.val < 254 then 1 else if i.val < 436 then 3 else if i.val < 615 then 9 else 27))) :=
  by sorry

theorem result32 : Nat.card (Meta 32) = 2^2017 ∧
    Nonempty (Additive (commutator (Meta 32)) ≃+
      ((i : Fin 1024) → ZMod (if i.val < 334 then 1 else if i.val < 484 then 2 else if i.val < 580 then 4 else if i.val < 776 then 8 else if i.val < 939 then 16 else 32))) :=
  by sorry

end
end Burnside
