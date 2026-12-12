module
public import Result25
public import Result27
public import Result32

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
  ⟨Cert.order_16, Cert.commutator_structure⟩

theorem result25 : Nat.card (Meta 25) = 5^526 ∧
    Nonempty (Additive (commutator (Meta 25)) ≃+
      ((i : Fin 625) → ZMod (if i.val < 241 then 1 else if i.val < 487 then 5 else 25))) :=
  ⟨C25.order_25, C25.commutator_structure⟩

theorem result27 : Nat.card (Meta 27) = 3^888 ∧
    Nonempty (Additive (commutator (Meta 27)) ≃+
      ((i : Fin 729) → ZMod (if i.val < 254 then 1 else if i.val < 436 then 3 else if i.val < 615 then 9 else 27))) :=
  ⟨C27.order_27, C27.commutator_structure⟩

theorem result32 : Nat.card (Meta 32) = 2^2017 ∧
    Nonempty (Additive (commutator (Meta 32)) ≃+
      ((i : Fin 1024) → ZMod (if i.val < 334 then 1 else if i.val < 484 then 2 else if i.val < 580 then 4 else if i.val < 776 then 8 else if i.val < 939 then 16 else 32))) :=
  ⟨C32.order_32, C32.commutator_structure⟩

#check result16
#print axioms result16
#check result25
#print axioms result25
#check result27
#print axioms result27
#check result32
#print axioms result32
end
end Burnside
