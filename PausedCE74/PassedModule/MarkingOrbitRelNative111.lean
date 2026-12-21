import MarkingDiagonalOrbitNative104
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

def markingOrbit111 (V W E : Type) [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] : Setoid (MarkingPair104 V W E) where
  r z y := ∃ u, diagonal104 z u = y
  iseqv := by
    constructor
    · intro z
      exact ⟨1,(diagonal_laws104 z 1 1).1⟩
    · rintro z _ ⟨u,rfl⟩
      refine ⟨u⁻¹,?_⟩
      rw [(diagonal_laws104 z u u⁻¹).2.1, mul_inv_cancel]
      exact (diagonal_laws104 z 1 1).1
    · rintro z _ _ ⟨u,rfl⟩ ⟨t,rfl⟩
      exact ⟨u*t,(diagonal_laws104 z u t).2.1.symm⟩

#print axioms markingOrbit111
end Q473Plus.Lie.Grid.Model
