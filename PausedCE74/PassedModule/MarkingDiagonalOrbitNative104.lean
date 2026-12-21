import MarkingDiagonalFreeNative104
import MarkingFiniteOrbitNative94
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem diagonal_fiber104 [Fintype (V ≃ₗ[ZMod 3] W)]
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (z y : MarkingPair104 V W Ω) :
    finiteMoments94 a z.1 z.2 = finiteMoments94 a y.1 y.2 ↔ ∃! u, diagonal104 z u = y := by
  rw [finite_orbit94 a shift]
  constructor
  · rintro ⟨u,h,k⟩
    have hu : diagonal104 z u = y := Prod.ext h k
    exact ⟨u,hu,fun t ht => (diagonal_laws104 z t u).2.2 (ht.trans hu.symm)⟩
  · rintro ⟨u,h,_⟩
    exact ⟨u,congrArg Prod.fst h,congrArg Prod.snd h⟩

#print axioms diagonal_fiber104
end Q473Plus.Lie.Grid.Model
