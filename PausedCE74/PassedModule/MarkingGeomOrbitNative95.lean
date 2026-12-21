import MarkingTupleRangeNative95
import MarkingFiniteOrbitNative94
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

theorem marking_geom_orbit95
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (p q : V ≃ₗ[ZMod 3] W) (v w : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    : let f := fun t : (V ≃ₗ[ZMod 3] W) × ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω) =>
        finiteMoments94 a t.1 t.2
      Quotient.mk (Setoid.ker f) (p,v) = Quotient.mk (Setoid.ker f) (q,w) ↔
      ∃ u, markingRight90 p u = q ∧ shiftFree91 v u = w := by
  intro f
  rw [← (tupleQuotientEquivRange95 f).injective.eq_iff,Subtype.ext_iff]
  exact finite_orbit94 a shift p q v w

#print axioms marking_geom_orbit95
end Q473Plus.Lie.Grid.Model
