import Q473.PolarBridge.PolarizedTorus
import Q473.PolarBridge.StandardWeil

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge
variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}
  {Z : PolarizedSources B}

namespace PolarizedSources

/-- Adjointness for the integral Riemann form in a symplectic Betti basis. -/
def IntegralAdjoint (Z : PolarizedSources B) : Prop :=
  letI := Z.rosati
  ∀ (a : ↥(geometricEndRing Z.X)) (x y : Fin (2 * Z.X.dim) → ℤ),
    symplecticForm Z.X.dim ℤ (Z.betti.integralAction a x) y =
      symplecticForm Z.X.dim ℤ x (Z.betti.integralAction (star a) y)

end PolarizedSources

namespace PolarizedTorus

variable (P : PolarizedTorus Z) (u : ℕ)

private theorem reduction_surj (m u : ℕ) (x : LevelSpace m u) :
    ∃ v, LevelReduction.redOne (u := u) (standardBasis m u) v = x := by
  refine ⟨fun i => (x i).val, ?_⟩
  rw [standard_red]
  funext i
  simp

theorem geometric_adjoint (h : Z.IntegralAdjoint) :
    letI := Z.rosati
    letI := (P.torsion u).geometricModule
    ∀ (a : ↥(geometricEndRing Z.X)) (x y : LevelSpace Z.X.dim u),
      symplecticForm Z.X.dim (ZMod (3 ^ u)) (a • x) y =
        symplecticForm Z.X.dim (ZMod (3 ^ u)) x (star a • y) := by
  let _ := Z.rosati
  let _ := (P.torsion u).geometricModule
  intro a x y
  obtain ⟨v, rfl⟩ := reduction_surj _ _ x
  obtain ⟨w, rfl⟩ := reduction_surj _ _ y
  have red (r : ↥(geometricEndRing Z.X)) (t : Fin (2 * Z.X.dim) → ℤ) :
      r • LevelReduction.redOne (u := u) (standardBasis Z.X.dim u) t =
        LevelReduction.redOne (u := u) (standardBasis Z.X.dim u) (Z.betti.integralAction r t) :=
    (P.torsion u).injective (((P.torsion u).geomCompatible r _).trans (P.comparison u r t).symm)
  rw [red, red]
  simp only [standard_red, symplecticForm_cast, h a v w]

theorem fixed_adjoint (h : Z.IntegralAdjoint) (F : IntermediateField K (AlgebraicClosure K)) :
    letI := Z.starF F
    letI := (P.torsion u).fixedModule F
    ∀ (a : ↥(fixedEndRing Z.X F)) (x y : LevelSpace Z.X.dim u),
      symplecticForm Z.X.dim (ZMod (3 ^ u)) (a • x) y =
        symplecticForm Z.X.dim (ZMod (3 ^ u)) x (star a • y) :=
  fun a => P.geometric_adjoint u h (includeMap Z.X F a)

/-- Weil's comparison formula in a symplectic integral basis. With Milne's
sign convention the chosen primitive root maps to exp(-2πi/N). -/
def WeilEquivariance (ζ : AlgebraicClosure K) : Prop :=
  ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x y : LevelSpace Z.X.dim u),
    σ (ζ ^ (symplecticForm Z.X.dim (ZMod (3 ^ u)) x y).val) =
      ζ ^ (symplecticForm Z.X.dim (ZMod (3 ^ u)) ((P.torsion u).galois σ x)
        ((P.torsion u).galois σ y)).val

end PolarizedTorus
end Q473.PolarBridge
end
