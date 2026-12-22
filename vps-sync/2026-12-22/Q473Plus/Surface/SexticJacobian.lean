import Q473Plus.Surface.SexticDensity

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
open scoped Polynomial
noncomputable section

def sexticAffine (f : ℚ[X]) : Over (Spec (.of ℚ)) :=
  let R := AdjoinRoot ((Polynomial.X : Polynomial (ℚ[X])) ^ 2 - Polynomial.C f)
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))

/-- A pointed smooth completion of the affine equation y²=f(x). -/
structure SexticCompletion (f : ℚ[X]) where
  curve : Over (Spec (.of ℚ))
  smooth : Smooth curve.hom
  proper : IsProper curve.hom
  connected : GeometricallyConnected curve.hom
  dimension : topologicalKrullDim curve.left = 1
  chart : sexticAffine f ⟶ curve
  immersion : IsOpenImmersion chart.left
  dense : DenseRange chart.left
  base : Over.mk (𝟙 (Spec (.of ℚ))) ⟶ curve

/-- Pointed Albanese universal property of the Jacobian of a curve. -/
def isSexticJacobian (f : ℚ[X]) (A : AbelianVariety ℚ) : Prop :=
  ∃ C : SexticCompletion f, ∃ j : A.sections C.curve, A.restrict C.base j = 0 ∧
    ∀ (B : AbelianVariety ℚ) (b : B.sections C.curve), B.restrict C.base b = 0 →
      ∃! u : GroundMap A B, u.app C.curve j = b

/-- The actual Jacobian predicate specializes the existing density and
period theorem. LSTX Thm 1.2 is used for monic sextics over Q. -/
theorem sextic_jacobian_periods
    (density : sexticDensity isSexticJacobian)
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (ref : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → Q473Plus.Exact.FreeLieReferences p) :
    ∃ a, Squarefree (sextic a) ∧ ∃ A : AbelianVariety ℚ, isSexticJacobian (sextic a) A ∧ A.dim = 2 ∧
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) ∧
    ∀ {I : Type} [Fintype I] (q b L : I → ℕ), (∀ i, 2 ≤ q i) →
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ),
        FiniteDimensional ℚ E ∧ ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
        ∀ h : ℕ, Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ b i [MOD q i] then L i else 0)) :=
  one_sextic density analytic ref

end
end Q473Plus.Surface

