import Q473Plus.Surface.SexticJacobian
import CurveSameField
import PrescribedOddLayers

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact
open scoped commutatorElement Polynomial

theorem sextic_same_curve_and_fields
    (density : sexticDensity isSexticJacobian) (analytic : GeometricUniformisation)
    (ref : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → FreeLieReferences p) :
    ∃ a, Squarefree (sextic a) ∧ ∃ A : AbelianVariety ℚ, isSexticJacobian (sextic a) A ∧ A.dim = 2 ∧
      Nonempty (↥(geometricEndRing A) ≃+* ℤ) ∧
      ∃ (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
        (polar : ∀ (l : ℕ) [Fact l.Prime],
          (LayerCoordinates.representation (Gal ℚ) (C l)).range ≤ standardFour ℤ_[l]),
      (fourRepresentation A C polar).range.index = 2 ∧
      (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar)).range.index = 2 ∧
      (∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ Odd p) →
        ∀ U : ∀ p, Subgroup (fourFactor p), (∀ p ∈ s, IsOpen (U p : Set (fourFactor p))) →
        (∀ p ∈ s, ProPrimeTower p (U p)) →
        ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
          (∀ p ∈ s, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp
            (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar))) = U p) ∧
          ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
            ∀ (h l : ℕ) [Fact l.Prime], l ∉ s →
              ∀ x : torsionOver B.variety (solvableLayer ↥E h), l • x = 0 → x = 0) ∧
      ∀ {I : Type} [Fintype I] (q b L : I → ℕ), (∀ i, 2 ≤ q i) →
        ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
          ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) →
            ∃ V : ∀ i, Subgroup (fourFactor (p i)),
              (∀ i, IsOpen (V i : Set (fourFactor (p i)))) ∧
              (∀ i (x : V i), ∃ y : V i, y^2 = x) ∧
              ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
                (∀ i, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor (p i)).comp
                  (fourRepresentation A C polar)) = V i) ∧
                (∀ l ∉ Set.range p, ∀ x y : fourFactor l, ∃ g : E.fixingSubgroup,
                  fourRepresentation A C polar g.val l = ⁅x,y⁆) ∧
                ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)), ∀ h : ℕ,
                  Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
                    ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ b i [MOD q i] then L i else 0)) := by
  obtain ⟨a,ha,A,hA,dim,C,polar,image⟩ := sextic_exists density
  refine ⟨a,ha,A,hA,dim,(fixed_four_periods A C polar analytic ref dim image).1,
    C,polar,image,(adelic_four_dual_index _).trans image,
    prescribed_odd_layers A C polar image,?_⟩
  intro I inst q b L hq
  exact four_curve_same_field A C polar q b L hq image analytic
    (fun p _ hp => surface_from_free_lie (ref p hp))

end Q473Plus.Surface
