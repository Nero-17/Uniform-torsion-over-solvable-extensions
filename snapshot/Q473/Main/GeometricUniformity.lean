import Q473.Main.FixedJacobian
import Q473.Division.SimpleComplete
import Q473.ModelBridge.GeometricIsogeny

namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

theorem geometric_uniformity
    {g d : ℕ} (hg : 0 < g)
    (external : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], SmoothAffineFactorisation k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (isogenies : GeometricIsogenyDecomposition)
    (quotients : FiniteSubgroupQuotients)
    (weil : PolarisedWeilPairings) (cmBound : LombardoGround) :
    WeakLang ∧ ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have simple (K : Type) [Field K] [NumberField K] :=
    simpleQuasiInverse (AlgebraicClosure K)
  exact uniformity_of_fixed_jacobian hg external serre analytic level lattices add piece
    power spread (isogenyDecomposition_of_geometric analytic simple isogenies) quotients
    simple weil cmBound

theorem geometric_torsion_bounds
    {g d : ℕ} (hg : 0 < g)
    (lang : WeakLang)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], SmoothAffineFactorisation k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (isogenies : GeometricIsogenyDecomposition)
    (quotients : FiniteSubgroupQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  exact weak_lang_to_uniform_bounds hg lang analytic level lattices add
    (fun k _ _ => integralOpen_of_smooth_affine (piece k)) power spread
    (isogenyDecomposition_of_geometric analytic
      (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K)) isogenies) quotients

end Q473.Main
