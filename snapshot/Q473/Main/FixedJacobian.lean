import Q473.Main.UniformBounds
import Q473.CountBridge.FixedWeakLang
import Q473.CountBridge.SheafHilbert
import Q473.CountBridge.AffineDominant

namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

theorem uniformity_of_weak_lang
    {g d : ℕ} (hg : 0 < g)
    (lang : WeakLang)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], SmoothAffineFactorisation k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (isogenies : IsogenyDecomposition)
    (quotients : FiniteSubgroupQuotients)
    (simple : ∀ (K : Type) [Field K] [NumberField K], SimpleQuasiInverse (AlgebraicClosure K))
    (weil : PolarisedWeilPairings) (cmBound : LombardoGround) :
    WeakLang ∧ ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have uniform := analytic_from_geometric_uniformisation analytic
  have comparison := uniform.1
  have c : IntegralComparison := comparison.integral
  obtain ⟨opposite, productJZ, jz⟩ := all_order_lattices comparison level lattices g d
  obtain ⟨lombardo, cm⟩ := lombardoFixed_of_ground cmBound
  have moduli := fixed_moduli_from_projective_models
    (fineLevelModels_of_symplectic_uniformisation level opposite) add
    (fun k _ _ => integralOpen_of_smooth_affine (piece k)) power spread
  have decomp := analytic_decomposition_of_isogenies comparison isogenies
    (betti_realization_of_uniform_analytic uniform) g d
  refine ⟨lang, coleman_base_all lang.projective moduli c.actions,
    fun n D hn => coleman_geometric_all lang.projective moduli c.actions hn, ?_⟩
  have geometry {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
      Nonempty (GeometricInputs A) := by
    obtain ⟨ι, ⟨e⟩⟩ := c.complex A
    obtain ⟨f, hf⟩ := c.actions A
    have hs := poincareSplitting_of_factors A (comparison K).2 (isogenies A) (simple K)
    exact geometricInputs_of_endomorphisms A ι e (comparison.cm K) f hf (by simp) hs
      (stableCMImageModel_of_closedSubgroup A comparison hs (closedSubgroupVariety A))
  refine uniformity_of_fixed_moduli hg moduli lang.projective (chosenHomology comparison)
    (fun i => (chosenTorus comparison i).faithful) (fun i => (chosenTorus comparison i).rank)
    jz (fun i => (decomp i).split)
    (torusFamily (chosenHomology comparison) (chosenTorus comparison))
    c.actions productJZ ?_ lombardo
    (fun A _ _ => Classical.choice (geometry A)) ?_ cm
  · exact individual_of_products (chosenHomology comparison) (chosenTorus comparison)
      (products_of_comparison c) (finite_quotients_of_comparison quotients (fun A => c.complex A))
      (fun A => c.complex A)
  · intro K _ _ A _ _ p hp
    exact imagePairings_of_weil A _ (weilDualityOver_of_isogeny K weil) p

theorem uniformity_of_fixed_jacobian
    {g d : ℕ} (hg : 0 < g)
    (external : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], SmoothAffineFactorisation k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (isogenies : IsogenyDecomposition)
    (quotients : FiniteSubgroupQuotients)
    (simple : ∀ (K : Type) [Field K] [NumberField K], SimpleQuasiInverse (AlgebraicClosure K))
    (weil : PolarisedWeilPairings) (cmBound : LombardoGround) :
    WeakLang ∧ ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  exact uniformity_of_weak_lang hg
    (weakLang_of_fixed_jacobian external (coordinateHyperplaneHilbert_of_serre serre))
    analytic level lattices add piece power spread isogenies quotients simple weil cmBound

end Q473.Main
