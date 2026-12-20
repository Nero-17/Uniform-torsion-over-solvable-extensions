import TateGeo50
import TateGeo58

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix
open Q473Plus.Cad.LevelThree

variable {p g d : ℕ} [Fact p.Prime]
local notation "Idx68" => FourPairs (Fin (2*g))
local notation "Ambient68" => Matrix.GeneralLinearGroup Idx68 ℤ_[p]

theorem integralTypes_of_product_linear68
    (analytic : GeometricUniformisation)
    (B : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (P : ∀ i : Member g d, BinaryProduct i.variety (B i))
    (W : ∀ i : Member g d, FinitePower (P i).variety 4)
    (S : Set (Subgroup Ambient68)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Ambient68,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (b : geometricTate (W i).variety p ≃ₗ[ℤ_[p]] (Idx68 → ℤ_[p])),
            ∀ u : Gal i.K, ∀ y, b (primaryGaloisRep (W i).variety p u y) =
              (ρ (restriction26 E (gal20 e u)).val).val *ᵥ b y) :
    IntegralTypes g d p :=
  integralTypes_of_linear_fibres48 analytic B (fun i => (W i).variety) dim
    (fun i => zarhin_product50 (p := p) analytic i (B i) (dim i) (P i) (W i)) S fin fibres

theorem integralTypes_of_product_point68
    (analytic : GeometricUniformisation)
    (B : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (P : ∀ i : Member g d, BinaryProduct i.variety (B i))
    (W : ∀ i : Member g d, FinitePower (P i).variety 4)
    (S : Set (Subgroup Ambient68)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Ambient68,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (C : AbelianVariety E)
            (u : (W i).variety.Points ≃+ C.Points)
            (coord : LayerCoordinates p Idx68 C.Points),
            (∀ (s : Gal i.K) (x : (W i).variety.Points), u (s • x) = gal20 e s • u x) ∧
            ∀ t : Gal E, LayerCoordinates.representation (Gal E) coord t =
              ρ (restriction26 E t).val) :
    IntegralTypes g d p :=
  integralTypes_of_point_fibres58 analytic B (fun i => (W i).variety) dim
    (fun i => zarhin_product50 (p := p) analytic i (B i) (dim i) (P i) (W i)) S fin fibres

end Q473Plus
