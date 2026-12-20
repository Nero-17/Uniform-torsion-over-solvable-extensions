import TateGeo48
import TateGeo44
import TateGeo27

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473Plus.Cad.LevelThree Q473.ITateProd Matrix Q473Plus.Effect.RankTables

variable {p g d : ℕ} [Fact p.Prime]
local notation "Idx58" => FourPairs (Fin (2*g))
local notation "Ambient58" => Matrix.GeneralLinearGroup Idx58 ℤ_[p]

theorem integralTypes_of_point_fibres58
    (analytic : GeometricUniformisation)
    (B F : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (product : ∀ i : Member g d,
      ∃ w : (Idx58 → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate (F i) p,
        ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i (B i) (dim i)) s).val *ᵥ x) =
          primaryGaloisRep (F i) p s (w x))
    (S : Set (Subgroup Ambient58)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Ambient58,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (C : AbelianVariety E)
            (u : (F i).Points ≃+ C.Points)
            (coord : LayerCoordinates p Idx58 C.Points),
            (∀ (s : Gal i.K) (x : (F i).Points), u (s • x) = gal20 e s • u x) ∧
            ∀ t : Gal E, LayerCoordinates.representation (Gal E) coord t =
              ρ (restriction26 E t).val) :
    IntegralTypes g d p := by
  apply integralTypes_of_linear_fibres48 analytic B F dim product S fin
  intro i
  obtain ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, C, u, coord, hu, hρ⟩ := fibres i
  refine ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e,
    (geo44Tower (F i) C u p).trans (geometricBasis27 C coord), ?_⟩
  intro s y
  simp only [LinearEquiv.trans_apply, geo44Galois e (F i) C u p hu, ← hρ]
  apply (geometricBasis27 C coord).symm.injective
  rw [LinearEquiv.symm_apply_apply, geometricBasis27_action,
    LinearEquiv.symm_apply_apply]

end Q473Plus
