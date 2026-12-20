import TateGeo37
import TateGeo38

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473Plus.Cad.LevelThree Q473.ITateProd Matrix

private theorem unit48 {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (w : (I → R) ≃ₗ[R] (I → R)) :
    ∃ a : Matrix.GeneralLinearGroup I R, ∀ x, a.val *ᵥ x = w x := by
  refine ⟨⟨LinearMap.toMatrix' w.toLinearMap, LinearMap.toMatrix' w.symm.toLinearMap,
    ?_, ?_⟩, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      one_mulVec]
    exact w.apply_symm_apply _
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      one_mulVec]
    exact w.symm_apply_apply _
  · intro x
    exact LinearMap.toMatrix'_mulVec w.toLinearMap x

variable {p g d : ℕ} [Fact p.Prime]
local notation "Idx48" => FourPairs (Fin (2*g))
local notation "Ambient48" => Matrix.GeneralLinearGroup Idx48 ℤ_[p]

theorem integralTypes_of_linear_fibres48
    (analytic : GeometricUniformisation)
    (B F : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (product : ∀ i : Member g d,
      ∃ w : (Idx48 → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate (F i) p,
        ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i (B i) (dim i)) s).val *ᵥ x) =
          primaryGaloisRep (F i) p s (w x))
    (S : Set (Subgroup Ambient48)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Ambient48,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (b : geometricTate (F i) p ≃ₗ[ℤ_[p]] (Idx48 → ℤ_[p])),
            ∀ u : Gal i.K, ∀ y, b (primaryGaloisRep (F i) p u y) =
              (ρ (restriction26 E (gal20 e u)).val).val *ᵥ b y) :
    IntegralTypes g d p := by
  apply integralTypes_of_partner_fibres38 analytic B dim S fin
  intro i
  obtain ⟨w, hw⟩ := product i
  obtain ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, b, hb⟩ := fibres i
  obtain ⟨a, ha⟩ := unit48 (w.trans b)
  refine ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, a, ?_⟩
  intro u
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [Units.val_mul, ← mulVec_mulVec, ha, LinearEquiv.trans_apply, hw, hb]

end Q473Plus
