import TateGeo27

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Matrix

variable {p : ℕ} [Fact p.Prime]

theorem zarhin_point_projections37 {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (D F : AbelianVariety i.K) (dim : D.dim = i.variety.dim)
    (split : geometricTate F p ≃ₗ[ℤ_[p]]
      (Fin 4 → geometricTate i.variety p × geometricTate D p))
    (proj : F.Points →+ (Fin 4 → i.variety.Points × D.Points))
    (levels : ∀ (y : geometricTate F p) (n : ℕ) (j : Fin 4),
      (((split y j).1.val n).val, ((split y j).2.val n).val) = proj (y.val n).val j)
    (equiv : ∀ (s : Gal i.K) (x : F.Points) (j : Fin 4),
      proj (s • x) j = (s • (proj x j).1, s • (proj x j).2)) :
    ∃ w : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate F p,
      ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i D dim) s).val *ᵥ x) =
        primaryGaloisRep F p s (w x) := by
  have pair (s : Gal i.K) (y : geometricTate F p) (j : Fin 4) (n : ℕ) :
      ((((split (primaryGaloisRep F p s y) j).1.val n).val),
       (((split (primaryGaloisRep F p s y) j).2.val n).val)) =
      (s • ((split y j).1.val n).val, s • ((split y j).2.val n).val) := by
    rw [levels, primaryGaloisRep_apply, equiv, ← levels]
  apply zarhin_actual_bases27 analytic i D F dim split
  · intro s y j
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact congrArg Prod.fst (pair s y j n)
  · intro s y j
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact congrArg Prod.snd (pair s y j n)

end Q473Plus
