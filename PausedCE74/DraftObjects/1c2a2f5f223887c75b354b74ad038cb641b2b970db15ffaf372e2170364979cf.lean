import TateGeo37
import TateGeo39

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Matrix

variable {p : ℕ} [Fact p.Prime]

/-- A single equivariant point decomposition supplies the Tate splitting
and the coordinate identities on all levels. -/
theorem zarhin_point_equiv47 {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (D F : AbelianVariety i.K) (dim : D.dim = i.variety.dim)
    (e : F.Points ≃+ (Fin 4 → i.variety.Points × D.Points))
    (equiv : ∀ (s : Gal i.K) (x : F.Points) (j : Fin 4),
      e (s • x) j = (s • (e x j).1, s • (e x j).2)) :
    ∃ w : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate F p,
      ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i D dim) s).val *ᵥ x) =
        primaryGaloisRep F p s (w x) := by
  exact zarhin_point_projections37 analytic i D F dim
    (geo39Split i.variety D F e p) e.toAddMonoidHom
    (geo39Levels i.variety D F e p) equiv

end Q473Plus
