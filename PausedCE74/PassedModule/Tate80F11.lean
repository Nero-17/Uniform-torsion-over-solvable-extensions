import TateGeo130
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] {A : AbelianVariety K}

noncomputable def compareF11 (D W : PullbackModel A (residueSpecMap K L)) :
    GroundMap W.variety D.variety where
  app T := ((W.eval T).trans (D.eval T).symm).toAddMonoidHom
  natural := by
    intro S T v x
    apply (D.eval S).injective
    change D.eval S ((D.eval S).symm (W.eval S (W.variety.restrict v x))) =
      D.eval S (D.variety.restrict v ((D.eval T).symm (W.eval T x)))
    rw [AddEquiv.apply_symm_apply, D.natural, AddEquiv.apply_symm_apply, W.natural]

theorem inverseF11 (D W : PullbackModel A (residueSpecMap K L)) (T)
    (x : W.variety.sections T) :
    (compareF11 W D).app T ((compareF11 D W).app T x) = x := by
  change (W.eval T).symm (D.eval T ((D.eval T).symm (W.eval T x))) = x
  rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

theorem latticeF11 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (dim : A.dim = 8*g) (D W : PullbackModel A (residueSpecMap K L)) :
    ∃ b : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, b (primaryGaloisRep W.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y) ∧
      ∀ s : Gal L, ∀ x, b.symm ((zarhinAction analytic p A dim
        (residueRestriction K L s)).val *ᵥ x) = primaryGaloisRep W.variety p s (b.symm x) := by
  obtain ⟨b,hb⟩ := pullback_iso_action130 (p := p) analytic A dim D W.variety
    (compareF11 D W) (compareF11 W D)
    (inverseF11 D W (geometricSpec L)) (inverseF11 W D (geometricSpec L))
  refine ⟨b,hb,?_⟩
  intro s x
  apply b.injective
  rw [LinearEquiv.apply_symm_apply, hb, LinearEquiv.apply_symm_apply]

theorem sameModelF11 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (dim : A.dim = 8*g) (W : PullbackModel A (residueSpecMap K L)) :
    ∃ b : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, b (primaryGaloisRep W.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y) ∧
      ∀ s : Gal L, ∀ x, b.symm ((zarhinAction analytic p A dim
        (residueRestriction K L s)).val *ᵥ x) = primaryGaloisRep W.variety p s (b.symm x) :=
  latticeF11 analytic dim W W

end Q473Plus
