import TateGeo131Inverse

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D W₀ : PullbackModel A (residueSpecMap K L))

noncomputable def compareModel136 : GroundMap W₀.variety D.variety where
  app T := ((W₀.eval T).trans (D.eval T).symm).toAddMonoidHom
  natural := by
    intro S T v x
    apply (D.eval S).injective
    change D.eval S ((D.eval S).symm (W₀.eval S (W₀.variety.restrict v x))) =
      D.eval S (D.variety.restrict v ((D.eval T).symm (W₀.eval T x)))
    rw [AddEquiv.apply_symm_apply, D.natural, AddEquiv.apply_symm_apply, W₀.natural]

theorem compareModelBijective136 : ∀ T, Function.Bijective ((compareModel136 D W₀).app T) := by
  intro T
  exact ((W₀.eval T).trans (D.eval T).symm).bijective

theorem compareModelEval136 (T) (x) :
    D.eval T ((compareModel136 D W₀).app T x) = W₀.eval T x :=
  (D.eval T).apply_symm_apply _

include D in
theorem compareModelAction136 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation) (dim : A.dim = 8*g) :
    ∃ b : geometricTate W₀.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      ∀ s : Gal L, ∀ y, b (primaryGaloisRep W₀.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y := by
  exact pullbackSectionAction131 D W₀.variety (compareModel136 D W₀) analytic dim
    (compareModelBijective136 D W₀)

end Q473Plus
