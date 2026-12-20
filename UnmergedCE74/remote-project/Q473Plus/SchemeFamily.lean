import Q473Plus.SchemeAction
import Q473Plus.QuotientActions
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
structure SchemeFamily {G R E : Type} [Group G] [CommRing R] [Algebra ℚ R]
    [Field E] [Algebra ℚ E] (σ : G →* (R ≃ₐ[ℚ] R)) (value : invariantAlgebra σ →ₐ[ℚ] E)
    (A : AbelianVariety E) where
  U : Scheme
  V : Scheme
  π : U ⟶ V
  t : V ⟶ Spec (CommRingCat.of (invariantAlgebra σ))
  p : U ⟶ Spec (CommRingCat.of R)
  f : A.obj.left ⟶ V
  h : IsPullback f A.obj.hom t (specPointEquiv _ _ value)
  square : p ≫ Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom) = π ≫ t
  action : SchemeAction G U
  charts : action.affineCharts π
  move : ∀ g, action.act g ≫ p = p ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)

namespace SchemeFamily
variable {G R E : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field E] [NumberField E]
    {σ : G →* (R ≃ₐ[ℚ] R)} {value : invariantAlgebra σ →ₐ[ℚ] E}
    {A : AbelianVariety E} (D : SchemeFamily σ value A)
noncomputable def model (K : Type) [Field K] : QuotientFamily G K A :=
  ⟨_,D.U,D.V,specPointEquiv _ _ value,D.π,D.t,D.f,D.h,
    D.action.points _,D.action.localCharts D.charts _⟩

variable {K : Type} [Field K] [NumberField K] [Algebra E K]

variable (y : R →ₐ[ℚ] (AlgebraicClosure K))
theorem fibre_square
    (compat : ∀ r : invariantAlgebra σ, algebraMap K (AlgebraicClosure K) (algebraMap E K (value r)) = y r.val)
    (z : (D.model K).Upper) :
    (z.val ≫ D.p) ≫ Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom) =
      specPointEquiv _ _ (y.comp (invariantAlgebra σ).val) := by
  have eq : z.val ≫ D.π ≫ D.t =
      Spec.map (CommRingCat.ofHom ((algebraMap K (AlgebraicClosure K)).comp (algebraMap E K))) ≫
        specPointEquiv _ _ value := z.property
  erw [Category.assoc,D.square,eq,specPointEquiv_apply,specPointEquiv_apply,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext compat))
end SchemeFamily
end Q473Plus
