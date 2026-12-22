import Q473Plus.FamilyProjection
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {G R E : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field E] [NumberField E]
    {σ : G →* (R ≃ₐ[ℚ] R)} {value : invariantAlgebra σ →ₐ[ℚ] E}
    {B : AbelianVariety E} (D : SchemeFamily σ value B)
variable {K : Type} [Field K] [NumberField K] [Algebra E K]
local notation "L" => AlgebraicClosure K
local notation "Ω" => Spec (CommRingCat.of L)
structure MarkedPullback (y : R →ₐ[ℚ] L) (A : AbelianVariety K) where
  W : Scheme
  t : W ⟶ Ω
  left : W ⟶ A.obj.left
  right : W ⟶ D.U
  sourceSquare : IsPullback left t A.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  targetSquare : IsPullback right t D.p (specPointEquiv _ _ y)
noncomputable def SchemeFamily.includeFibre (y : R →ₐ[ℚ] L)
    (compat : ∀ r : invariantAlgebra σ, algebraMap K L (algebraMap E K (value r)) = y r.val) :
    {z : Ω ⟶ D.U // z ≫ D.p = specPointEquiv _ _ y} ≃
    {z : (D.model K).Upper // z.val ≫ D.p = specPointEquiv _ _ y} := by
  have belongs (z : Ω ⟶ D.U) (e : z ≫ D.p = specPointEquiv _ _ y) :
      z ≫ D.π ≫ D.t = Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) ≫
        specPointEquiv _ _ value := by
    rw [← D.square,← Category.assoc,e,specPointEquiv_apply,specPointEquiv_apply,
      ← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => (compat r).symm))
  exact ⟨fun z => ⟨⟨z.val,belongs z.val z.property⟩,z.property⟩,
    fun z => ⟨z.val.val,z.property⟩,fun _ => rfl,fun _ => rfl⟩
end Q473Plus
