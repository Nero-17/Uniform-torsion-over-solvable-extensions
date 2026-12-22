import Q473Plus.SchemeFamily
import Q473Plus.LiftPoint
import Q473Plus.LiftMove
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus.SchemeFamily
variable {G R E : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field E] [NumberField E]
    {σ : G →* (R ≃ₐ[ℚ] R)} {value : invariantAlgebra σ →ₐ[ℚ] E}
    {A : AbelianVariety E} (D : SchemeFamily σ value A)
variable {K : Type} [Field K] [NumberField K] [Algebra E K]
variable (y : R →ₐ[ℚ] (AlgebraicClosure K))
    (compat : ∀ r : invariantAlgebra σ, algebraMap K (AlgebraicClosure K) (algebraMap E K (value r)) = y r.val)
noncomputable def projection (z : (D.model K).Upper) :
    AffineLifts σ (y.comp (invariantAlgebra σ).val) :=
  baseLift σ y (z.val ≫ D.p) (D.fibre_square y compat z)
include compat in
theorem projection_spec (z : (D.model K).Upper) :
    specPointEquiv _ _ (D.projection y compat z).val = z.val ≫ D.p :=
  baseLift_spec _ _ _ _
include compat in
theorem projection_move [Finite G] (g : G) (z : (D.model K).Upper) :
    let _ := (D.model K).upper
    D.projection y compat (g • z) = g • D.projection y compat z := by
  let _ := (D.model K).upper
  apply lift_move
  rw [projection_spec,projection_spec]
  change (z.val ≫ D.action.act g) ≫ D.p = _
  erw [Category.assoc,D.move,Category.assoc]
  rfl
include compat in
theorem projection_eq (z : (D.model K).Upper) :
    D.projection y compat z = ⟨y,fun _ => rfl⟩ ↔ z.val ≫ D.p = specPointEquiv _ _ y := by
  rw [← D.projection_spec y compat z]
  exact ⟨fun e => congrArg (fun v => specPointEquiv _ _ v.val) e,
    fun e => Subtype.ext ((specPointEquiv _ _).injective e)⟩
end Q473Plus.SchemeFamily
