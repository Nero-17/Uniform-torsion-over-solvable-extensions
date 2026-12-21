import Legendre473CubicFieldOutput
import Legendre473InversePair

namespace Q473.Legendre473
open scoped Classical
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem cubicOutputCoordinates
    {R : Type} [CommRing R] [Algebra ℚ R]
    (g : R →ₐ[ℚ] K) (r : Chart true →ₐ[ℚ] R)
    (a b c d k e : R)
    (hx : r (x true) = ((c+d)*k)^2*e)
    (hy : r (y true) = inversePairC a b c ((c+d)*k)*e^2) :
    (g.comp r) (x true) = ((g c+g d)*g k)^2*g e ∧
    (g.comp r) (y true) =
      inversePairC (g a) (g b) (g c) ((g c+g d)*g k)*(g e)^2 := by
  constructor <;> simp only [AlgHom.comp_apply,hx,hy,inversePairC,inversePairA,
    map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]

theorem cubicOutputSpec (p q : FinitePoint K)
    (hd : cubicDifference p.val.1 q.val.1 ≠ 0)
    (hn : 1+(4-p.val.1-q.val.1)*((p.val.2+q.val.2)*
      (cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0) :
    ∃ r : Chart true →ₐ[ℚ] K,
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ legendreInr =
        (fieldPoint ((pointEquiv K).symm
          (pointEquiv K (some p) + pointEquiv K (some q)))).left := by
  obtain ⟨r,h⟩ := cubic_field_output p q hd hn
  have he := congrArg (pointEquiv K).symm h
  rw [Equiv.symm_apply_apply] at he
  have hv := congrArg (fieldPointEquiv K) he
  rw [Equiv.apply_symm_apply] at hv
  exact ⟨r,congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left) hv⟩

end Q473.Legendre473
