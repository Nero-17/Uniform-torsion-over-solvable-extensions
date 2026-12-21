import ChartIntrinsic115
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false in
theorem chartModKernel115 (U : P.affineOpens) (n : ℕ) :
    Ideal.comap (i.app U.1).hom ((RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom) ^ n) =
      ((d ≫ i).ker.ideal U) ^ n ⊔ i.ker.ideal U := by
  have hm := intrinsicCartier115 d i (U := U) (W := U) le_rfl n
  rw [intrinsicRestriction115 d i (U := U) (W := U) le_rfl n] at hm
  rw [← hm, Ideal.comap_map_of_surjective (i.app U.1).hom (i.app_surjective U.1 U.2), i.ker_apply U] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem chartModEquation115 (U : P.affineOpens) (n : ℕ) (a b : Γ(P,U.1)) :
    Ideal.Quotient.mk ((RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom) ^ n) ((i.app U.1).hom a) =
      Ideal.Quotient.mk ((RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom) ^ n) ((i.app U.1).hom b) ↔
      a - b ∈ ((d ≫ i).ker.ideal U) ^ n ⊔ i.ker.ideal U := by
  rw [Ideal.Quotient.eq, ← map_sub, ← chartModKernel115 d i U n]
  rfl
end Cartier473
