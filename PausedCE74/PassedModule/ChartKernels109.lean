import ChartIso109
import RestrictClosed90
import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S X D : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem chartKernels109 (j : Fin m)
    (d : D ⟶ X) (i : X ⟶ P) [IsClosedImmersion d] [IsClosedImmersion i]
    :
    let U : (P).affineOpens := ⟨π₂ ⁻¹ᵁ coordOpen j, chartOpenProduct67_affine S j⟩
    let q := ambientEval26 (S := S) j
    let e := ((d ≫ i).app U.1).hom.comp q
    Function.Surjective e ∧
    (∀ p, e p = (d.app (i ⁻¹ᵁ U.1)).hom ((i.app U.1).hom (q p))) ∧
    Ideal.map q (RingHom.ker e) = (d ≫ i).ker.ideal U ∧
    Ideal.map ((i.app U.1).hom.comp q) (RingHom.ker e) =
      RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom := by
  exact restrict_closed_chart90 j d i (chartOpenProduct67_affine S j)
    (chartSurjective109 (S := S) j)
end Cartier473
