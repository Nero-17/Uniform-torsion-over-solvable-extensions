import ChartKernels109
import ChartOverlapPower113
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S X D : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem chartDouble113 (j k : Fin m) (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (W : (P).affineOpens) (hj : W.1 ≤ π₂ ⁻¹ᵁ coordOpen j)
    (hk : W.1 ≤ π₂ ⁻¹ᵁ coordOpen k) (n : ℕ) :
    let q := ambientEval26 (S := S) j
    let r := ambientEval26 (S := S) k
    let J := RingHom.ker (((d ≫ i).app (π₂ ⁻¹ᵁ coordOpen j)).hom.comp q)
    let K := RingHom.ker (((d ≫ i).app (π₂ ⁻¹ᵁ coordOpen k)).hom.comp r)
    Ideal.map (((P).presheaf.map (homOfLE hj).op).hom.comp q) (J ^ n) =
      Ideal.map (((P).presheaf.map (homOfLE hk).op).hom.comp r) (K ^ n) := by
  intro q r J K
  exact chartOverlapPower113 (d ≫ i)
    (U := ⟨π₂ ⁻¹ᵁ coordOpen j, chartOpenProduct67_affine S j⟩)
    (V := ⟨π₂ ⁻¹ᵁ coordOpen k, chartOpenProduct67_affine S k⟩)
    (W := W) hj hk q J r K
    (chartKernels109 j d i).2.2.1 (chartKernels109 k d i).2.2.1 n
end Cartier473
