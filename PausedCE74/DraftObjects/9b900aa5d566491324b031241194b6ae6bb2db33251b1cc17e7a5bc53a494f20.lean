import ChartRefine113
import ChartOverlapPower113
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I

set_option backward.isDefEq.respectTransparency false in
theorem productRestriction120 (j : I) (W : (P).Opens)
    (h : W ≤ (standard_open09 S j).1) :
    IsIso ((standard_open09 S j).1.ι.appLE W
      ((standard_open09 S j).1.ι ⁻¹ᵁ W) le_rfl) := by
  have le : W ≤ (standard_open09 S j).1.ι.opensRange := by
    intro x hx
    exact ⟨⟨x, h hx⟩, rfl⟩
  letI := (standard_open09 S j).1.ι.isIso_app W le
  simpa [Scheme.Hom.appLE] using
    (inferInstance : IsIso ((standard_open09 S j).1.ι.app W))

set_option backward.isDefEq.respectTransparency false in
theorem productIntersection120 (j k : I) (W : (P).Opens)
    (hj : W ≤ (standard_open09 S j).1) (hk : W ≤ (standard_open09 S k).1) :
    Nonempty (Γ((standard_open09 S j).1.toScheme, (standard_open09 S j).1.ι ⁻¹ᵁ W) ≅
      Γ((standard_open09 S k).1.toScheme, (standard_open09 S k).1.ι ⁻¹ᵁ W)) := by
  letI := productRestriction120 j W hj
  letI := productRestriction120 k W hk
  exact ⟨(asIso ((standard_open09 S j).1.ι.appLE W
    ((standard_open09 S j).1.ι ⁻¹ᵁ W) le_rfl)).symm ≪≫
    asIso ((standard_open09 S k).1.ι.appLE W
      ((standard_open09 S k).1.ι ⁻¹ᵁ W) le_rfl)⟩
end Cartier473
