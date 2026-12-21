import ChartEmbedding109
import ChartProduct99
import Transport94
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem rangeSection109 {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (W : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ W) (hr : f.opensRange = W) :
    IsIso (f.appLE W ⊤ h) := by
  letI : IsIso (f.app W) := f.isIso_app W (le_of_eq hr.symm)
  have he : (⊤ : X.Opens) = f ⁻¹ᵁ W := le_antisymm h le_top
  letI : IsIso (homOfLE h) := by
    have e : homOfLE h = eqToHom he := Subsingleton.elim _ _
    rw [e]
    infer_instance
  unfold Scheme.Hom.appLE
  infer_instance

variable {S : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "π₂" => (prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m))
set_option backward.isDefEq.respectTransparency false in
theorem chartSurjective109 (j : Fin m) :
    Function.Surjective (ambientEval26 (S := S) j) := by
  letI : IsAffine (coordOpen j).toScheme := affine_chart99 j
  letI := rangeSection109 (coordOpen j).ι (coordOpen j)
    (chartInclusion109_top j) (chartInclusion109_range j)
  letI := rangeSection109 (chartEmbedding109 S j) (π₂ ⁻¹ᵁ coordOpen j)
    (chartEmbedding109_top S j) (chartEmbedding109_range S j)
  exact transport_chart94 j (coordOpen j).ι (chartInclusion109_top j)
    (chartEmbedding109 S j) (chartEmbedding109_top S j)
    (chartEmbedding109_fst S j) (chartEmbedding109_snd S j)
end Cartier473
