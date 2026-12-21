import PushoutChart58
import Cover09
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem full_preimage90 (i : X ⟶ P) [IsClosedImmersion i] (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (push : IsPushout f g (CommRingCat.ofHom (ambientCoeff26 (S := S) j))
      ((π₂).app (coordOpen j)))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤) :
    Function.Surjective (ambientEval26 (S := S) j) ∧
    Function.Surjective ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom.comp
      (ambientEval26 (S := S) j)) := by
  have ha := ambient_pushout58 j f g push generate
  refine ⟨ha, ?_⟩
  intro s
  obtain ⟨t, ht⟩ := i.app_surjective _ (standard_open09 S j).2 s
  obtain ⟨p, hp⟩ := ha t
  exact ⟨p, (congrArg (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom hp).trans ht⟩
end Cartier473
