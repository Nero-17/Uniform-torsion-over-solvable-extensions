import AwaySection90
import AbsoluteChart64

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem absolute_generators90 {I : Type} [Fintype I] (j : I) :
    Algebra.adjoin ℤ (Set.range (fun k : I => coordRatio k j)) = ⊤ :=
  absolute_chart64 j (away_section_surjective90 j)

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem away_product_surjective90 (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (push : IsPushout f g (CommRingCat.ofHom (ambientCoeff26 (S := S) j))
      ((π₂).app (coordOpen j))) :
    Function.Surjective (ambientEval26 (S := S) j) :=
  chart_from_away64 j f g push (away_section_surjective90 j)

end Cartier473
