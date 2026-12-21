import ExtNat76
import Finite09

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem restrictedPower90 {X : Scheme.{0}} (i : X ⟶ P) (j : Fin m)
    [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤)))
    (d : MvPolynomial (Fin m) Γ(S, ⊤) → ℕ) (D N : ℕ) :
    Ideal.span ((fun p => (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j
        (p * MvPolynomial.X j ^ (D - d p))))) ''
          (↑(g ^ (2 * N)) : Set (MvPolynomial (Fin m) Γ(S, ⊤)))) =
    (Ideal.map (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (Ideal.map (ambientEval26 (S := S) j)
        (Ideal.map (dehom11 Γ(S, ⊤) j)
          (Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))))))) ^ (2 * N) := by
  rw [restrictedGenerators76 i j _ d D]
  rw [← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_pow, ← products_span09]
  simp only [Ideal.map_span, Set.image_image]

end
end Cartier473
