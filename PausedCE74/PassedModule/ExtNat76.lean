import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem restrictedGenerators76 {X : Scheme.{0}} (i : X ⟶ P) (j : Fin m)
    (g : Set (MvPolynomial (Fin m) Γ(S, ⊤)))
    (d : MvPolynomial (Fin m) Γ(S, ⊤) → ℕ) (D : ℕ) :
    Ideal.span ((fun p => (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j
        (p * MvPolynomial.X j ^ (D - d p))))) '' g) =
    Ideal.span ((fun p => (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j p))) '' g) := by
  simp only [map_mul, map_pow, dehom11_pivot, one_pow, mul_one]

end
end Cartier473
