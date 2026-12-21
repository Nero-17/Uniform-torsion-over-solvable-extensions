import UpperEval74
import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))
open scoped Pointwise

set_option backward.isDefEq.respectTransparency false in
theorem upperAmbient84 (i : X ⟶ P) [IsClosedImmersion i] (j : Fin m)
    (aff : IsAffineOpen (π₂ ⁻¹ᵁ coordOpen j))
    [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (K J : Ideal (MvPolynomial (Fin m) Γ(S, ⊤))) (L : MvPolynomial (Fin m) Γ(S, ⊤))
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤))) (N D r : ℕ)
    (gen : Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))) = K)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial (Fin m) Γ(S, ⊤), a.IsHomogeneous D →
      a ∈ K ^ (2 * N) → a ∈ Ideal.span {L} ⊔ J)
    (hk : Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J) =
      RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom) :
    (Ideal.map (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K))) ^ (2 * N * r) ≤
    (Ideal.map (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (Ideal.span {ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j L)})) ^ r :=
  upperEval74 j (ambientEval26 (S := S) j) K J L g N D r gen deg test
    (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom (i.app_surjective _ aff) hk.symm

end Cartier473
