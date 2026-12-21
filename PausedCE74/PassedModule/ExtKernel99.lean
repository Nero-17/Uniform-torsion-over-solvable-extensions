import ExtImage94
import Join06
import Image06
import Surj06

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem restrictedKernel99 [IsAffine S] {Y X : Scheme.{0}} (d : Y ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (j : Fin m) [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤)))
    (deg : MvPolynomial (Fin m) Γ(S, ⊤) → ℕ) (D N : ℕ)
    (K : Ideal (MvPolynomial (Fin m) Γ(S, ⊤)))
    (gen : Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))) = K)
    (eqK : Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K) =
      (d ≫ i).ker.ideal (standard_open09 S j)) :
    Ideal.span ((fun p => (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j
        (p * MvPolynomial.X j ^ (D - deg p))))) ''
          (↑(g ^ (2 * N)) : Set (MvPolynomial (Fin m) Γ(S, ⊤)))) = (d.ker.ideal (cover06 i (standard_open09 S j))) ^ (2 * N) := by
  refine restrictedImage94 d i j g deg D N K gen eqK _ ?_
  have h := closedImage06 d i (standard_open09 S j)
    (cover06 i (standard_open09 S j)) le_rfl
  unfold cover06 at h
  dsimp only at h
  rw [closed_appLE_preimage] at h
  exact h

end
end Cartier473
