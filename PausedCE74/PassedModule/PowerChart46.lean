import Power30
import JoinStandard26
import Cover25

open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Q473Plus.Effect.Payload

namespace Cartier473
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem power46_actual_chart (j : Fin m)
    (hq : Function.Surjective (ambientEval26 (S := S) j))
    (H : Ideal Γ(P, π₂ ⁻¹ᵁ coordOpen j)) (n : ℕ)
    (z : Γ(P, π₂ ⁻¹ᵁ coordOpen j) ⧸ (H ^ n)) :
    ∃ a : MvPolynomial (Fin m) Γ(S, ⊤), ∃ d : ℕ,
      a.IsHomogeneous d ∧ Ideal.Quotient.mk (H ^ n)
        (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j a)) = z :=
  power30_lift j (ambientEval26 (S := S) j) (Ideal.Quotient.mk (H ^ n))
    hq Ideal.Quotient.mk_surjective z

theorem linear46_restrict (a : Fin m → Γ(S, ⊤)) (j : Fin m)
    {B T : Type*} [CommRing B] [CommRing T]
    (q : Γ(P, π₂ ⁻¹ᵁ coordOpen j) →+* B) (r : B →+* T) :
    r (q (ambientEval26 (S := S) j
      (dehom11 Γ(S, ⊤) j (linearForm26 a)))) =
    ∑ k, (r.comp q) (linear09_coeff a j k) *
      (r.comp q) (linear07_coord S j k) := by
  have hp : ∀ i : Fin m, linear07_coord S i i = 1 := by
    intro i
    unfold linear07_coord
    rw [coord_pivot25, map_one]
  rw [linearForm26_eval a hp]
  simp only [linear09_section, map_sum, map_mul, RingHom.comp_apply]

end Cartier473

