import AwaySection90
import Cover53

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type} [Fintype I]

set_option backward.isDefEq.respectTransparency false in
theorem away_eval_comp94 (j : I) :
    (Proj.awayToSection (grading I) (MvPolynomial.X j)).hom.comp
      (MvPolynomial.eval₂Hom (Int.castRingHom (awayChart j)) (fun k : I => awayRatio k j)) =
    MvPolynomial.eval₂Hom (Int.castRingHom Γ(projective I, coordOpen j))
      (fun k : I => coordRatio k j) := by
  apply MvPolynomial.ringHom_ext
  · intro n
    simp
  · intro k
    simp [coordRatio]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem away_eval_onto94 (j : I) :
    Function.Surjective (MvPolynomial.eval₂Hom
      (Int.castRingHom Γ(projective I, coordOpen j)) (fun k : I => coordRatio k j)) := by
  rw [← away_eval_comp94 j]
  intro x
  obtain ⟨b, rfl⟩ := away_section_surjective90 j x
  obtain ⟨p, rfl⟩ := away_surjective53 j b
  exact ⟨p, rfl⟩

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem away_image94 (j : Fin m) (x : Γ(projective (Fin m), coordOpen j)) :
    ∃ p : MvPolynomial (Fin m) ℤ,
      MvPolynomial.eval₂Hom (Int.castRingHom Γ(P, π₂ ⁻¹ᵁ coordOpen j))
        (linear07_coord S j) p = ((π₂).app (coordOpen j)).hom x := by
  obtain ⟨p, rfl⟩ := away_eval_onto94 j x
  refine ⟨p, ?_⟩
  have he : MvPolynomial.eval₂Hom (Int.castRingHom Γ(P, π₂ ⁻¹ᵁ coordOpen j))
      (linear07_coord S j) = ((π₂).app (coordOpen j)).hom.comp
        (MvPolynomial.eval₂Hom (Int.castRingHom Γ(projective (Fin m), coordOpen j))
          (fun k : Fin m => coordRatio k j)) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · intro k
      simp [linear07_coord]
  exact DFunLike.congr_fun he p

end Cartier473
