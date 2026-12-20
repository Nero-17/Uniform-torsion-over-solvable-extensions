import Vol473Denominator
import Vol473Restriction
import Vol473Fractions

open AlgebraicGeometry Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem vol473_pole_sections
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {I D : Type} [Fintype D] (U : I → Z.Opens) [∀ j, Nonempty (U j)]
    [∀ j, Algebra ℂ Γ(Z, U j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (U j) (algebraMap ℂ Γ(Z, U j) z) =
      algebraMap ℂ Z.functionField z)
    (aff : ∀ j, IsAffineOpen (U j)) (b : D → Z.functionField) :
    ∃ q : ∀ j, sectionRegularRing Z (U j) (hZ j),
      (∀ j, (q j : Z.functionField) ≠ 0) ∧
      (∀ i j, (q j : Z.functionField) * b i ∈ sectionRegularRing Z (U j) (hZ j)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module ℂ H]
        (a : ∀ j, H →ₗ[ℂ] sectionRegularRing Z (U j) (hZ j))
        (u : LinearMap.ker (vol473_restrictRange _ q a)) (j : I),
        (a j u.val : Z.functionField) / (q j : Z.functionField) ∈
          sectionRegularRing Z (U j) (hZ j) := by
  choose q hn hb using fun j => vol473_common_denominator
    (sectionRegularRing Z (U j) (hZ j)) b
    (vol473_affine_fractions Z (U j) (hZ j) (aff j) b)
  refine ⟨q, hn, fun i j => hb j i, ?_⟩
  intro H _ _ a u j
  exact vol473_vanish_on_pole _ (q j) (a j u.val) (hn j)
    (vol473_restriction_kernel _ q a u j)

end Q473Plus.Cad
