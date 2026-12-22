import ExactJoinLie19Expand
import ExactJoinLie19Localized

namespace Q473Plus.Lie.Greenberg
open IsLocalRing
variable {σ : Type} (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]

theorem polynomial_local_formallySmooth :
    Algebra.FormallySmooth ℚ (Localization.AtPrime P) := by
  exact Algebra.FormallySmooth.comp ℚ (MvPolynomial σ ℚ)
    (Localization.AtPrime P)

theorem polynomial_residue_essFiniteType [Finite σ] :
    Algebra.EssFiniteType ℚ (ResidueField (Localization.AtPrime P)) := by
  letI : Algebra.EssFiniteType (MvPolynomial σ ℚ) (Localization.AtPrime P) :=
    Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime P) P.primeCompl
  letI : Algebra.EssFiniteType ℚ (Localization.AtPrime P) :=
    Algebra.EssFiniteType.comp ℚ (MvPolynomial σ ℚ) (Localization.AtPrime P)
  exact Algebra.EssFiniteType.comp ℚ (Localization.AtPrime P)
    (ResidueField (Localization.AtPrime P))

end Q473Plus.Lie.Greenberg
