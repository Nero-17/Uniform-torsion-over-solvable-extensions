import Mathlib
import Cartier473Etale

namespace Cartier473

theorem reduced_of_standard (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] : IsReduced A := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro J hJ
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := J)
  letI := reduced_of_etale (MvPolynomial (Fin n) R) (Localization.Away f)
  have hz := (hx.map (algebraMap A (Localization.Away f))).eq_zero
  apply (IsLocalization.map_eq_zero_iff J.primeCompl (Localization.AtPrime J) x).mpr
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) x).mp hz
  exact ⟨⟨s.val, (Submonoid.powers_le.mpr (show f ∈ J.primeCompl from hf)) s.property⟩, hs⟩

end Cartier473
