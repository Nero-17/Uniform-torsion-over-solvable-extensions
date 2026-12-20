import Legendre473ProperProjective
import Mathlib.Algebra.Polynomial.Homogenize

open MvPolynomial HomogeneousLocalization
namespace Q473Plus.Effect.RankTables
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G" => homogeneousSubmodule (Fin 2) ℚ
local notation "Y" => (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)
local notation "D" => HomogeneousLocalization.Away G Y

def legendre473_dehom : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), 1]).toRingHom

lemma legendre473_dehom_unit (s : Submonoid.powers Y) :
    IsUnit (legendre473_dehom s.val) := by
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  simp [legendre473_dehom]

def legendre473_chart_val : D →+* Localization.Away Y where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add
  map_mul' := HomogeneousLocalization.val_mul

def legendre473_chart : D →+* Polynomial ℚ :=
  (IsLocalization.lift (M := Submonoid.powers Y) (S := Localization.Away Y)
    legendre473_dehom_unit).comp legendre473_chart_val

lemma legendre473_chart_mk (n : ℕ) (p : MvPolynomial (Fin 2) ℚ)
    (hp : p ∈ G (n • (1 : ℕ))) :
    legendre473_chart (Away.mk G (show Y ∈ G 1 from isHomogeneous_X _ _) n p hp) =
      legendre473_dehom p := by
  rw [legendre473_chart, RingHom.comp_apply]
  change IsLocalization.lift (S := Localization.Away Y) legendre473_dehom_unit
    (Away.mk G (show Y ∈ G 1 from isHomogeneous_X _ _) n p hp).val = _
  rw [Away.val_mk]
  rw [Localization.mk_eq_mk'_apply, IsLocalization.lift_mk'_spec]
  simp [legendre473_dehom]

theorem legendre473_chart_bijective : Function.Bijective legendre473_chart := by
  have hy : Y ∈ G 1 := isHomogeneous_X _ _
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective G hy z
    rw [legendre473_chart_mk] at hz
    have hzero := Polynomial.homogenize_eq_of_isHomogeneous
      (show p.IsHomogeneous (n • (1 : ℕ)) from hp)
      (show MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), 1] p = 0 from hz)
    rw [Polynomial.homogenize_zero] at hzero
    subst p
    apply HomogeneousLocalization.mk_eq_zero_of_num
    exact Subtype.ext rfl
  · intro p
    have hp : p.homogenize p.natDegree ∈ G (p.natDegree • (1 : ℕ)) := by
      simpa only [smul_eq_mul, mul_one] using
        (show p.homogenize p.natDegree ∈ G p.natDegree from
          Polynomial.isHomogeneous_homogenize p)
    refine ⟨Away.mk G hy p.natDegree _ hp, ?_⟩
    rw [legendre473_chart_mk]
    exact Polynomial.aeval_homogenize_X_one p le_rfl

def legendre473_chart_equiv : D ≃+* Polynomial ℚ :=
  RingEquiv.ofBijective legendre473_chart legendre473_chart_bijective

end
end Q473Plus.Effect.RankTables
