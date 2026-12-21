import Mathlib
namespace Q473Plus.Lie.Grid.Model
variable {R : Type} [CommRing R] {P Q T : R}

noncomputable def markingRestrict99 (h : P ∣ Q) : Localization.Away P →+* Localization.Away Q :=
  IsLocalization.Away.lift P (S := Localization.Away P)
    (g := algebraMap R (Localization.Away Q))
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit Q))

theorem marking_restrict_apply99 (h : P ∣ Q) (x : R) :
    markingRestrict99 h (algebraMap R (Localization.Away P) x) =
      algebraMap R (Localization.Away Q) x := by
  unfold markingRestrict99
  rw [IsLocalization.Away.lift_eq]

theorem marking_restrict_comp99 (h : P ∣ Q) (k : Q ∣ T) :
    (markingRestrict99 k).comp (markingRestrict99 h) = markingRestrict99 (h.trans k) := by
  apply IsLocalization.ringHom_ext (M := .powers P)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,marking_restrict_apply99]

theorem marking_intersection99 (q : PrimeSpectrum R) :
    q ∈ PrimeSpectrum.basicOpen (P*Q) ↔
      q ∈ PrimeSpectrum.basicOpen P ∧ q ∈ PrimeSpectrum.basicOpen Q := by
  change P*Q ∉ q.asIdeal ↔ P ∉ q.asIdeal ∧ Q ∉ q.asIdeal
  rw [q.isPrime.mul_mem_iff_mem_or_mem,not_or]

#print axioms marking_restrict_comp99
end Q473Plus.Lie.Grid.Model
