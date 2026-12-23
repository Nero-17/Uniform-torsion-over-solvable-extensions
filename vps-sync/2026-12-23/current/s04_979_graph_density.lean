import Mathlib
namespace Q473.CE74.Elimination979
noncomputable section
open MvPolynomial

variable {A K : Type*} [CommRing A] [Field K] (D : A)
    (j : A →+* K) (hj : Function.Injective j) (hd : D ≠ 0)

theorem denominator_unit (hj : Function.Injective j) (hd : D ≠ 0) : IsUnit (j D) :=
  isUnit_iff_ne_zero.mpr fun h => hd (hj (h.trans (map_zero j).symm))

def fraction (hj : Function.Injective j) (hd : D ≠ 0) : Localization.Away D →+* K :=
  IsLocalization.Away.lift D (denominator_unit D j hj hd)

include hj hd in
theorem fraction_zero (z : Localization.Away D) :
    fraction D j hj hd z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    obtain ⟨⟨a,s⟩, h⟩ := IsLocalization.surj (Submonoid.powers D) z
    change z * algebraMap A (Localization.Away D) s.val =
      algebraMap A (Localization.Away D) a at h
    have ha : j a = 0 := by
      have eq := congrArg (fraction D j hj hd) h
      rw [map_mul, hz, zero_mul] at eq
      simpa only [fraction, IsLocalization.Away.lift_eq] using eq.symm
    have az : a = 0 := hj (ha.trans (map_zero j).symm)
    rw [az, map_zero] at h
    exact (IsLocalization.map_units (Localization.Away D) s).mul_left_inj.mp
      (h.trans (zero_mul _).symm)
  · intro h
    rw [h, map_zero]

variable {L ι : Type*} [Field L] [Algebra L A]
def graph (num : ι → A) : MvPolynomial ι L →+* Localization.Away D :=
  eval₂Hom ((algebraMap A (Localization.Away D)).comp (algebraMap L A))
    (fun i => algebraMap A (Localization.Away D) (num i) * IsLocalization.Away.invSelf D)

theorem inverse_equation :
    algebraMap A (Localization.Away D) D * IsLocalization.Away.invSelf D = 1 :=
  IsLocalization.Away.mul_invSelf D

include hj hd in
theorem graph_substitution (num : ι → A) (i : ι) :
    ((fraction D j hj hd).comp (graph (L := L) D num)) (X i) = j (num i) / j D := by
  have hx : graph (L := L) D num (X i) =
      algebraMap A (Localization.Away D) (num i) * IsLocalization.Away.invSelf D := by
    simp [graph]
  rw [RingHom.comp_apply, hx, map_mul]
  apply (eq_div_iff (denominator_unit D j hj hd).ne_zero).mpr
  have he : fraction D j hj hd (algebraMap A (Localization.Away D) D) = j D :=
    IsLocalization.Away.lift_eq _ _ _
  rw [mul_assoc, ← he, ← map_mul, mul_comm (IsLocalization.Away.invSelf D),
      inverse_equation, map_one, mul_one]
  exact IsLocalization.Away.lift_eq _ _ _

include hj hd in
theorem contracted_kernel (num : ι → A) :
    RingHom.ker (graph (L := L) D num) =
      RingHom.ker ((fraction D j hj hd).comp (graph (L := L) D num)) := by
  ext P
  rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, fraction_zero]

/- Density inside the target closed affine chart is equality with its
generic point ideal. The prescribed equations give the forward containment. -/
include hj hd in
theorem dominant_iff (num : ι → A) (I : Ideal (MvPolynomial ι L)) [I.IsPrime]
    (relations : I ≤ RingHom.ker (graph D num)) :
    closure (Set.range (PrimeSpectrum.comap (graph (L := L) D num))) =
      PrimeSpectrum.zeroLocus I ↔
    RingHom.ker ((fraction D j hj hd).comp (graph (L := L) D num)) = I := by
  rw [← contracted_kernel D j hj hd num, PrimeSpectrum.closure_range_comap]
  constructor
  · intro h
    have mem : (⟨I, inferInstance⟩ : PrimeSpectrum (MvPolynomial ι L)) ∈
        PrimeSpectrum.zeroLocus (RingHom.ker (graph (L := L) D num)) := by
      rw [h]
      exact fun _ hx => hx
    exact le_antisymm (show RingHom.ker (graph D num) ≤ I from mem) relations
  · intro h
    rw [h]

end
end Q473.CE74.Elimination979
