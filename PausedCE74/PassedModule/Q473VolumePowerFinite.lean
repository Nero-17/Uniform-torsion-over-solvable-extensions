import Q473VolumeLocalLength

namespace Q473Plus.Cad
open Module

private theorem finite_from_kernel_and_target {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (f : X →ₗ[K] Y) (onto : Function.Surjective f)
    [FiniteDimensional K Y] [FiniteDimensional K (LinearMap.ker f)] :
    FiniteDimensional K X := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  apply Module.Finite.of_surjective ((LinearMap.ker f).subtype.coprod s)
  intro x
  have h : f (s (f x)) = f x := DFunLike.congr_fun hs (f x)
  have hx : x - s (f x) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  refine ⟨(⟨_, hx⟩, f x), ?_⟩
  change x - s (f x) + s (f x) = x
  exact sub_add_cancel _ _

theorem volume_power_finite (K : Type*) [Field K]
    {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (t : R) (ht : t ≠ 0)
    [FiniteDimensional K (R ⧸ (Ideal.span {t} : Ideal R))]
    (n : ℕ) : FiniteDimensional K (R ⧸ (Ideal.span {t} : Ideal R) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  | succ j ih =>
    rw [Nat.add_comm j 1]
    let f := (volumeResidue t j).restrictScalars K
    letI : FiniteDimensional K (R ⧸ (Ideal.span {t} : Ideal R) ^ j) := ih
    letI : FiniteDimensional K (LinearMap.ker f) :=
      Module.Finite.of_surjective (volumeResidueKernelEquiv K t ht j).symm.toLinearMap
        (volumeResidueKernelEquiv K t ht j).symm.surjective
    exact finite_from_kernel_and_target f (volumeResidue_onto t j)

theorem volume_power_length_from_finite_fibre (K : Type*) [Field K]
    {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (t : R) (ht : t ≠ 0)
    {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (fibre : B →ₗ[K] (R ⧸ (Ideal.span {t} : Ideal R)))
    (onto : Function.Surjective fibre) (n : ℕ) :
    finrank K (R ⧸ (Ideal.span {t} : Ideal R) ^ n) =
      n * finrank K (R ⧸ (Ideal.span {t} : Ideal R)) := by
  letI : FiniteDimensional K (R ⧸ (Ideal.span {t} : Ideal R)) :=
    Module.Finite.of_surjective fibre onto
  letI : ∀ j : ℕ, FiniteDimensional K (R ⧸ (Ideal.span {t} : Ideal R) ^ j) :=
    volume_power_finite K t ht
  exact volume_truncated_length K t ht n

#print axioms volume_power_length_from_finite_fibre
end Q473Plus.Cad

