import Q473VolumeResidue

namespace Q473Plus.Cad
open Module

theorem volume_truncated_length (K : Type*) [Field K]
    {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (t : R) (ht : t ≠ 0)
    [∀ j : ℕ, FiniteDimensional K (R ⧸ (Ideal.span {t} : Ideal R) ^ j)]
    (n : ℕ) :
    finrank K (R ⧸ (Ideal.span {t} : Ideal R) ^ n) =
      n * finrank K (R ⧸ (Ideal.span {t} : Ideal R)) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, zero_mul]
    exact finrank_zero_of_subsingleton
  | succ j ih =>
    let f := (volumeResidue t j).restrictScalars K
    have onto : Function.Surjective f := volumeResidue_onto t j
    have add := f.finrank_range_add_finrank_ker
    have ker : finrank K (LinearMap.ker f) =
        finrank K (R ⧸ (Ideal.span {t} : Ideal R) ^ j) :=
      (volumeResidueKernelEquiv K t ht j).finrank_eq
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, ker, ih] at add
    rw [Nat.succ_eq_add_one, Nat.add_comm j 1, ← add, add_mul, one_mul]

theorem volume_marked_local_length (K : Type*) [Field K]
    {C : Type*} (marked : Finset C) (e : C → ℕ)
    (R : ↥marked → Type*) [∀ c, CommRing (R c)] [∀ c, IsDomain (R c)]
    [∀ c, Algebra K (R c)] (t : ∀ c, R c) (ht : ∀ c, t c ≠ 0)
    [∀ c, ∀ j : ℕ, FiniteDimensional K (R c ⧸ (Ideal.span {t c} : Ideal (R c)) ^ j)]
    {F : Type*} [AddCommGroup F] [Module K F]
    (factors : F ≃ₗ[K] (∀ c : ↥marked,
      R c ⧸ (Ideal.span {t c} : Ideal (R c)) ^ e c.val)) :
    finrank K F = ∑ c : ↥marked, e c.val *
      finrank K (R c ⧸ (Ideal.span {t c} : Ideal (R c))) := by
  classical
  rw [factors.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun c _ => volume_truncated_length K (t c) (ht c) (e c.val)

#print axioms volume_marked_local_length
end Q473Plus.Cad
