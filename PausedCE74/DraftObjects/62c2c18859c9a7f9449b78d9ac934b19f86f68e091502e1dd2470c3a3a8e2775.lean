import Q473VolumeGraded
namespace Q473Plus.Cad
variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def volumeResidue (t : R) (j : ℕ) :
    (R ⧸ (Ideal.span {t} : Ideal R) ^ (1+j)) →ₗ[R] R ⧸ (Ideal.span {t} : Ideal R) :=
  ((Ideal.span {t} : Ideal R) ^ (1+j)).liftQ (Ideal.span {t} : Ideal R).mkQ (by
    rw [Submodule.ker_mkQ, Ideal.span_singleton_pow, pow_add, pow_one]
    intro x hx
    rw [Ideal.mem_span_singleton] at hx ⊢
    exact dvd_trans (dvd_mul_right t _) hx)

theorem volumeResidue_onto (t : R) (j : ℕ) :
    Function.Surjective (volumeResidue t j) := by
  intro y
  obtain ⟨x, rfl⟩ := (Ideal.span {t} : Ideal R).mkQ_surjective y
  exact ⟨((Ideal.span {t} : Ideal R) ^ (1+j)).mkQ x, rfl⟩

theorem volumeResidue_ker (t : R) (j : ℕ) :
    LinearMap.ker (volumeResidue t j) = LinearMap.range (volumePowerMap t 1 j) := by
  ext y
  obtain ⟨x, rfl⟩ := ((Ideal.span {t} : Ideal R) ^ (1+j)).mkQ_surjective y
  rw [LinearMap.mem_ker]
  change (Ideal.span {t} : Ideal R).mkQ x = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by simp [volumePowerMap]⟩
  · rintro ⟨a, ha⟩
    have h := congrArg (volumeResidue t j) ha
    change (Ideal.span {t} : Ideal R).mkQ (t ^ 1 * a) =
      (Ideal.span {t} : Ideal R).mkQ x at h
    rw [← Ideal.mem_span_singleton, ← Submodule.Quotient.mk_eq_zero]
    change (Ideal.span {t} : Ideal R).mkQ x = 0
    rw [← h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, pow_one]
    exact dvd_mul_right t a

noncomputable def volumeResidueKernelEquiv (K : Type*) [Field K] [Algebra K R]
    (t : R) (ht : t ≠ 0) (j : ℕ) :
    LinearMap.ker ((volumeResidue t j).restrictScalars K) ≃ₗ[K]
      (R ⧸ (Ideal.span {t} : Ideal R) ^ j) := by
  have e := (volumePowerEquiv t ht 1 j).symm
  rw [← volumeResidue_ker] at e
  exact e.restrictScalars K

#print axioms volumeResidueKernelEquiv
end Q473Plus.Cad
