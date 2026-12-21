import Q473VolumeTwistBounds
import Q473VolumeFreeFibreRank

open Module Filter Topology
namespace Q473Plus.Cad

/-- The two restrictions may take values in different twists on the same support.
Only the ambient bound needs to be common. -/
theorem volume_cover_twist_normalized_error
    {R K M F I D : Type} [CommRing R] [Field K] [Algebra R K] [Algebra R ℂ]
    [AddCommGroup M] [Module R M] [AddCommGroup F] [Module K F]
    [Fintype I] [Fintype D]
    (basis : Module.Basis I R M)
    (generic : TensorProduct R K M ≃ₗ[K] F)
    (closed : TensorProduct R ℂ M ≃ₗ[ℂ] (D → ℂ))
    {H A L U S : ℕ → Type}
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)] [∀ k, FiniteDimensional ℂ (H k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (L k)] [∀ k, Module ℂ (L k)] [∀ k, FiniteDimensional ℂ (L k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, FiniteDimensional ℂ (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module ℂ (S k)] [∀ k, FiniteDimensional ℂ (S k)]
    (left : ∀ᶠ k in atTop, ∃ f : (I → L k) →ₗ[ℂ] A k, Function.Injective f)
    (right : ∀ᶠ k in atTop, ∃ f : A k →ₗ[ℂ] (I → U k), Function.Injective f)
    (minus : ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] S k, Nonempty (LinearMap.ker f ≃ₗ[ℂ] L k))
    (plus : ∀ᶠ k in atTop, ∃ f : U k →ₗ[ℂ] S k, Nonempty (LinearMap.ker f ≃ₗ[ℂ] H k))
    (m : ℕ → ℕ) (r : ℕ) (C : ℝ)
    (bound : ∀ᶠ k in atTop, (finrank ℂ (S k) : ℝ) ≤ C * (m k : ℝ)^r) :
    finrank K F = Fintype.card D ∧
    ∀ᶠ k in atTop,
      |(finrank ℂ (A k) : ℝ) - (Fintype.card D : ℝ) * finrank ℂ (H k)| ≤
        (Fintype.card D : ℝ) * (C * (m k : ℝ)^r) := by
  have deg := volume_free_fibre_rank basis generic closed
  have size : Fintype.card I = Fintype.card D :=
    (Module.finrank_eq_card_basis ((Module.Basis.baseChange K basis).map generic)).symm.trans deg
  refine ⟨deg, ?_⟩
  filter_upwards [volume_twist_bounds (D := I) left right minus plus, bound] with k h hb
  rw [size] at h
  obtain ⟨lo, hi, hl, hu, hm, hp⟩ := h
  have lower : Fintype.card D * finrank ℂ (H k) ≤
      finrank ℂ (A k) + Fintype.card D * finrank ℂ (S k) := by
    refine (Nat.mul_le_mul_left _ hm).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_right hl _
  have upper : finrank ℂ (A k) ≤
      Fintype.card D * finrank ℂ (H k) + Fintype.card D * finrank ℂ (S k) := by
    rw [← Nat.mul_add]
    exact hu.trans (Nat.mul_le_mul_left _ hp)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card D)))
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast upper
  · apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast lower

#print axioms volume_cover_twist_normalized_error
end Q473Plus.Cad
