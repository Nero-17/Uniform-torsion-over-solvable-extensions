import Mathlib

open Module Filter Topology
namespace Q473Plus.Cad

/-- The two restrictions may take values in different twists on the same support.
Only the ambient bound needs to be common. -/
theorem volume_twist_bounds {D : Type} [Fintype D]
    {H A L U S : ℕ → Type}
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)] [∀ k, FiniteDimensional ℂ (H k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (L k)] [∀ k, Module ℂ (L k)] [∀ k, FiniteDimensional ℂ (L k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, FiniteDimensional ℂ (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module ℂ (S k)] [∀ k, FiniteDimensional ℂ (S k)]
    (left : ∀ᶠ k in atTop, ∃ f : (D → L k) →ₗ[ℂ] A k, Function.Injective f)
    (right : ∀ᶠ k in atTop, ∃ f : A k →ₗ[ℂ] (D → U k), Function.Injective f)
    (minus : ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] S k, Nonempty (LinearMap.ker f ≃ₗ[ℂ] L k))
    (plus : ∀ᶠ k in atTop, ∃ f : U k →ₗ[ℂ] S k, Nonempty (LinearMap.ker f ≃ₗ[ℂ] H k)) :
    ∀ᶠ k in atTop, ∃ lo hi : ℕ,
      Fintype.card D * lo ≤ finrank ℂ (A k) ∧
      finrank ℂ (A k) ≤ Fintype.card D * hi ∧
      finrank ℂ (H k) ≤ lo + finrank ℂ (S k) ∧
      hi ≤ finrank ℂ (H k) + finrank ℂ (S k) := by
  filter_upwards [left, right, minus, plus] with k hl hu hm hp
  obtain ⟨l, il⟩ := hl
  obtain ⟨u, iu⟩ := hu
  obtain ⟨f, ⟨ef⟩⟩ := hm
  obtain ⟨g, ⟨eg⟩⟩ := hp
  refine ⟨finrank ℂ (L k), finrank ℂ (U k), ?_, ?_, ?_, ?_⟩
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective il
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective iu
  · have h := f.finrank_range_add_finrank_ker
    rw [ef.finrank_eq] at h
    have hr := (LinearMap.range f).finrank_le
    omega
  · have h := g.finrank_range_add_finrank_ker
    rw [eg.finrank_eq] at h
    have hr := (LinearMap.range g).finrank_le
    omega

theorem volume_twist_common_target {H L R S : Type}
    [AddCommGroup H] [Module ℂ H] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup R] [Module ℂ R] [AddCommGroup S] [Module ℂ S]
    (f : H →ₗ[ℂ] R) (e : LinearMap.ker f ≃ₗ[ℂ] L)
    (j : R →ₗ[ℂ] S) (hj : Function.Injective j) :
    ∃ g : H →ₗ[ℂ] S, Nonempty (LinearMap.ker g ≃ₗ[ℂ] L) := by
  refine ⟨j.comp f, ?_⟩
  have h : LinearMap.ker (j.comp f) = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun hx => hj (hx.trans (map_zero j).symm), fun hx => by rw [hx, map_zero]⟩
  rw [h]
  exact ⟨e⟩

end Q473Plus.Cad
