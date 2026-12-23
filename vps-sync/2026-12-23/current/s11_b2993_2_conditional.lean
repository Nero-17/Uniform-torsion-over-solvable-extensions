import Mathlib

namespace Q473.CE74.Restriction2993
open Module

/-- C is the field of constants of the component, E the residue field. -/
theorem pointTower (C E K : Type*) [Field C] [Field E] [Field K]
    [Algebra ℚ C] [Algebra ℚ E] [Algebra ℚ K]
    [Algebra C E] [Algebra E K]
    [IsScalarTower ℚ C E] [IsScalarTower ℚ E K]
    [FiniteDimensional ℚ K] {d : ℕ} (hd : finrank ℚ K ≤ d) :
    Function.Injective (algebraMap C E) ∧ Function.Injective (algebraMap E K) ∧
    Function.Injective ((algebraMap E K) ∘ (algebraMap C E)) ∧
    finrank C E ≤ d ∧ finrank E K ≤ d := by
  have hK : 0 < finrank ℚ K := Module.finrank_pos
  have hE : finrank ℚ E ∣ finrank ℚ K :=
    Module.finrank_dvd_finrank_right ℚ E K
  have hC : finrank C E ∣ finrank ℚ E :=
    Module.finrank_dvd_finrank_left ℚ C E
  have hEK : finrank E K ∣ finrank ℚ K :=
    Module.finrank_dvd_finrank_left ℚ E K
  exact ⟨(algebraMap C E).injective, (algebraMap E K).injective,
    (algebraMap E K).injective.comp (algebraMap C E).injective,
    (Nat.le_of_dvd hK (hC.trans hE)).trans hd,
    (Nat.le_of_dvd hK hEK).trans hd⟩

variable {R H T G D : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup T] [Module R T] [Group G] [Group D]

/-- Transport an action on the relative first homology lattice to the Tate lattice. -/
def transport (e : H ≃ₗ[R] T) (f : H ≃ₗ[R] H) : T ≃ₗ[R] T :=
  (e.symm.trans f).trans e

theorem tateImage (ρ : G →* (H ≃ₗ[R] H)) (res : D →* G)
    (τ : D →* (T ≃ₗ[R] T)) (e : H ≃ₗ[R] T)
    (comparison : ∀ g x, e (ρ (res g) x) = τ g (e x)) :
    Set.range τ = transport e '' Set.range (ρ.comp res) := by
  have he (g : D) : transport e ((ρ.comp res) g) = τ g := by
    ext x
    change e (ρ (res g) (e.symm x)) = τ g x
    rw [comparison, e.apply_symm_apply]
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, he g⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (he g).symm⟩

theorem finiteTransport (e : H ≃ₗ[R] T)
    (images : Set (Set (H ≃ₗ[R] H))) (hf : images.Finite) :
    {s : Set (T ≃ₗ[R] T) | ∃ t ∈ images, transport e '' t = s}.Finite :=
  hf.image (fun t => transport e '' t)

end Q473.CE74.Restriction2993
