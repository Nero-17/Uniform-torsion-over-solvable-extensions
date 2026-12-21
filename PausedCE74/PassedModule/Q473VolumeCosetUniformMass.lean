import Q473VolumeFibreProb

open MeasureTheory
namespace Q473Plus.Cad
open scoped Classical

variable {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (inv : ∀ (g : G) (A : Set Ω), MeasurableSet A →
    μ ((fun x : Ω => g • x) ⁻¹' A) = μ A)
  (H : Subgroup G) [Fintype (G ⧸ H)] (proj : Ω → G ⧸ H)
  (eqv : ∀ (g : G) x, proj (g • x) = g • proj x)
  (meas : ∀ d, MeasurableSet {x | proj x = d})

include inv eqv meas

theorem volume_coset_uniform_mass (γ : G) :
    μ.real {x | γ • proj x = proj x} =
      (Fintype.card {d : G ⧸ H // γ • d = d} : ℝ) / Fintype.card (G ⧸ H) := by
  have h := (volume_finite_projection_uniform (G := G) μ inv proj eqv meas
    (Finset.univ.filter fun d => γ • d = d)).2
  simpa [Measure.real, Fintype.card_subtype] using h

theorem volume_coset_point_mass (d : G ⧸ H) :
    μ.real {x | proj x = d} = 1 / (Fintype.card (G ⧸ H) : ℝ) := by
  simpa [Measure.real] using
    (volume_finite_projection_uniform (G := G) μ inv proj eqv meas {d}).2

theorem volume_coset_invariant_preimage (γ : G) (A : Set (G ⧸ H)) :
    μ {x | γ • proj x ∈ A} = μ (proj ⁻¹' A) := by
  have hm : MeasurableSet (proj ⁻¹' A) := by
    simpa [Set.preimage, Set.mem_setOf_eq] using
      (volume_finite_projection_uniform (G := G) μ inv proj eqv meas
        (Finset.univ.filter fun d => d ∈ A)).1
  have he : {x | γ • proj x ∈ A} = (fun x : Ω => γ • x) ⁻¹' (proj ⁻¹' A) := by
    ext x
    change γ • proj x ∈ A ↔ proj (γ • x) ∈ A
    rw [eqv]
  rw [he, inv γ _ hm]

end Q473Plus.Cad
