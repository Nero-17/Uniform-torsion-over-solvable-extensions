import Q473VolumeCosetUniformMass
import Q473VolumeCosetFixedIntersection
import Q473VolumeCosetFixedSheetLimit
open MeasureTheory
open scoped Classical
namespace Q473Plus.Cad

theorem volume_group_coset_mass {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set G), MeasurableSet A → μ ((fun x => g * x) ⁻¹' A) = μ A)
    (H : Subgroup G) [Fintype (G ⧸ H)] (ho : IsOpen (H : Set G)) (γ : G) :
    MeasurableSet {x : G | ((γ * x : G) : G ⧸ H) = (x : G ⧸ H)} ∧
    (μ {x : G | ((γ * x : G) : G ⧸ H) = (x : G ⧸ H)}).toReal =
      (Fintype.card {d : G ⧸ H // γ • d = d} : ℝ) / Fintype.card (G ⧸ H) := by
  have meas : ∀ d : G ⧸ H, MeasurableSet {x : G | (x : G ⧸ H) = d} := by
    intro d
    refine Quotient.inductionOn d ?_
    intro a
    simp only [QuotientGroup.eq]
    exact (ho.preimage (show Continuous (fun x : G => x⁻¹ * a) by fun_prop)).measurableSet
  constructor
  · simp only [QuotientGroup.eq]
    exact (ho.preimage (show Continuous (fun x : G => (γ * x)⁻¹ * x) by fun_prop)).measurableSet
  · exact volume_coset_uniform_mass μ inv H (fun x : G => (x : G ⧸ H))
      (fun _ _ => rfl) meas γ

#print axioms volume_group_coset_mass
end Q473Plus.Cad
