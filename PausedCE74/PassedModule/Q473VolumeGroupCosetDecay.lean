import Q473VolumeGroupCosetMass
import Q473VolumeCosetFixedIntersection
import Q473VolumeCosetFixedSheetLimit
open MeasureTheory Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_group_coset_decay {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (N : ℕ → Subgroup G) [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (ho : ∀ n, IsOpen (N n : Set G))
    (μ : Measure G) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set G), MeasurableSet A →
      μ ((fun x => g * x) ⁻¹' A) = μ A)
    (g : G) (k : ℕ)
    (zero : μ {x : G | ((g ^ k * x : G) : G ⧸ (⨅ n, N n)) =
      (x : G ⧸ (⨅ n, N n))} = 0) :
    Tendsto (fun n => ((fixedSheets (MulAction.toPermHom G (G ⧸ N n) g) k).card : ℝ) /
      Fintype.card (G ⧸ N n)) atTop (𝓝 0) := by
  have mass := fun n => volume_group_coset_mass μ inv (N n) (ho n) (g ^ k)
  have hF := volume_coset_fixed_intersection N anti (g ^ k)
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (mass n).1.nullMeasurableSet) hF.1 ⟨0, measure_ne_top μ _⟩
  rw [hF.2, zero] at h
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  let F := fixedSheets (MulAction.toPermHom G (G ⧸ N n) g) k
  have mem (d : G ⧸ N n) : d ∈ F ↔ (g ^ k) • d = d := by
    simp only [F, fixedSheets, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_pow]
    exact Iff.rfl
  let E : {d : G ⧸ N n // (g ^ k) • d = d} ≃ ↥F :=
    { toFun := fun x => ⟨x.val, (mem x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (mem x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (mass n).2.trans ?_
  exact congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (G ⧸ N n))
    ((Fintype.card_congr E).trans (Fintype.card_coe F))
#print axioms volume_group_coset_decay
end Q473Plus.Cad
