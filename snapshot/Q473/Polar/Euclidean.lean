import Q473.Polar.Bridge
import Q473.Polar.Volume

namespace Q473.Polar

open MeasureTheory

variable {E V Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [Module ℚ V] {P i : ℕ}

/-- The coordinate map can include the integral scalar shear. Its image
must be the entire reference lattice, and the pullback of the scaled
lattice must be given by the two-block congruence. -/
theorem marks_of_euclidean_lattices (L : AddSubgroup V) (r : ℝ)
    (coords : IntersectionCoordinates i) (point : PolarPrime P → Y)
    (hdim : Module.finrank ℝ E = 4 * i)
    (O : Submodule ℤ E) [DiscreteTopology O] [IsZLattice ℝ O]
    (M S : PolarPrime P → Submodule ℤ E)
    [∀ s, DiscreteTopology (M s)] [∀ s, IsZLattice ℝ (M s)]
    (scale : ∀ (s : PolarPrime P) x, x ∈ S s ↔ ∃ y ∈ M s, s.p • y = x)
    (inside : ∀ s, S s ≤ O)
    (j : PolarPrime P → ((Fin (2 * i) → ℤ) × (Fin (2 * i) → ℤ) →+ E))
    (range : ∀ s, (j s).range = O.toAddSubgroup)
    (pullback : ∀ s, (S s).toAddSubgroup.comap (j s) =
      intersectionLattice s.p coords.j coords.Z)
    (compare : ∀ s t, point s = point t →
      ∃ G : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, ∑ k, ‖G x k‖ ^ 2 = ∑ k, ‖x k‖ ^ 2) ∧
        (∀ x : Fin 4 → V, (∀ a, x a ∈ L) → ∀ k, (s.p * t.p) • G x k ∈ L) ∧
        ((Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r)).map G.toLinearMap =
          Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r) →
          ∃ e : E ≃ₗᵢ[ℝ] E, ∀ x, x ∈ M s ↔ e x ∈ M t)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  refine ⟨⟨coords, point, fun s => ZLattice.covolume (M s), ZLattice.covolume O,
    ZLattice.covolume_pos O volume, ?_, ?_⟩⟩
  · intro s
    have h := covolume_scaled_index (M s) (S s) O s.prime.pos (scale s) (inside s)
      (j s) (range s) _ (pullback s)
    rw [hdim] at h
    exact h
  · intro s t hst
    obtain ⟨G, hiso, hint, hsub⟩ := compare s t hst
    refine ⟨G, hiso, hint, fun h => ?_⟩
    obtain ⟨e, he⟩ := hsub h
    exact covolume_eq_of_isometry (M s) (M t) e he

end Q473.Polar
