import Q473.Polar.Euclidean
import Q473.Polar.Metric
import Q473.Polar.Transport

namespace Q473.Polar

variable {E V Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [Module ℚ V] {P i : ℕ}

def fourthLattice (L : AddSubgroup V) : AddSubgroup (Fin 4 → V) where
  carrier := {x | ∀ k, x k ∈ L}
  zero_mem' := fun _ => L.zero_mem
  add_mem' := fun hx hy k => L.add_mem (hx k) (hy k)
  neg_mem' := fun hx k => L.neg_mem (hx k)

def fourthShort (L : AddSubgroup V) (r : ℝ) : Submodule ℚ (Fin 4 → V) :=
  Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r)

theorem fourfold_marks (L : AddSubgroup V) (r : ℝ)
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
    (T : PolarPrime P → ((Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V)))
    (clear : ∀ s : PolarPrime P, ∀ x ∈ fourthLattice L,
      s.p • T s x ∈ fourthLattice L ∧ s.p • (T s).symm x ∈ fourthLattice L)
    (realize : ∀ s, transportedIntersection (fourthLattice L) (fourthShort L r) (T s) ≃+ M s)
    (metric : ∀ s x, ‖(realize s x : E)‖ ^ 2 = ∑ k, ‖x.val k‖ ^ 2)
    (marked : ∀ s t, point s = point t →
      ∃ f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, f x ∈ fourthLattice L ↔ x ∈ fourthLattice L) ∧
        (∀ x, ∑ k, ‖T t (f x) k‖ ^ 2 = ∑ k, ‖T s x k‖ ^ 2)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  apply marks_of_euclidean_lattices L r coords point hdim O M S scale inside j range pullback
  intro s t hst
  obtain ⟨f, hf, hiso⟩ := marked s t hst
  refine ⟨transportedIsom (T s) (T t) f, ?_, ?_, ?_⟩
  · exact transportedIsom_isometry (T s) (T t) f (fun x => ∑ k, ‖x k‖ ^ 2) hiso
  · intro x hx k
    have h := transportedIsom_integral (fourthLattice L) (T s) (T t) f
      (p := s.p) (q := t.p) (fun y hy => (clear s y hy).2)
      (fun y hy => (clear t y hy).1) (fun y hy => (hf y).mpr hy) x hx
    exact h k
  · intro hstable
    let e := transportedIntersectionEquiv (fourthLattice L) (fourthShort L r)
      (T s) (T t) f hf hstable
    apply exists_linearIsometry_of_addEquiv (M s) (M t)
      (((realize s).symm.trans e).trans (realize t))
    intro x
    obtain ⟨y, rfl⟩ := (realize s).surjective x
    have heq : ‖(realize t (e y) : E)‖ ^ 2 = ‖(realize s y : E)‖ ^ 2 := by
      rw [metric, metric]
      exact transportedIsom_isometry (T s) (T t) f (fun z => ∑ k, ‖z k‖ ^ 2) hiso y.val
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
    simpa only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using hnorm

end Q473.Polar
