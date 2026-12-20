import TowerPeriod25VHS

namespace Q473Plus.Cad
open Set Filter Topology

/-- On each chart the frame spans the filtration step and the rows of
the equation matrix cut out that same step. -/
theorem period25_flat_closed {X K V : Type*} [TopologicalSpace X]
    [Field K] [TopologicalSpace K] [T1Space K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (P : V →ₗ[K] V) (hp : Continuous P)
    (F : X → Submodule K V)
    (charts : ∀ x : X, ∃ (s : Set X) (m n : ℕ)
      (frame : Fin m → X → V) (row : Fin n → X → V →ₗ[K] K),
      s ∈ 𝓝 x ∧
      (∀ j, ContinuousOn (frame j) s) ∧
      (∀ k, ContinuousOn (fun p : X × V => row k p.1 p.2) (s ×ˢ univ)) ∧
      (∀ y ∈ s, F y = Submodule.span K (Set.range fun j => frame j y)) ∧
      (∀ y ∈ s, ∀ v, v ∈ F y ↔ ∀ k, row k y v = 0)) :
    IsClosed {x | ∀ v ∈ F x, P v ∈ F x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨s, m, n, frame, row, hs, hf, hr, spanF, eqF⟩ := charts x
  have xs := mem_of_mem_nhds hs
  have bad : ¬ ∀ j k, row k x (P (frame j x)) = 0 := by
    intro h
    apply hx
    have le : F x ≤ (F x).comap P := by
      conv => lhs; rw [spanF x xs]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (eqF x xs _).mpr (h j)
    exact fun _ hv => le hv
  push_neg at bad
  obtain ⟨j, k, hne⟩ := bad
  have pair : ContinuousAt (fun y => (y, P (frame j y))) x :=
    continuousAt_id.prodMk (hp.continuousAt.comp ((hf j).continuousAt hs))
  have nh : s ×ˢ (Set.univ : Set V) ∈ 𝓝 (x, P (frame j x)) :=
    prod_mem_nhds hs univ_mem
  have scalar : ContinuousAt (fun y => row k y (P (frame j y))) x :=
    ((hr k).continuousAt nh).comp (f := fun y : X => (y, P (frame j y))) pair
  have ev : ∀ᶠ y in 𝓝 x, row k y (P (frame j y)) ≠ 0 :=
    scalar.eventually (isOpen_compl_singleton.mem_nhds hne)
  filter_upwards [hs, ev] with y hy hn
  intro good
  have mem : frame j y ∈ F y := by
    rw [spanF y hy]
    exact Submodule.subset_span ⟨j, rfl⟩
  exact hn ((eqF y hy _).mp (good _ mem) k)

end Q473Plus.Cad
