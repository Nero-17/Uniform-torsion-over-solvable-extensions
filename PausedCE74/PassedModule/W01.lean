import Mathlib

namespace Q473.Audit.W01

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]

/-- The metric on real homology is the one induced by the positive definite form. -/
theorem finite_norm_fibre (r : ℝ) :
    Set.Finite {x : Λ | ‖(x : V)‖ = r} := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  have hc : IsClosed (Λ : Set V) := Λ.toAddSubgroup.isClosed_of_discrete
  have he : Topology.IsClosedEmbedding (fun x : Λ => (x : V)) :=
    hc.isClosedEmbedding_subtypeVal
  have hb := he.isCompact_preimage (isCompact_closedBall (0 : V) r)
  have cover : (fun x : Λ => (x : V)) ⁻¹' Metric.closedBall (0 : V) r ⊆
      ⋃ y : Λ, ({y} : Set Λ) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := hb.elim_finite_subcover (fun y : Λ => ({y} : Set Λ))
    (fun _ => isOpen_discrete _) cover
  apply t.finite_toSet.subset
  intro x hx
  have mem : x ∈ (fun y : Λ => (y : V)) ⁻¹' Metric.closedBall (0 : V) r := by
    change ‖(x : V)‖ = r at hx
    change dist (x : V) 0 ≤ r
    simpa only [dist_zero_right] using hx.le
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht mem)
  obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
  exact (Set.mem_singleton_iff.mp hxy).symm ▸ hyt

/-- The independent choices for the images of a finite integral basis form a finite type. -/
theorem finite_basis_images {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ Λ) :
    Finite (∀ i : ι, {x : Λ // ‖(x : V)‖ = ‖(b i : V)‖}) := by
  letI : ∀ i : ι, Finite {x : Λ // ‖(x : V)‖ = ‖(b i : V)‖} :=
    fun i => (finite_norm_fibre Λ ‖(b i : V)‖).to_subtype
  infer_instance

theorem finite_faithful_isometries {ι G : Type*} [Finite ι]
    (b : Module.Basis ι ℤ Λ) (ρ : G → (Λ ≃ₗ[ℤ] Λ))
    (faithful : Function.Injective ρ)
    (metric : ∀ g x, ‖(ρ g x : V)‖ = ‖(x : V)‖) : Finite G := by
  letI := finite_basis_images Λ b
  refine Finite.of_injective
    (fun g : G => fun i : ι =>
      (⟨ρ g (b i), metric g (b i)⟩ : {x : Λ // ‖(x : V)‖ = ‖(b i : V)‖})) ?_
  intro g h hgh
  apply faithful
  have e : (ρ g).toLinearMap = (ρ h).toLinearMap := by
    apply b.ext
    intro i
    exact congrArg Subtype.val (congrFun hgh i)
  exact LinearEquiv.ext fun x => LinearMap.congr_fun e x

end Q473.Audit.W01
