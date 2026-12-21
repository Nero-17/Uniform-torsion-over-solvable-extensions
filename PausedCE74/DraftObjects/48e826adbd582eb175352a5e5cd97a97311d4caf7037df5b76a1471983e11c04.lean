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
  apply hb.finite.subset
  intro x hx
  change ‖(x : V)‖ = r at hx
  change dist (x : V) 0 ≤ r
  simpa only [dist_zero_right] using hx.le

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
