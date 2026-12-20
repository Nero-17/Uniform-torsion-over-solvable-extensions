import Mathlib

namespace Q473Plus.Cad

/- The flat projector in a fixed trivialisation.  Closedness is required
   separately for each filtration step, with no finiteness of the index. -/
theorem period25_projector_filtration {X K V I : Type*}
    [TopologicalSpace X] [Field K] [AddCommGroup V] [Module K V]
    (P : V →ₗ[K] V) (idem : ∀ v, P (P v) = P v)
    (F : X → I → Submodule K V) (generic : Set X) (dense : Dense generic)
    (closed : ∀ i, IsClosed {x | ∀ v ∈ F x i, P v ∈ F x i})
    (preserves : ∀ x ∈ generic, ∀ i, ∀ v ∈ F x i, P v ∈ F x i)
    (x : X) (i : I) :
    (F x i ⊓ LinearMap.range P) ⊔ (F x i ⊓ LinearMap.ker P) = F x i := by
  have incl : generic ⊆ {y | ∀ v ∈ F y i, P v ∈ F y i} :=
    fun y hy => preserves y hy i
  have stable : ∀ v ∈ F x i, P v ∈ F x i :=
    closure_minimal incl (closed i) (dense x)
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro v hv
  refine Submodule.mem_sup.mpr ⟨P v, ⟨stable v hv, ⟨v, rfl⟩⟩,
    v - P v, ⟨(F x i).sub_mem hv (stable v hv), ?_⟩, by abel⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub, idem, sub_self])

/- In a local period chart, applying the immersion to the translated
   differential gives a change of frame of the same filtration derivative. -/
theorem period25_common_kernel {K T U V W G : Type*}
    [Field K] [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Nonempty G]
    (period : T →ₗ[K] V) (translated : G → T →ₗ[K] U)
    (immersions : G → U →ₗ[K] V) (injective : ∀ g, Function.Injective (immersions g))
    (frame : G → V ≃ₗ[K] V)
    (compat : ∀ g t, immersions g (translated g t) = frame g (period t))
    (coeff : (G → U) →ₗ[K] W)
    (rank : Module.finrank K (LinearMap.range (coeff.comp (LinearMap.pi translated))) =
      Module.finrank K (LinearMap.range period)) :
    (∀ g, LinearMap.ker (translated g) = LinearMap.ker period) ∧
    LinearMap.ker (LinearMap.pi translated) = LinearMap.ker period ∧
    LinearMap.ker (coeff.comp (LinearMap.pi translated)) = LinearMap.ker period := by
  have test (g : G) (t : T) : translated g t = 0 ↔ period t = 0 := by
    constructor
    · intro h
      apply (frame g).injective
      rw [← compat g t, h, map_zero, map_zero]
    · intro h
      apply injective g
      rw [compat g t, h, map_zero, map_zero]
  have tuple : LinearMap.ker (LinearMap.pi translated) = LinearMap.ker period := by
    ext t
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      obtain ⟨g⟩ := ‹Nonempty G›
      exact (test g t).mp (congrFun h g)
    · intro h
      funext g
      exact (test g t).mpr h
  refine ⟨fun g => ?_, tuple, ?_⟩
  · ext t
    exact test g t
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← tuple]
      intro t ht
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp ht, map_zero]
    · have hc := (coeff.comp (LinearMap.pi translated)).finrank_range_add_finrank_ker
      rw [rank] at hc
      exact Nat.add_left_cancel (period.finrank_range_add_finrank_ker.trans hc.symm)

end Q473Plus.Cad
