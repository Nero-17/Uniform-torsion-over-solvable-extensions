import TowerPeriod25Flat

namespace Q473Plus.Cad
open Set Topology

theorem period26_flat_family_kernel {X K V I T U W G : Type*}
    [TopologicalSpace X] [Field K] [TopologicalSpace K] [T1Space K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] [Nonempty G]
    (P : V →ₗ[K] V) (hp : Continuous P) (idem : ∀ v, P (P v) = P v)
    (F : X → I → Submodule K V) (generic : Set X) (dense : Dense generic)
    (charts : ∀ (i : I) (x : X), ∃ (s : Set X) (m n : ℕ)
      (basis : Fin m → X → V) (row : Fin n → X → V →ₗ[K] K),
      s ∈ 𝓝 x ∧ (∀ j, ContinuousOn (basis j) s) ∧
      (∀ k, ContinuousOn (fun p : X × V => row k p.1 p.2) (s ×ˢ univ)) ∧
      (∀ y ∈ s, F y i = Submodule.span K (Set.range fun j => basis j y)) ∧
      (∀ y ∈ s, ∀ v, v ∈ F y i ↔ ∀ k, row k y v = 0))
    (preserves : ∀ x ∈ generic, ∀ i, ∀ v ∈ F x i, P v ∈ F x i)
    (period : X → T →ₗ[K] V) (translated : X → G → T →ₗ[K] U)
    (immersions : X → G → U →ₗ[K] V)
    (injective : ∀ x g, Function.Injective (immersions x g))
    (frame : X → G → V ≃ₗ[K] V)
    (compat : ∀ x g t, immersions x g (translated x g t) = frame x g (period x t))
    (coeff : X → (G → U) →ₗ[K] W)
    (rank : ∀ x, Module.finrank K (LinearMap.range
      ((coeff x).comp (LinearMap.pi (translated x)))) =
      Module.finrank K (LinearMap.range (period x))) (x : X) :
    (∀ i, (F x i ⊓ LinearMap.range P) ⊔ (F x i ⊓ LinearMap.ker P) = F x i) ∧
    (∀ g, LinearMap.ker (translated x g) = LinearMap.ker (period x)) ∧
    LinearMap.ker (LinearMap.pi (translated x)) = LinearMap.ker (period x) ∧
    LinearMap.ker ((coeff x).comp (LinearMap.pi (translated x))) =
      LinearMap.ker (period x) := by
  exact ⟨period25_projector_filtration P idem F generic dense
    (fun i => period25_flat_closed P hp (fun y => F y i) (charts i)) preserves x,
    period25_common_kernel (period x) (translated x) (immersions x)
      (injective x) (frame x) (compat x) (coeff x) (rank x)⟩

end Q473Plus.Cad
