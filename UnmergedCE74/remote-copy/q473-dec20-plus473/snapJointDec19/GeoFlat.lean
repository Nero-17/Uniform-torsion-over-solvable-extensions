import TowerPeriod25Flat

namespace Q473Plus.Cad
open Set Filter Topology

theorem geo53_flat_filtration {X K V I : Type*} [TopologicalSpace X]
    [Field K] [TopologicalSpace K] [T1Space K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (P : V →ₗ[K] V) (hp : Continuous P) (idem : ∀ v, P (P v) = P v)
    (F : X → I → Submodule K V) (generic : Set X) (dense : Dense generic)
    (charts : ∀ (i : I) (x : X), ∃ (s : Set X) (m n : ℕ)
      (frame : Fin m → X → V) (row : Fin n → X → V →ₗ[K] K),
      s ∈ 𝓝 x ∧
      (∀ j, ContinuousOn (frame j) s) ∧
      (∀ k, ContinuousOn (fun p : X × V => row k p.1 p.2) (s ×ˢ univ)) ∧
      (∀ y ∈ s, F y i = Submodule.span K (Set.range fun j => frame j y)) ∧
      (∀ y ∈ s, ∀ v, v ∈ F y i ↔ ∀ k, row k y v = 0))
    (preserves : ∀ x ∈ generic, ∀ i, ∀ v ∈ F x i, P v ∈ F x i)
    (x : X) (i : I) :
    (∀ v ∈ F x i, P v ∈ F x i ∧ v - P v ∈ F x i) ∧
    Disjoint (F x i ⊓ LinearMap.range P) (F x i ⊓ LinearMap.ker P) ∧
    (F x i ⊓ LinearMap.range P) ⊔ (F x i ⊓ LinearMap.ker P) = F x i := by
  have closed (j : I) : IsClosed {y | ∀ v ∈ F y j, P v ∈ F y j} :=
    period25_flat_closed P hp (fun y => F y j) (charts j)
  refine ⟨?_, ?_, period25_projector_filtration P idem F generic dense closed preserves x i⟩
  · have incl : generic ⊆ {y | ∀ v ∈ F y i, P v ∈ F y i} :=
      fun y hy => preserves y hy i
    have stable : ∀ v ∈ F x i, P v ∈ F x i :=
      closure_minimal incl (closed i) (dense x)
    exact fun v hv => ⟨stable v hv, (F x i).sub_mem hv (stable v hv)⟩
  · apply disjoint_iff.mpr
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨u, hu⟩ := hv.1.2
    have hz := LinearMap.mem_ker.mp hv.2.2
    have zero : v = 0 := hu.symm.trans
      ((idem u).symm.trans ((congrArg P hu).trans hz))
    rw [zero]
    exact Submodule.zero_mem _

end Q473Plus.Cad
