import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473.CE74.Spread934

universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) (s : S) (Z : Set X)

set_option backward.isDefEq.respectTransparency false

private theorem restricted_range :
    Set.range (fun y : ↥((f.fiberι s) ⁻¹' Z) => f.fiberι s y.val) =
      {x : X | f x = s ∧ x ∈ Z} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, y.property⟩
    have h : f.fiberι s y.val ∈ Set.range (f.fiberι s) := ⟨y.val, rfl⟩
    rw [f.range_fiberι s] at h
    exact h
  · rintro ⟨hx, hz⟩
    have h : x ∈ Set.range (f.fiberι s) := by
      rw [f.range_fiberι s]
      exact hx
    obtain ⟨y, rfl⟩ := h
    exact ⟨⟨y, hz⟩, rfl⟩

noncomputable def residualHomeo :
    ↥((f.fiberι s) ⁻¹' Z) ≃ₜ ↥{x : X | f x = s ∧ x ∈ Z} := by
  have emb : Topology.IsEmbedding (fun y : ↥((f.fiberι s) ⁻¹' Z) => f.fiberι s y.val) :=
    (f.fiberι s).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  exact emb.toHomeomorph.trans (Homeomorph.setCongr (restricted_range f s Z))

theorem residualHomeo_apply (y : ↥((f.fiberι s) ⁻¹' Z)) :
    (residualHomeo f s Z y).val = f.fiberι s y.val := rfl

theorem residual_fiber_dim :
    topologicalKrullDim ↥((f.fiberι s) ⁻¹' Z) =
      topologicalKrullDim ↥{x : X | f x = s ∧ x ∈ Z} :=
  IsHomeomorph.topologicalKrullDim_eq _ (residualHomeo f s Z).isHomeomorph

theorem residual_complement_dim {I : Type*} (V : I → Set X) :
    topologicalKrullDim ↥((⋃ i, (f.fiberι s) ⁻¹' V i)ᶜ : Set (f.fiber s)) =
      topologicalKrullDim ↥{x : X | f x = s ∧ x ∈ (⋃ i, V i)ᶜ} := by
  have hset : ((⋃ i, (f.fiberι s) ⁻¹' V i)ᶜ : Set (f.fiber s)) =
      (f.fiberι s) ⁻¹' (⋃ i, V i)ᶜ := by
    apply Set.ext
    intro y
    change (¬ y ∈ ⋃ i, (f.fiberι s) ⁻¹' V i) ↔ (¬ f.fiberι s y ∈ ⋃ i, V i)
    simp only [Set.mem_iUnion, Set.mem_preimage]
  rw [hset]
  exact residual_fiber_dim f s (⋃ i, V i)ᶜ

#print axioms residualHomeo_apply
#print axioms residual_fiber_dim
#print axioms residual_complement_dim
end Q473.CE74.Spread934
