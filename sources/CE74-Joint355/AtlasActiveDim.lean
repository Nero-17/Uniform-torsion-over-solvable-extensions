import AtlasOpenCover
import Q473Plus.Effect.FieldFibreTransfer
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {k : Type} [Field k]

attribute [local instance] specializationOrder in
theorem atlasActiveDim (a : Ranked k) {Y : Scheme.{0}} (j : Y ⟶ a.family.X)
    [IsImmersion j] (active : Set.range j ⊆ a.family.total ∩ a.family.π ⁻¹' a.family.base)
    (b : a.family.B) :
    topologicalKrullDim ↥((j ≫ a.family.π) ⁻¹' {b}) < a.r := by
  by_cases h : b ∈ a.family.base
  · let l : ↥((j ≫ a.family.π) ⁻¹' {b}) →
        ↥(Subtype.val ⁻¹' a.family.total : Set ↥(a.family.π ⁻¹' {b})) :=
      fun y => ⟨⟨j y.val,y.property⟩,(active ⟨y.val,rfl⟩).1⟩
    have emb : IsInducing l := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact j.isEmbedding.isInducing.comp IsInducing.subtypeVal
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (a.fibre_dim _ h)
  · have emp : IsEmpty ↥((j ≫ a.family.π) ⁻¹' {b}) := by
      refine ⟨fun y => h ?_⟩
      have hy : a.family.π (j y.val) = b := y.property
      rw [← hy]
      exact (active ⟨y.val,rfl⟩).2
    unfold topologicalKrullDim
    apply Order.krullDim_lt_coe_iff.mpr
    intro l
    exact isEmptyElim (irreducibleSetEquivPoints (α := ↥((j ≫ a.family.π) ⁻¹' {b})) (l 0))

theorem atlasActiveField (a : Ranked k) {Y : Scheme.{0}} (j : Y ⟶ a.family.X)
    [IsImmersion j] [LocallyOfFiniteType (j ≫ a.family.π)]
    (active : Set.range j ⊆ a.family.total ∩ a.family.π ⁻¹' a.family.base)
    (E : Type) [Field E] (x : Spec (CommRingCat.of E) ⟶ a.family.B) :
    topologicalKrullDim ↥(pullback x (j ≫ a.family.π)) ≤ a.r.pred :=
  ChildTags.fieldFibreBound_of_topological _ (atlasActiveDim a j active) E x
theorem atlasAffineGenericDim {R S E : Type} [CommRing R] [CommRing S] [Field E]
    [Algebra R S] [Algebra R E] [Algebra.FiniteType R S] {r : ℕ}
    (h : ∀ b, topologicalKrullDim ↥((Spec.map (CommRingCat.ofHom (algebraMap R S))) ⁻¹' {b}) < r) :
    ringKrullDim (S ⊗[R] E) ≤ r.pred := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let f := Spec.map (CommRingCat.ofHom (algebraMap R E))
  have ft : LocallyOfFiniteType g :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have bd := ChildTags.fieldFibreBound_of_topological g h E f
  let e : pullback f g ≅ Spec (CommRingCat.of (S ⊗[R] E)) :=
    pullbackSymmetry f g ≪≫ pullbackSpecIso R S E
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (S ⊗[R] E)).ge.trans
    ((IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).le.trans bd)
#print axioms atlasAffineGenericDim
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

