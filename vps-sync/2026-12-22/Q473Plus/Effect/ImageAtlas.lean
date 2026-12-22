import Q473Plus.Effect.RechartBase
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {K J : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (aff : ∀ i, IsAffineOpen (U i))

abbrev atlasMap (i : J) :=
  letI := baseField π
  letI := (baseRing π (U i)).toAlgebra
  rechart (aff i) (imageEquiv π (U i)).toRingEquiv

theorem atlas_range (i : J) : atlasMap π U aff i ''ᵁ ⊤ = U i :=
  rechart_range _ _

theorem atlas_base (i : J) :
    letI := baseField π
    atlasMap π U aff i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (imageRing π (U i)))) := by
  letI := baseField π
  letI := (baseRing π (U i)).toAlgebra
  exact rechart_base _ _ π (imageEquiv π (U i)).commutes

theorem atlas_generic (i : J) : genericPoint X ∈ atlasMap π U aff i ''ᵁ ⊤ := by
  rw [atlas_range]
  exact ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr (by simpa using (show Nonempty (U i) from inferInstance))

theorem atlas_value (i : J) (a : imageRing π (U i)) :
    X.presheaf.germ _ (genericPoint X) (atlas_generic π U aff i)
      (chartLift (atlasMap π U aff i) a) = (a : X.functionField) := by
  letI := baseField π
  letI := (baseRing π (U i)).toAlgebra
  obtain ⟨s,rfl⟩ := (imageEquiv π (U i)).surjective a
  exact rechart_germ (aff i) (imageEquiv π (U i)).toRingEquiv _
    (atlas_generic π U aff i)
    (((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr
      (by simpa using (show Nonempty (U i) from inferInstance))) s

theorem atlas_cover (cover : iSup U = ⊤) :
    letI := baseField π
    iSup (tupleOpen (fun i => imageRing π (U i)) (atlasMap π U aff)) = ⊤ := by
  letI := baseField π
  exact (congrArg iSup (funext (atlas_range π U aff))).trans cover
end
end Q473Plus.Effect.Payload
