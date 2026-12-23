import s04_1240_3_pure_component_dominance
import s04_1240_3_dominant_component_open
import s04_1240_3_smooth_components
import s04_1240_3_disjoint_images
import s04_1240_3_relative_geometric_bijective
import Q473Plus.Effect.SeparatedGraph
import Q473Plus.Effect.SmoothReduced
import Q473Plus.Effect.GeometricIso

namespace Q473.Classification1240
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Order
open Q473Plus.Effect
open Q473.RelativeGeometric1240

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem conditional {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType π] [QuasiCompact π] [GeometricallyIntegral π]
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f]
    [Smooth (f ≫ π)]
    (hp : ∀ C ∈ irreducibleComponents X, ∀ D ∈ irreducibleComponents X,
      topologicalKrullDim C = topologicalKrullDim D)
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ Spec (.of K)),
      Function.Bijective (fun g : {g : Spec (.of L) ⟶ X // g ≫ f ≫ π = s} =>
        (⟨g.val ≫ f, by rw [Category.assoc, g.property]⟩ :
          {g : Spec (.of L) ⟶ Y // g ≫ π = s}))) :
    IsIso f ∧
    (∀ {U : Scheme.{0}} (u : U ⟶ Spec (.of K)) (L : Type) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ pullback (f ≫ π) u =>
        g ≫ changeMap f π u)) := by
  obtain ⟨h, hchange⟩ := absolute_and_change f π points
  refine ⟨?_, hchange⟩
  have sq : IsPullback (𝟙 Y) π π (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp
  haveI : IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral (f := π) (𝟙 (Spec (CommRingCat.of K))) _ _ sq
  haveI : IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  letI : UniversallyInjective f := Payload.geometric_injective f (fun L _ _ => (h L).1)
  letI : Surjective f := Atlas.geometric_surjective f (fun L _ _ => (h L).2)
  letI := LocallyQuasiFinite.of_injective f.injective
  haveI : Nonempty X := f.surjective.nonempty
  have ho : ∀ C ∈ irreducibleComponents X,
      ∃ U : Set Y, IsOpen U ∧ Dense U ∧ U ⊆ f '' C := by
    intro C hC
    exact AlgebraicGeometry.Q473.DominantComponent1240.dominant_component_open f C hC
      (PureComponent1240.pure_component_dominance π f f.surjective hp C hC)
  haveI : IrreducibleSpace X :=
    (CE74.DisjointImages.unique_component_and_irreducible f f.continuous f.injective ho
      (Smooth1240.smooth_components (f ≫ π))).2
  haveI : AlgebraicGeometry.IsReduced X := RankTables.smoothReduced (f ≫ π)
  haveI : IsIntegral X :=
    (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨inferInstance, inferInstance⟩
  letI := ComponentDimension1240.baseField π
  letI : CharZero Y.functionField :=
    charZero_of_injective_algebraMap (algebraMap K Y.functionField).injective
  exact Payload.separated_graph_iso f normal h

end Q473.Classification1240
