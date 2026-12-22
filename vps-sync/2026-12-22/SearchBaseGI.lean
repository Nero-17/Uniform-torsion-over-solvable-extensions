import SearchNormalGI
import CommonChartBase
import Q473Plus.Effect.DenseGI
import Q473Plus.Effect.NormalChart
import Q473Plus.Effect.FieldPoints
import Q473Plus.Effect.BuildSeed

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [CharZero K]

theorem smoothPointIntegral {B : Scheme.{0}} [IsIntegral B]
    (t : B ⟶ Spec (CommRingCat.of K)) [Smooth t]
    (b : Spec (CommRingCat.of K) ⟶ B) (hb : b ≫ t = 𝟙 _)
    (refs : SchemeCitations) : GeometricallyIntegral t := by
  obtain ⟨U,au,mem,_⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (b (IsLocalRing.closedPoint K)))
  have ne : Nonempty U := ⟨⟨_,mem⟩⟩
  letI := (baseRing t U).toAlgebra
  haveI := normal_chart_of_smooth t refs U au ne
  have hit : b (IsLocalRing.closedPoint K) ∈ au.fromSpec ''ᵁ ⊤ := by
    have hr : b (IsLocalRing.closedPoint K) ∈ Set.range au.fromSpec := by
      rw [au.range_fromSpec]
      exact mem
    obtain ⟨z,hz⟩ := hr
    exact ⟨z,trivial,hz⟩
  obtain ⟨p,_⟩ := point_factor t au.fromSpec (chartBaseMap t au) b
    (by rw [hb]; exact (Spec.map_id _).symm) hit
  haveI : IsDominant au.fromSpec := by
    rw [isDominant_iff,DenseRange,au.range_fromSpec]
    exact U.isOpen.dense ⟨_,mem⟩
  haveI : GeometricallyIntegral (au.fromSpec ≫ t) := by
    rw [chartBaseMap t au]
    exact Q473Plus.Effect.RelativeConstants.normal_point_geometricallyIntegral p
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian t
  haveI : QuasiCompact (au.fromSpec ≫ t) := by
    rw [chartBaseMap t au]
    infer_instance
  haveI : QuasiCompact au.fromSpec := QuasiCompact.of_comp au.fromSpec t
  exact Q473Plus.Dominance.geometricallyIntegral_of_dense au.fromSpec t

theorem validPointIntegral (a : Ranked K) [IsIntegral a.family.B] [Smooth a.family.t]
    (valid : ∃ b, a.family.valid b) (refs : SchemeCitations) :
    GeometricallyIntegral a.family.t := by
  obtain ⟨b,hb⟩ := valid
  exact smoothPointIntegral a.family.t b hb.1 refs

#print axioms validPointIntegral
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
