import MonoModelPullback

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n) {R : Type} [CommRing R]

theorem hilbertDomainOfNonempty
    (i : Spec (CommRingCat.of R) ≅ pullback C.chart B.chart)
    (hne : Nonempty (Spec (CommRingCat.of R))) : IsDomain R := by
  have hc : IsIntegral (Spec (CommRingCat.of C.R)) :=
    (affine_isIntegral_iff (CommRingCat.of C.R)).mpr C.domainR
  exact (affine_isIntegral_iff (CommRingCat.of R)).mp
    (isIntegral_of_isOpenImmersion (i.hom ≫ pullback.fst C.chart B.chart))

theorem hilbertDomain
    (i : Spec (CommRingCat.of R) ≅ pullback C.chart B.chart)
    (hd : DenseRange (i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart)) :
    IsDomain R := by
  have hc : IsIntegral (Spec (CommRingCat.of C.R)) :=
    (affine_isIntegral_iff (CommRingCat.of C.R)).mpr C.domainR
  have htarget := Nonempty.map C.chart (inferInstance : Nonempty (Spec (CommRingCat.of C.R)))
  have h : Dense (Set.range (i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart)) := hd
  obtain ⟨_,x,_⟩ := h.nonempty
  exact hilbertDomainOfNonempty C B i ⟨x⟩

end Q473Plus.Effect.FiniteProof.Project19

