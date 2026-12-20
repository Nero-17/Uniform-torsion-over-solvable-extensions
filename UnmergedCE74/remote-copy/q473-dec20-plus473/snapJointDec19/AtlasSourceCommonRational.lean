import AtlasSourceCommonDominance

import Mathlib.AlgebraicGeometry.Birational.Dominant
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
theorem sourceCommonRational {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    [IsDomain (C.R ⊗[K] ℂ)]
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))]
    {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of ℂ))
    {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (baseT : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap ℂ D)))
    {W Y : Scheme.{0}} [IsIntegral W]
    (l : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) [IsOpenImmersion l]
    (r : Y ⟶ W) [IsOpenImmersion r] [IsDominant r]
    (w : W ⟶ Spec (CommRingCat.of ℂ))
    (left : r ≫ w = l ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))
    (f : W.RationalMap T) [f.IsDominant] [f.IsOver w t]
    {F : Type} [Field F] [Algebra (C.R ⊗[K] ℂ) F] [IsFractionRing (C.R ⊗[K] ℂ) F]
    [Algebra ℂ F] [IsScalarTower ℂ (C.R ⊗[K] ℂ) F] :
    ∃ σ : D →ₐ[ℂ] F, Function.Injective σ := by
  obtain ⟨p,hp,eq⟩ := Scheme.RationalMap.IsOver.exists_partialMap_over (f := f)
    (sX := w) (sY := t)
  have dom : IsDominant p.hom := p.isDominant_toRationalMap_iff.mp (eq.symm ▸ ‹f.IsDominant›)
  have ne : Nonempty p.domain := p.dense_domain.nonempty.to_subtype
  exact sourceCommonDominance (F:=F) C base t k baseT l r p.domain.ι p.hom w left (p.over _ t)
#print axioms sourceCommonRational
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
