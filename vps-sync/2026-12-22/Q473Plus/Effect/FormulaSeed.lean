import Q473Plus.Effect.FixedSeedMap
import Q473Plus.Effect.TensorRelations
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
noncomputable section
variable {K L R : Type} [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra K L]


open Atlas MvPolynomial
variable {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
  (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
  (hf : f = Spec.map (CommRingCat.ofHom (algebraMap K L)))


include base hf in
theorem formula_seed_dominant {z : ℕ} (zgens : Fin z → L)
    (full : Algebra.adjoin K (Set.range zgens) = ⊤)
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) f)]
    {Y T : Scheme.{0}} [Nonempty Y]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    {D : Type} [CommRing D] [Algebra L D] [Nontrivial D]
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (baseT : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L D))) :
    ∃ F : Formula K (Fin (C.m + z)),
      let h := chartExpression (tensorGenerators (K := K) C.x zgens) F
      letI := awayRightAlgebra h
      ∃ σ : D →ₐ[L] Localization.Away h, h ≠ 0 ∧
        IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ∧
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ≫ t =
          fixedSeedMap C base f hf h ≫ pullback.snd _ f := by

  obtain ⟨h,hh⟩ := fixed_seed_dominant C base f hf j p t compat k baseT
  have onto : Function.Surjective (aeval (R := K) (tensorGenerators (K := K) C.x zgens)) := by
    rw [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval]
    exact tensor_generates C.x zgens C.full full
  obtain ⟨q,hq⟩ := onto h
  obtain ⟨F,rfl⟩ := formula_surj q
  rw [expression_aeval] at hq
  subst h
  exact ⟨F,hh⟩
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
