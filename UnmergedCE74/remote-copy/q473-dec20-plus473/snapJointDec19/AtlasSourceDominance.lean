import AtlasSourceCertified
import Mathlib.AlgebraicGeometry.Birational.Dominant
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
theorem sourceDominance {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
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
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap T)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) t]
    {F : Type} [Field F] [Algebra (C.R ⊗[K] ℂ) F] [IsFractionRing (C.R ⊗[K] ℂ) F]
    [Algebra ℂ F] [IsScalarTower ℂ (C.R ⊗[K] ℂ) F] :
    ∃ σ : D →ₐ[ℂ] F, Function.Injective σ := by
  obtain ⟨p,hp,eq⟩ := Scheme.RationalMap.IsOver.exists_partialMap_over (f := f)
    (sX := pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) (sY := t)
  have dom : IsDominant p.hom := p.isDominant_toRationalMap_iff.mp (eq.symm ▸ ‹f.IsDominant›)
  have ne : Nonempty p.domain := p.dense_domain.nonempty.to_subtype
  obtain ⟨h,u,hn,hd,_⟩ := fixed_seed_dominant C base
    (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))) rfl p.domain.ι p.hom t (p.over _ t) k baseT
  letI := awayRightAlgebra h
  letI : SMul ℂ (Localization.Away h) := (awayRightAlgebra h).toSMul
  letI : IsScalarTower ℂ (C.R ⊗[K] ℂ) (Localization.Away h) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := C.R ⊗[K] ℂ) (A := Localization.Away h) fun _ => rfl
  have ui := (candidate_dominant_iff k u.toRingHom).mp hd
  let g := IsScalarTower.toAlgHom ℂ (C.R ⊗[K] ℂ) F
  have gi : Function.Injective g := IsFractionRing.injective _ _
  have hu := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ gi).mpr hn)
  let j : Localization.Away h →ₐ[ℂ] F := IsLocalization.Away.liftAlgHom h (f := g) hu
  have comp (x : C.R ⊗[K] ℂ) : j (algebraMap _ _ x) = g x :=
    IsLocalization.Away.lift_eq h (g := g.toRingHom) hu x
  have ji : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj h y
    have e := congrArg j hb
    rw [map_mul,hy,zero_mul,comp] at e
    have bz : b = 0 := gi (e.symm.trans (map_zero g).symm)
    have v : IsUnit (algebraMap _ (Localization.Away h) h) := IsLocalization.Away.algebraMap_isUnit h
    apply (v.pow m).mul_right_cancel
    rw [hb,bz,map_zero,zero_mul]
  exact ⟨j.comp u,ji.comp ui⟩
#print axioms sourceDominance
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


