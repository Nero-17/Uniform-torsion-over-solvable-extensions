import CommonCertifiedFamily
import CommonJointSeed
import Q473Plus.Effect.FiniteRelations
import CommonJointOpen
import Q473Plus.Effect.StageDimension
import CommonJointMap
import AtlasTargetImmersion
import CommonJointFull
import AtlasSourceIntegral
import AtlasSourceDominance
import AtlasSourceKernel
import AtlasSourceEncode
import AtlasSourceExtend
import AtlasCertifiedParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option backward.isDefEq.respectTransparency false

theorem mainDominantParameter934 [Algebra K ℂ] {a : Ranked K} {n b c : ℕ}
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)]
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (z : Fin c → ℂ)
    (hp : allPatchRelations π g (Equiv.refl _)
      (fun i => (T i).map (specializeGraphParameter z))) (j : live g)
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π] :
    ∃ (d : ℕ) (y : Fin d → ℂ) (den : Formula K (Fin (C.m + (c+d)))),
      ∃ σ : affineEquations ((T j.val).map (specializeGraphParameter z)) →ₐ[ℂ]
        affineEquations ((sourceParamTable C.E den).map (specializeGraphParameter (Fin.append z y))),
        Function.Injective σ ∧ RingHom.ker σ.toRingHom = ⊥ ∧
        ∃ u : Spec (CommRingCat.of (affineEquations
          ((sourceParamTable C.E den).map (specializeGraphParameter (Fin.append z y))))) ⟶
          pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))),
          IsOpenImmersion u ∧
          u ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations
              ((sourceParamTable C.E den).map (specializeGraphParameter (Fin.append z y)))))) := by
  classical
  let E := fun i => (T i).map (specializeGraphParameter z)
  obtain ⟨k,op,bt⟩ := targetPatchImmersion π g E hp j
  haveI := markedPair_domain π g j (E j.val) (hp j.val)
  haveI := sourceTensorDomain C base ℂ
  haveI := sourceIntegral a n ℂ
  let A := C.R ⊗[K] ℂ
  letI alg : Algebra ℂ (FractionRing A) :=
    ((algebraMap A (FractionRing A)).comp (algebraMap ℂ A)).toAlgebra
  letI : SMul ℂ (FractionRing A) := alg.toSMul
  letI : IsScalarTower ℂ A (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := A) (A := FractionRing A) fun _ => rfl
  obtain ⟨σ,inj⟩ := sourceDominance (F := FractionRing A) C base π k bt f
  let r := fun i => C.x i ⊗ₜ[K] (1 : ℂ)
  have full := tensor_base_generates ℂ C.x C.full
  obtain ⟨h,_,lift⟩ := sourceExtend C.E r full
    (tensor_base_relations ℂ C.x C.full C.E C.rel) (T j.val) z σ inj
  obtain ⟨d,y,w,hw⟩ := sourceEncode (K := K) r full h
  let i : Fin c → Fin (c+d) := Fin.castAdd d
  let v := Fin.append z y
  have hi : v ∘ i = z := by funext l; simp [v,i,Fin.append_left]
  let den := sourceRelabel (m := C.m) (Fin.natAdd c) w
  have hd : chartExpression r (tensorFormula v den) = h := by
    have hy : v ∘ Fin.natAdd c = y := by
      funext l
      simp only [v,Function.comp_apply,Fin.append_right]
    unfold den
    rw [tensorFormula_sourceRelabel,hy]
    exact hw
  have maps := lift (c+d) i v hi den hd
  rw [specializeGraphParameter_relabel_list,hi] at maps
  obtain ⟨t,ht⟩ := maps
  refine ⟨d,y,den,t,ht,?_,?_⟩
  · ext x
    change t x = 0 ↔ x = 0
    exact ⟨fun hx => ht (hx.trans (map_zero t).symm),by rintro rfl; exact map_zero t⟩
  · rw [sourceParamTable_spec]
    letI := awayRightAlgebra h
    letI : SMul ℂ (Localization.Away h) := (awayRightAlgebra h).toSMul
    letI : IsScalarTower ℂ (C.R ⊗[K] ℂ) (Localization.Away h) :=
      IsScalarTower.of_algebraMap_eq (R := ℂ) (S := C.R ⊗[K] ℂ) (A := Localization.Away h) fun _ => rfl
    have hs := principal_relations r full _ (tensor_base_relations ℂ C.x C.full C.E C.rel)
      (tensorFormula v den) h hd (principalTuple h r)
      (fun i => by simp [principalTuple]) (by simp [principalTuple])
    exact sourceSeedOpen C base h _ _ hs.1 hs.2

#print axioms mainDominantParameter934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
