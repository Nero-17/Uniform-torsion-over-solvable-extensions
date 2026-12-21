import MainDominantParameter934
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

theorem mainParameterClosure934 [Algebra K ℂ] {a : Ranked K} {n b c : ℕ}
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
        Function.Injective σ ∧
        ∃ k : Spec (CommRingCat.of (affineEquations ((T j.val).map (specializeGraphParameter z)))) ⟶ X,
          IsOpenImmersion k ∧
          k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (affineEquations ((T j.val).map (specializeGraphParameter z))))) ∧
          IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ∧
          closure (Set.range (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k)) = Set.univ ∧
          ∀ W : X.Opens, (W : Set X).Nonempty →
            ∃ x, (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) x ∈ W := by
  classical
  obtain ⟨d,y,den,σ,inj,_,_⟩ := mainDominantParameter934 C base π g T z hp j f
  let E := fun i => (T i).map (specializeGraphParameter z)
  obtain ⟨k,op,bt⟩ := targetPatchImmersion π g E hp j
  haveI := markedPair_domain π g j (E j.val) (hp j.val)
  have dom := (candidate_dominant_iff k σ.toRingHom).mpr inj
  refine ⟨d,y,den,σ,inj,k,op,bt,dom,?_,?_⟩
  · rw [isDominant_iff,DenseRange,dense_iff_closure_eq] at dom
    exact dom
  · intro W ne
    rw [isDominant_iff,DenseRange] at dom
    obtain ⟨x,hx⟩ := ne
    obtain ⟨_,hw,y,rfl⟩ := (mem_closure_iff.mp (dom x)) _ W.isOpen hx
    exact ⟨y,hw⟩

#print axioms mainParameterClosure934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
