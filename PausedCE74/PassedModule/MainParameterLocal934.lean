import MainParameterGeneric934
import AtlasSection28Restrict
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

theorem mainParameterLocal934 [Algebra K ℂ] {a : Ranked K} {n b c : ℕ}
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
          ∃ x, closure ({x} : Set ↥(Spec (CommRingCat.of (affineEquations
            ((sourceParamTable C.E den).map (specializeGraphParameter (Fin.append z y))))))) = Set.univ ∧
            closure ({(Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) x} : Set ↥X) = Set.univ ∧
            ∀ (i : live g) (s : Γ(X, projectiveOpen g i)) [Nonempty (X.basicOpen s)],
              (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) x ∈ X.basicOpen s ∧
              ∀ q : live g, algebraMap Γ(X, X.basicOpen s) X.functionField
                (X.presheaf.map (homOfLE (X.basicOpen_le s)).op (allRatio g q.val i)) =
                  ratioGeneric g q i := by
  obtain ⟨d,y,den,σ,inj,k,ok,x,hx,hg⟩ := mainParameterGeneric934 C base π g T z hp j f
  refine ⟨d,y,den,σ,inj,k,ok,x,hx,hg,?_⟩
  intro i s ne
  refine ⟨?_,projectiveBasicRestrict28 g i s⟩
  by_contra h
  have sub : ({(Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) x} : Set ↥X) ⊆
      (X.basicOpen s : Set ↥X)ᶜ := Set.singleton_subset_iff.mpr h
  have hc := closure_minimal sub (X.basicOpen s).isOpen.isClosed_compl
  rw [hg] at hc
  obtain ⟨w⟩ := ne
  exact hc (Set.mem_univ w.val) w.property

#print axioms mainParameterLocal934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
