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

theorem mainParameterGeneric934 [Algebra K ℂ] {a : Ranked K} {n b c : ℕ}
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
            closure ({(Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) x} : Set ↥X) = Set.univ := by
  classical
  obtain ⟨d,y,den,σ,inj,_,u,op,_⟩ := mainDominantParameter934 C base π g T z hp j f
  let E := fun i => (T i).map (specializeGraphParameter z)
  obtain ⟨k,ok,bt⟩ := targetPatchImmersion π g E hp j
  haveI := markedPair_domain π g j (E j.val) (hp j.val)
  let R := affineEquations ((sourceParamTable C.E den).map (specializeGraphParameter (Fin.append z y)))
  let S := Spec (CommRingCat.of R)
  let q : S ⟶ X := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k
  have dom : IsDominant q := (candidate_dominant_iff k σ.toRingHom).mpr inj
  rw [isDominant_iff,DenseRange] at dom
  haveI : Nonempty ↥S := by
    obtain ⟨_,x,rfl⟩ := dom.nonempty
    exact ⟨x⟩
  haveI := sourceIntegral a n ℂ
  haveI : IsIntegral S := isIntegral_of_isOpenImmersion u
  have h : IsIrreducible (Set.univ : Set ↥S) := IrreducibleSpace.isIrreducible_univ _
  let x := h.genericPoint
  have hx : closure ({x} : Set ↥S) = Set.univ := h.closure_genericPoint isClosed_univ
  refine ⟨d,y,den,σ,inj,k,ok,x,hx,?_⟩
  change closure ({q x} : Set ↥X) = Set.univ
  apply Set.eq_univ_of_forall
  intro z
  refine closure_minimal ?_ isClosed_closure (dom z)
  rintro _ ⟨w,rfl⟩
  have sub : ({x} : Set ↥S) ⊆ q ⁻¹' closure ({q x} : Set ↥X) :=
    Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton (q x)))
  exact closure_minimal sub (isClosed_closure.preimage q.continuous) (by rw [hx]; trivial : w ∈ closure ({x} : Set ↥S))

#print axioms mainParameterGeneric934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
