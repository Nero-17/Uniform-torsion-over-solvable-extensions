import CommonCertifiedFamily
import Q473Plus.Effect.BuildSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem samplesBuiltCertified134 [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)

    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    [IsIntegral (a.family.powers.W n)]
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    [IrreducibleSpace a.family.B]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (Dbound : ℕ → ℕ)
    (bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < Dbound i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred)
    [Smooth a.family.π]
    (maps : ∀ C : SeedAtlas a n,
      C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)) →
      ∃ f : Formula K (Fin (C.m+c)),
      ∃ σ : affineEquations ((T j).map (specializeGraphParameter z)) →ₐ[ℂ]
        affineEquations ((sourceParamTable C.E f).map (specializeGraphParameter z)),
        Function.Injective σ)
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id (.both model (.both (liveJacobianParam T G B D) (projectiveParam T j)))
        (fun i => (y i : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    CertifiedPowerInput a := by
  obtain ⟨C,base⟩ := buildSeedAtlas a n hr hd dim Dbound bound irr fib
  obtain ⟨f,σ,inj⟩ := maps C base
  exact .chart n c b C.m model z ok T j G B D smoothOK projectiveOK
    C.E f σ inj C base C.x C.full C.rel realize

#print axioms samplesBuiltCertified134
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
