import CommonSourceJoin
import Q473Plus.Effect.SeedReduced
open scoped TensorProduct
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem powerMap_source_reduced [CharZero K]
    {L Ω : Type} [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K L] [FiniteDimensional K L] [IsScalarTower K L Ω]
    {c m b : ℕ} (model : Query K (Fin c)) (z : Fin c → L)
    (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
    (α : L) (field : Coeff) (rep : Payload.Represents field α) (ref : SimmonsTowsner Ω)
    (ticket : ℕ) (pass : equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin (m+1) ⊕ Fin c))) (G : Fin b → Formula K (Fin (m+1) ⊕ Fin c))
    (accept : fieldDecision decideAtlas α field rep (closeParams z (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G))) = true)
    (same : H i = E.map (specializeGraphParameter z)) (hi : i ∈ liveIndices H)

    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hy : Algebra.adjoin K (Set.range z) = ⊤)
    (P : List (Formula K (Fin m))) (Q : List (Formula K (Fin c)))
    (hp : relations x P) (hq : relations z Q) (f : Formula K (Fin (m+c)))
    (source : F = sourceParamTable P f)
    (empty : emptyLogReference (equationBase H))
    {dim : ℕ} (hd : 0 < dim) (dimension : topologicalKrullDim (equationTarget H) = dim)
    (general : ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧ ratioDimension (equationBase H) D = dim) :
    AtlasPowerMap a := by
  have red : IsReduced (affineEquations (F.map (specializeGraphParameter z))) := by
    rw [source,sourceParamTable_spec]
    let h := chartExpression (tensorGenerators (K:=K) x z) f
    letI := awayRightAlgebra h
    have hs := dual_principal x z hx hy P Q hp hq f h rfl
    obtain ⟨e⟩ := sourceEquationIso (refineEquations (baseEquations L P) (tensorFormula z f))
      (principalTuple h (fun i => x i ⊗ₜ[K] (1:L))) hs.2.2.1 hs.2.2.2.1
    have hr := (seed_tensor_reduced (L := L) C).2 h
    exact isReduced_of_injective e e.injective
  exact powerMap_source_decided model z H i α field rep ref ticket pass E w F G
    accept same hi C base x hx hy P Q hp hq f source empty hd dimension general
#print axioms powerMap_source_reduced
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
