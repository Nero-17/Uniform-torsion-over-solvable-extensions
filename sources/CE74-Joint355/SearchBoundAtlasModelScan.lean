import Q473Plus.Effect.AtlasModelScan
import SearchThresholdActual
import SearchBoundNumberedAtlasScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
  {q : ℕ} {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin q))
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000 in
set_option synthInstance.maxSize 4500 in
theorem atlas_model_scanDisc {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω]
    {a₀ : Ranked K} {n m z : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : z = Module.finrank ℚ L)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : (NumberField.discr L).natAbs ≤ traceDiscriminant M)
    (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
    (P : Fin q → List (Formula L (Fin q))) (all : allPatchRelations π g (Equiv.refl _) P)
    [Smooth π] [IsProper π] (refs : SchemeCitations)
    (applySolver : ∀ D, fixedCanonical π D → prescribedEmpty (n := q) π D g solver)
    (D : X.Modules) (can : fixedCanonical π D) (empty : emptyLogReference π)
    {dim : ℕ} (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    letI := baseField π
    ∀ ne : Nonempty {i // i ∈ liveIndices P},
    atlasMeets C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P)
      (fun _ => Iff.rfl) ne (fun generate =>
        (∀ v req, generate v = some req → planValid C Ω solver req) ∧
        (ratioDimension π D = dim → ∀ (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (_ : e = Spec.map (CommRingCat.ofHom (algebraMap K L)))
          [IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e)]
          {Y : Scheme.{0}} [Nonempty Y]
          (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) [IsOpenImmersion j]
          (p : Y ⟶ X) [IsDominant p], p ≫ π = j ≫ pullback.snd _ e →
          ∃ v req, generate v = some req)) := by
  let _ := baseField π
  intro ne
  apply atlasMeets_erase C w hw F hF M α field hf P solve dim
    (fun i => Nonempty (g ⁻¹ᵁ coordOpen i)) (liveIndices_spec π g (Equiv.refl _) P all)
    (has_live g)
  exact numbered_atlas_scanDisc π g C base w hw F hF basis M table (Equiv.refl _) α field hf solver ext
    P all refs applySolver D can empty dimension hd solve large correct
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
