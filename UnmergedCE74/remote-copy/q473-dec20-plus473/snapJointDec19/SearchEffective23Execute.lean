import SearchEffective23Choice
import SearchEffective23Join
import SearchBoundAtlasSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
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
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (canon : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
      [Smooth π] [IsProper π], ∃ D, fixedCanonical π D)
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (applySolver : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
      [Smooth π] [IsProper π] {q : ℕ} (g : X ⟶ projective (Fin q))
      [IsClosedImmersion (prod.lift π g)], ∀ D, fixedCanonical π D → prescribedEmpty (n := q) π D g solver)

variable {q : ℕ} (P : Fin q → List (Formula L (Fin q))) (code dim : ℕ)
    (accept : equationAtlasCheck solve P code = true)
    (verified : dimensionAtlasCheck solve ref correct P code accept dim = true)

theorem scanCheckedAtlasDisc_execute23 (v : ℕ) :
    (scanCheckedAtlasDisc C base w hw F hF basis M table α field hf solver ext solve large
      correct ref refs canon empty applySolver P code dim accept verified v).isSome =
    (executeAtlas C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P)
      (fun _ => Iff.rfl) (checkedLive solve P code accept ref correct) _
      (atlasSafeDisc C base w hw F hF basis M table α field hf solver ext solve large
        correct ref refs canon empty applySolver P code dim accept verified) v).isSome := rfl

theorem scanCheckedAtlasDisc_goal23 {A : (ℕ → Option RawRequest) → Prop}
    (witness : atlasMeets C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P)
      (fun _ => Iff.rfl) (checkedLive solve P code accept ref correct) A) (v : ℕ) :
    (scanCheckedAtlasDisc C base w hw F hF basis M table α field hf solver ext solve large
      correct ref refs canon empty applySolver P code dim accept verified v).isSome =
    (executeAtlas C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P)
      (fun _ => Iff.rfl) (checkedLive solve P code accept ref correct) A witness v).isSome := by
  rw [scanCheckedAtlasDisc_execute23]
  exact executeAtlas_hit_independent C w hw F hF M α field hf P solve dim
    (fun i => i ∈ liveIndices P) (fun _ => Iff.rfl) (checkedLive solve P code accept ref correct)
    (atlasSafeDisc C base w hw F hF basis M table α field hf solver ext solve large
      correct ref refs canon empty applySolver P code dim accept verified) witness v

#print axioms scanCheckedAtlasDisc_execute23
#print axioms scanCheckedAtlasDisc_goal23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
