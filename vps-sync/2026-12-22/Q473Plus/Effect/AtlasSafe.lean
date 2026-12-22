import Q473Plus.Effect.AtlasModelScan
import Q473Plus.Effect.RunValidPlan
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
    (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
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
    {q : ℕ} (P : Fin q → List (Formula L (Fin q))) (code dim : ℕ)
    (accept : equationAtlasCheck solve P code = true)
    (positive : dimensionAtlasCheck solve ref correct P code accept dim = true)

theorem checkedLive (h : equationAtlasCheck solve P code = true)
    (r : Atlas.Query.SimmonsTowsner Ω)
    (hc : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    Nonempty {i // i ∈ liveIndices P} := by
  obtain ⟨i,hi⟩ := ((equation_atlas_check_iff solve r hc P).mp ⟨code,h⟩).1.1
  exact ⟨⟨i,hi⟩⟩

include base table large ext refs canon empty applySolver positive in
theorem atlasSafe :
    atlasMeets C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P) (fun _ => Iff.rfl)
      (checkedLive solve P code accept ref correct)
      (fun generate => ∀ v req, generate v = some req → planValid C Ω solver req) := by
  obtain ⟨integ,sm,pr,cl,all⟩ := equation_atlas_checked solve ref correct P code accept
  obtain ⟨hd,dimension⟩ := (dimensionAtlasCheck_iff solve ref correct P code accept dim).mp positive
  obtain ⟨D,can⟩ := canon (equationBase P)
  obtain ⟨ok,hJ,hit,safe,_⟩ := atlas_model_scan (equationBase P) (equationCoordinates P)
    C base w hw F hF basis M table α field hf solver ext P all refs
    (applySolver _ _) D can (empty _) dimension hd solve large correct
    (checkedLive solve P code accept ref correct)
  exact ⟨ok,hJ,hit,safe⟩

def scanCheckedAtlas (verified : dimensionAtlasCheck solve ref correct P code accept dim = true) : ℕ → Option RawRequest :=
  executeAtlas C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P) (fun _ => Iff.rfl)
    (checkedLive solve P code accept ref correct) _
    (atlasSafe C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver P code dim accept verified)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
