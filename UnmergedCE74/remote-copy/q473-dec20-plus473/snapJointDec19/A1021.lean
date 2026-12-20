import SearchEffective23Eliminate
import SearchEffective23ExecuteAccept

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory AlgebraicGeometry Atlas Cardinal
open Q473Plus.Effect.FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4500

theorem executeAtlas_elimination_iff
    {L : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
    {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (α : L) (field : Coeff) (hf : Represents field α)
    (P : Fin q → List (Formula L (Fin q))) (dim : ℕ)
    (U : Fin q → Prop) (eq : ∀ i, i ∈ liveIndices P ↔ U i)
    (ne : Nonempty (Subtype U)) (Goal : (ℕ → Option RawRequest) → Prop)
    (solve : Query L Empty → Bool)
    (correct : ∀ u, solve u = true ↔ Query.holds (Ω := AlgebraicClosure L)
      (id : L → L) u Empty.elim)
    (good : atlasMeets C w hw F hF M α field hf P solve dim U eq ne Goal)
    (v : ℕ) :
    (∃ b, executeAtlas C w hw F hF M α field hf P solve dim U eq ne Goal good v = some b) ↔
    ∃ checked : atlasMeets C w hw F hF M α field hf P
        (fieldDecision decideAtlas α field hf) dim U eq ne Goal,
      executeAccept23 C w hw F hF M α field hf P
        (fieldDecision decideAtlas α field hf) dim U eq ne Goal checked v = true := by
  have same : solve = fieldDecision decideAtlas α field hf := by
    funext u
    exact Bool.eq_iff_iff.mpr ((correct u).trans
      (fieldDecision_correct (Ω := AlgebraicClosure L) decideAtlas α field hf
        decideAtlas_correct u).symm)
  subst solve
  rw [← Option.isSome_iff_exists]
  rw [executeAtlas_accept23]
  exact ⟨fun h => ⟨good, h⟩, fun ⟨_, h⟩ => h⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
