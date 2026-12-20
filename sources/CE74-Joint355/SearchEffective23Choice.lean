import Q473Plus.Effect.ExecuteAtlas
import Q473Plus.Effect.PatchIndexCode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (α : L) (field : Coeff) (hf : Represents field α)
    (P : Fin q → List (Formula L (Fin q)))
    (solve : Query L Empty → Bool) (dim : ℕ)
    (U : Fin q → Prop) (eq : ∀ i, i ∈ liveIndices P ↔ U i) (ne : Nonempty (Subtype U))

theorem executeAtlas_goal_independent
    {A B : (ℕ → Option RawRequest) → Prop}
    (a : atlasMeets C w hw F hF M α field hf P solve dim U eq ne A)
    (b : atlasMeets C w hw F hF M α field hf P solve dim U eq ne B) :
    executeAtlas C w hw F hF M α field hf P solve dim U eq ne A a =
    executeAtlas C w hw F hF M α field hf P solve dim U eq ne B b := by
  rfl

theorem executeAtlas_hit_independent
    {A B : (ℕ → Option RawRequest) → Prop}
    (a : atlasMeets C w hw F hF M α field hf P solve dim U eq ne A)
    (b : atlasMeets C w hw F hF M α field hf P solve dim U eq ne B) (t : ℕ) :
    (executeAtlas C w hw F hF M α field hf P solve dim U eq ne A a t).isSome =
    (executeAtlas C w hw F hF M α field hf P solve dim U eq ne B b t).isSome :=
  congrArg (fun f : ℕ → Option RawRequest => (f t).isSome)
    (executeAtlas_goal_independent C w hw F hF M α field hf P solve dim U eq ne a b)

theorem firstPatch_from_code {I : Type} {l : ℕ} (d : Fin l ≃ I) (r : I → ℕ)
    (h : Nonempty (Σ i, Fin (r i))) (hc : Nonempty (Σ j, Fin (r (d j)))) :
    (patchEquiv d r).symm (firstPatch d r h) = firstPatchCode (fun j => r (d j)) hc := by
  rw [firstPatchCode_eq d r h, Equiv.symm_apply_apply]

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
