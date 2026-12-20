import HilbertUniversalPull
import HilbertBasis

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {X E : Scheme.{0}} (u : E ⟶ X) (U : X.OpenCover.{0})
    {L : Type} [Field L] {r : ℕ}
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (finite : ∀ y : Spec (.of L) ⟶ X, FiniteDimensional L (V (pullback u y)))
    (rank : ∀ y : Spec (.of L) ⟶ X, Module.finrank L (V (pullback u y)) = r)

include sections finite rank in
theorem hilbertReal24FibreRank (i : U.I₀) (x : Spec (.of L) ⟶ U.X i) :
    FiniteDimensional L (V (pullback (pullback.snd u (U.f i)) x)) ∧
    Module.finrank L (V (pullback (pullback.snd u (U.f i)) x)) = r := by
  obtain ⟨e, _, _⟩ := FineHilbertRepresentation.universalPull u (U.f i) x (x ≫ U.f i) rfl
  letI := finite (x ≫ U.f i)
  exact ⟨Module.Finite.of_surjective (sections e).toLinearMap (sections e).surjective,
    (sections e).finrank_eq.symm.trans (rank (x ≫ U.f i))⟩

noncomputable def hilbertReal24FibreFrame (i : U.I₀) (x : Spec (.of L) ⟶ U.X i) :
    V (pullback (pullback.snd u (U.f i)) x) ≃ₗ[L] (Fin r → L) := by
  letI : ∀ y : Spec (.of L) ⟶ U.X i,
      FiniteDimensional L (V (pullback (pullback.snd u (U.f i)) y)) :=
    fun y => (hilbertReal24FibreRank u U V sections finite rank i y).1
  exact Classical.choice (hilbertFrames (L := L)
    (fun y : Spec (.of L) ⟶ U.X i => V (pullback (pullback.snd u (U.f i)) y))
    (fun y => (hilbertReal24FibreRank u U V sections finite rank i y).2) x)

end Q473Plus.Effect.Payload
