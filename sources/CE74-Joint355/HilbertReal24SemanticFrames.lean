import HilbertReal24Semantic
import HilbertReal24FrameGlue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {E Y : Scheme.{0}} {L R : Type} [Field L] {n r : ℕ}

noncomputable def semanticFrames24 (u : E ⟶ Y) (z : Y ⟶ E) (hz : z ≫ u = 𝟙 Y)
    (U : Y.OpenCover.{0}) (c : R → L) (orbit : Query R (Fin n ⊕ Fin n))
    (code : (Spec (.of L) ⟶ Y) → ((Fin r → L) ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (act : ∀ y, HilbertFrameAction c orbit (code y))
    (frame : ∀ (i : U.I₀), (Spec (.of L) ⟶ U.X i) → ((Fin r → L) ≃ₗ[L] (Fin r → L))) :
    HilbertReal24Frames u U L R n r orbit := by
  refine {
    c := c
    V := fun _ => Fin r → L
    sections := fun _ => LinearEquiv.refl L _
    encode := readSemantic24 u code
    invariant := ?_
    act := ?_
    frame := frame }
  · intro T T' e a s b
    simpa using readSemantic24_iso u code e a s b
  · intro y
    rw [readSemantic24_fibre u code y z hz]
    exact act y

theorem readSemantic24_local (u : E ⟶ Y) (z : Y ⟶ E) (hz : z ≫ u = 𝟙 Y)
    (code : (Spec (.of L) ⟶ Y) → ((Fin r → L) ≃ₗ[L] (Fin r → L)) → Fin n → L)
    {T : Scheme.{0}} (g : T ⟶ Y) (x : Spec (.of L) ⟶ T)
    (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    readSemantic24 u code _ (pullback.fst (pullback.snd u g) x ≫ pullback.fst u g)
      (pullback.snd (pullback.snd u g) x) b = code (x ≫ g) b := by
  obtain ⟨e,h₁,h₂⟩ := FineHilbertRepresentation.universalPull u g x _ rfl
  rw [← h₁, ← h₂, ← readSemantic24_iso u code e, readSemantic24_fibre u code _ z hz]

end Q473Plus.Effect.Payload
