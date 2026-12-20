import HilbertReal24FrameGlue
import HilbertBasis

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {X E : Scheme.{0}} (u : E ⟶ X) (U : X.OpenCover.{0})
    {L : Type} [Field L] {r : ℕ}
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    [finite : ∀ (i : U.I₀) (x : Spec (.of L) ⟶ U.X i),
      FiniteDimensional L (V (pullback (pullback.snd u (U.f i)) x))]
    (rank : ∀ (i : U.I₀) (x : Spec (.of L) ⟶ U.X i),
      Module.finrank L (V (pullback (pullback.snd u (U.f i)) x)) = r)

include finite rank in
theorem hilbertReal24LocalFrameExists (i : U.I₀) (x : Spec (.of L) ⟶ U.X i) :
    Nonempty (V (pullback (pullback.snd u (U.f i)) x) ≃ₗ[L] (Fin r → L)) := by
  exact hilbertFrames (L := L)
    (fun y : Spec (.of L) ⟶ U.X i => V (pullback (pullback.snd u (U.f i)) y))
    (rank i) x

noncomputable def hilbertReal24LocalFrames {R : Type} {n : ℕ}
    (orbit : Query R (Fin n ⊕ Fin n)) (c : R → L)
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
      (V T ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (a : T' ⟶ E)
      (s : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] (Fin r → L)),
      encode T' a s ((sections e).trans b) = encode T (e.hom ≫ a) (e.hom ≫ s) b)
    (act : ∀ x : Spec (.of L) ⟶ X,
      HilbertFrameAction c orbit (encode _ (pullback.fst u x) (pullback.snd u x))) :
    HilbertReal24Frames u U L R n r orbit where
  c := c
  V := V
  sections := sections
  encode := encode
  invariant := invariant
  act := act
  frame i x := Classical.choice (hilbertReal24LocalFrameExists u U V rank i x)

end Q473Plus.Effect.Payload
