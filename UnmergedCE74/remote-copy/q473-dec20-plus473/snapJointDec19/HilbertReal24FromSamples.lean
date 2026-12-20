import HilbertReal24FrameGlue
import HilbertReal24Natural

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

noncomputable def hilbertFramesFromSamples24
    {X E P : Scheme.{0}} (u : E ⟶ X) (U : X.OpenCover.{0})
    {L R : Type} [Field L] {n r : ℕ} (c : R → L) (orbit : Query R (Fin n ⊕ Fin n))
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (pull : ∀ {S T : Scheme.{0}}, (S ⟶ T) → (V T →ₗ[L] V S))
    (comp : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (v : V C),
      pull (f ≫ g) v = pull f (pull g v))
    (ident : ∀ {A : Scheme.{0}} (v : V A), pull (𝟙 A) v = v)
    (reader : Set ((P ⟶ E) × (P ⟶ Spec (.of L)) × ((Fin r → L) → V P)) →
      Fin n → L)
    (act : ∀ x : Spec (.of L) ⟶ X, HilbertFrameAction c orbit
      (fun b : V (pullback u x) ≃ₗ[L] (Fin r → L) =>
        reader (hilbertFrameSamples V pull _ (pullback.fst u x) (pullback.snd u x) b)))
    (frame : ∀ (i : U.I₀) (x : Spec (.of L) ⟶ U.X i),
      V (pullback (pullback.snd u (U.f i)) x) ≃ₗ[L] (Fin r → L)) :
    HilbertReal24Frames u U L R n r orbit := by
  let sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T) :=
    fun {_ _} e => {
      toLinearMap := pull e.hom
      invFun := pull e.inv
      left_inv := fun v => by
        change pull e.inv (pull e.hom v) = v
        rw [← comp, e.inv_hom_id, ident]
      right_inv := fun v => by
        change pull e.hom (pull e.inv v) = v
        rw [← comp, e.hom_inv_id, ident] }
  exact {
    c := c
    V := V
    sections := sections
    encode := fun T a s b => reader (hilbertFrameSamples V pull T a s b)
    invariant := fun e a s b =>
      hilbert_real24_natural V pull comp sections (fun _ _ => rfl) reader e a s b
    act := act
    frame := frame }

end Q473Plus.Effect.Payload
