import HilbertReal24ClassOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}

/-- A decoded marked object need only furnish one presentation in the
requested orbit. Reflection supplies the exact frame of the input code. -/
noncomputable def hilbertReal24FromOrbit
    (D : HilbertReal24Frames u U F R n r orbit) (f : ∀ i, U.X i ⟶ Y)
    (valid : Query R (Fin n))
    (point : {z : Fin n → F // Query.holds D.c valid z} → (Spec (.of F) ⟶ Y))
    (V : (Spec (.of F) ⟶ Y) → Type)
    [∀ y, AddCommGroup (V y)] [∀ y, Module F (V y)]
    (embed : ∀ y, (V y ≃ₗ[F] (Fin r → F)) → Fin n → F)
    (act : ∀ y, HilbertFrameAction D.c orbit (embed y))
    (seed : ∀ z, ∃ a, Query.holds D.c orbit (Sum.elim (embed (point z) a) z.val))
    (recover : ∀ y a, ∃ h : Query.holds D.c valid (embed y a),
      point ⟨embed y a, h⟩ = y)
    (legal : ∀ i x, Query.holds D.c valid (D.read i x))
    (localClass : ∀ i x, point ⟨D.read i x, legal i x⟩ = x ≫ f i) :
    HilbertReal24ClassOrbit D f valid := by
  have exactFrame : ∀ z, ∃ b, embed (point z) b = z.val := by
    intro z
    obtain ⟨a,ha⟩ := seed z
    obtain ⟨b,hb⟩ := (act (point z)).reflect a z.val ha
    exact ⟨a.trans b,hb⟩
  refine {
    point := point
    V := V
    embed := embed
    act := act
    frame := fun z => (exactFrame z).choose
    roundtrip := fun z => (exactFrame z).choose_spec
    forget := ?_
    legal := legal
    localClass := localClass }
  intro y y' a b h
  obtain ⟨ha,ea⟩ := recover y a
  obtain ⟨hb,eb⟩ := recover y' b
  exact ea.symm.trans ((congrArg point (Subtype.ext h)).trans eb)

end Q473Plus.Effect.Payload
