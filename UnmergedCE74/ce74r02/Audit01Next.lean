import Audit01Join

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {n r m N : ℕ} [NeZero N] {x y : Fin n → L}

/-- Even for an additive map, respecting the marked coordinates alone
forces bijectivity and preservation of the whole pairing. -/
theorem HilbertMarkInput.markedMapAutomatic
    (d : HilbertMarkInput K x r m N) (b : HilbertMarkInput K y r m N) :
    letI := d.ag
    letI := b.ag
    ∀ f : torsionPoints N d.S →+ torsionPoints N b.S,
      (∀ i (a : torsionPoints N d.S), x ∘ d.mark i = a.val.val →
        y ∘ b.mark i = (f a).val.val) →
      Function.Bijective f ∧ ∀ a c, b.w (f a) (f c) = d.w a c := by
  letI := d.ag
  letI := b.ag
  intro f hf
  obtain ⟨t, ⟨ht, hp⟩, _⟩ := d.uniqueMarkedTransport b
  obtain ⟨e, ⟨he, _⟩, _⟩ := d.uniqueLevelFromCoordinates
  have hb : ∀ i, f (e (Pi.single i 1)) = t (e (Pi.single i 1)) := by
    intro i
    exact Subtype.ext (Subtype.ext ((hf i _ (he i)).symm.trans (ht i _ (he i))))
  have eq : f = t.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨v, rfl⟩ := e.surjective a
    exact Q473Plus.Effect.RankTables.hilbert_all_marks
      e.toAddMonoidHom (t.toAddMonoidHom.comp e.toAddMonoidHom) f hb v
  rw [eq]
  exact ⟨t.bijective, hp⟩

end Q473Plus.Effect.Payload
