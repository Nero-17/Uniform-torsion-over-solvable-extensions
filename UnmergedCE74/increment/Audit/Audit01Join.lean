import Audit01

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {n r m N : ℕ} [NeZero N] {x y : Fin n → L}

/-- Two accepted records determine the unique transport of marked torsion.
The pairing is preserved on all points, including non-basis points. -/
theorem HilbertMarkInput.uniqueMarkedTransport
    (d : HilbertMarkInput K x r m N) (b : HilbertMarkInput K y r m N) :
    letI := d.ag
    letI := b.ag
    ∃! f : torsionPoints N d.S ≃+ torsionPoints N b.S,
      (∀ i (a : torsionPoints N d.S), x ∘ d.mark i = a.val.val →
        y ∘ b.mark i = (f a).val.val) ∧
      ∀ a c, b.w (f a) (f c) = d.w a c := by
  letI := d.ag
  letI := b.ag
  obtain ⟨e, ⟨he, pe⟩, _⟩ := d.uniqueLevelFromCoordinates
  obtain ⟨g, ⟨hg, pg⟩, ug⟩ := b.uniqueLevelFromCoordinates
  refine ⟨e.symm.trans g, ⟨?_, ?_⟩, ?_⟩
  · intro i a ha
    have h : a = e (Pi.single i 1) :=
      Subtype.ext (Subtype.ext (ha.symm.trans (he i)))
    rw [h]
    simpa only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using hg i
  · intro a c
    change b.w (g (e.symm a)) (g (e.symm c)) = d.w a c
    rw [pg, ← pe, e.apply_symm_apply, e.apply_symm_apply]
  · intro f hf
    have h : e.trans f = g := by
      apply ug
      exact ⟨fun i => hf.1 i _ (he i),
        fun u v => (hf.2 (e u) (e v)).trans (pe u v)⟩
    apply AddEquiv.ext
    intro a
    change f a = g (e.symm a)
    rw [← h, AddEquiv.trans_apply, e.apply_symm_apply]

end Q473Plus.Effect.Payload
