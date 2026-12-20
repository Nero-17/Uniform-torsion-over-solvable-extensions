import HilbertMarkedDecode
import HilbertAllMarks

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {n r m N : ℕ} [NeZero N] {x : Fin n → L}

/-- The coordinates in an accepted record determine a unique full level
structure, including the pairing on arbitrary vectors. -/
theorem HilbertMarkInput.uniqueLevelFromCoordinates (d : HilbertMarkInput K x r m N) :
    letI := d.ag
    ∃! e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N d.S,
      (∀ i, x ∘ d.mark i = (e (Pi.single i 1)).val.val) ∧
      ∀ u v, d.w (e u) (e v) = ∑ i, u i * (∑ j, v j * symplecticEntry N i j) := by
  letI := d.ag
  obtain ⟨_, e, he, _, hpair⟩ := d.full
  refine ⟨e, ⟨he, hpair⟩, ?_⟩
  intro f hf
  have hb : ∀ i, f (Pi.single i 1) = e (Pi.single i 1) := by
    intro i
    exact Subtype.ext (Subtype.ext ((hf.1 i).symm.trans (he i)))
  apply AddEquiv.ext
  intro v
  exact Q473Plus.Effect.RankTables.hilbert_all_marks
    f.toAddMonoidHom e.toAddMonoidHom (AddMonoidHom.id _) hb v

end Q473Plus.Effect.Payload
