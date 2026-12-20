import HilbertMarkedDecode
import HilbertAllMarks

namespace Q473Plus.Effect.Payload
open Atlas.Query RankTables

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {n r m N : ℕ} [NeZero N] {x : Fin n → L}

theorem HilbertMarkInput.uniqueBasis (d : HilbertMarkInput K x r m N) :
    letI := d.ag
    ∃! e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N d.S,
      (∀ i, x ∘ d.mark i = (e (Pi.single i 1)).val.val) ∧
      ∀ u v, d.w (e u) (e v) = ∑ i, u i * (∑ j, v j * symplecticEntry N i j) := by
  letI := d.ag
  obtain ⟨_, e, he, _, hw⟩ := d.full
  refine ⟨e, ⟨he, hw⟩, ?_⟩
  rintro f ⟨hf, _⟩
  have h : ∀ i : Fin (m+m), f (Pi.single i 1) = e (Pi.single i 1) := by
    intro i
    exact Subtype.ext (Subtype.ext ((hf i).symm.trans (he i)))
  apply AddEquiv.ext
  exact hilbert_all_marks f.toAddMonoidHom e.toAddMonoidHom (AddMonoidHom.id _) h

#print axioms HilbertMarkInput.uniqueBasis
end Q473Plus.Effect.Payload
