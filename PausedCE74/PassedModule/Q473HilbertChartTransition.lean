import HilbertReal24Mark

namespace Q473Plus.Effect.Payload
open Atlas.Query RankTables

theorem HilbertMarkInput.chart_transition
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {n r m N : ℕ} [NeZero N] {x y : Fin n → L}
    (d : HilbertMarkInput K x r m N) (t : HilbertMarkInput K y r m N) :
    letI := d.ag
    letI := t.ag
    ∃! f : torsionPoints N d.S ≃+ torsionPoints N t.S,
      ∀ i (a : torsionPoints N d.S), x ∘ d.mark i = a.val.val →
        y ∘ t.mark i = (f a).val.val := by
  letI := d.ag
  letI := t.ag
  obtain ⟨_, E, hE, _, _⟩ := d.full
  obtain ⟨_, F, hF, _, _⟩ := t.full
  refine ⟨E.symm.trans F, ?_, ?_⟩
  · intro i a ha
    have eq : a = E (Pi.single i 1) := Subtype.ext (Subtype.ext (ha.symm.trans (hE i)))
    rw [eq]
    simpa using hF i
  · intro g hg
    have eq : ∀ i : Fin (m+m), g (E (Pi.single i 1)) = F (Pi.single i 1) := by
      intro i
      exact Subtype.ext (Subtype.ext ((hg i _ (hE i)).symm.trans (hF i)))
    have allEq : ∀ v, g (E v) = F v :=
      hilbert_all_marks E.toAddMonoidHom F.toAddMonoidHom g.toAddMonoidHom eq
    apply AddEquiv.ext
    intro a
    obtain ⟨v, rfl⟩ := E.surjective a
    simpa using allEq v

#print axioms HilbertMarkInput.chart_transition
end Q473Plus.Effect.Payload
