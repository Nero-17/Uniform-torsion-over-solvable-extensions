import Q473Plus.Effect.PieceTransport
import Q473Plus.Effect.MonomialTerminal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Module
variable {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}
    {F G : GeometricFamily K} {p : Strata (Smaller (measure P) a)}

theorem handles.labelCover (valid : handles a G p) (d : ℕ)
    (labels : ∀ b, F.valid b → ∃ (ι : Type) (_ : Finite ι) (label : F.points b → ι),
      Nat.card ι ≤ d ∧ ∀ i, (∃ x, label x = i) → ∃ t, G.valid t ∧
        Nonempty ({x // label x = i} ↪ G.points t)) : handles a F (.cover d p) := by
  classical
  rintro k ⟨b,hb,⟨s⟩⟩
  obtain ⟨ι,fin,label,bd,lift⟩ := labels b hb
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at bd
  let group := fun i => Finset.univ.filter (fun j => label (s j) = i)
  refine Represents.cover_injected ((Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb bd))
    (fun i => (group i).card) ?_ ?_ (fun _ => Or.inl rfl)
  · intro i
    apply valid.padded
    by_cases empty : (group i).card = 0
    · exact Or.inl empty
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨t,ht,⟨e⟩⟩ := lift i ⟨s j,(Finset.mem_filter.mp hj).2⟩
    refine Or.inr (G.sample ht (group i)
      (fun x => e ⟨s x.val,(Finset.mem_filter.mp x.property).2⟩) ?_)
    intro x y he
    exact Subtype.ext (s.injective (congrArg Subtype.val (e.injective he)))
  · simpa [group] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ) (f := fun j => label (s j))
      (fun _ _ => Finset.mem_univ _)).le
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
