import AtlasSeed23Edge
import AtlasSeed24PrefixOpen
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query Payload.GeometricFamily.Ranked
variable {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (w : ℕ → ℕ) (slots : ∀ j, PrefixSlots β ι j ≃ Fin (w j))
    (chart : ∀ j, Query K (Fin (w j)))
    {W : ℕ → Type*} {G : ℕ → Type*} (forget : ∀ j, G (j+1) → G j)
    (underlying : ∀ j, G j → W j)
    (coord : ∀ j, G j → Fin (w j) → Ω)

theorem seed24Prior {n : ℕ} (top : Query K (Fin (w n)))
    (image : ∀ j x, holds id (chart j) x ↔ ∃ t, coord j t = x)
    (base : ∀ j u b, coord j (forget j u) (slots j (.inl b)) =
      coord (j+1) u (slots (j+1) (.inl b)))
    (tail : ∀ j u (k : Fin j) r, coord j (forget j u) (slots j (.inr (k,r))) =
      coord (j+1) u (slots (j+1) (.inr (k.succ,r)))) :
    ∀ j < n, ∀ x : PrefixSlots β ι j → Ω,
      holds id (seed23Prefix w slots chart (seed23Edge w slots) top j) x →
      holds id (chart j) (x ∘ (slots j).symm) ∧
        ∃ t, ∃ v, coord j v = x ∘ (slots j).symm ∧ underlying j v = t := by
  intro j hj x hx
  let start := seed23Start w top
  have pq : projectedQuery w chart (seed23Edge w slots) start n (0,()) j =
      stepImage (chart (j+1)) (seed23Edge w slots j)
        (projectedQuery w chart (seed23Edge w slots) start n (0,()) (j+1)) := by
    unfold projectedQuery
    rw [projectedCodes_step nextCode n (0,()) j hj]
    rfl
  rw [seed23Prefix,holds_rename] at hx
  change holds id (projectedQuery w chart (seed23Edge w slots) start n (0,()) j)
    (x ∘ (slots j).symm) at hx
  rw [pq,stepImage_spec] at hx
  obtain ⟨y,he,hy,_⟩ := hx
  obtain ⟨u,rfl⟩ := (image _ _).mp hy
  have eq : coord j (forget j u) = x ∘ (slots j).symm := by
    rw [(seed23Edge_spec w slots j _ _).mp he]
    funext i
    obtain ⟨v,rfl⟩ := (slots j).surjective i
    simp only [Function.comp_apply,seed23Forget,Equiv.symm_apply_apply]
    rcases v with b | ⟨k,r⟩
    · exact base j u b
    · exact tail j u k r
  exact ⟨(image j _).mpr ⟨_,eq⟩,_,forget j u,eq,rfl⟩

#print axioms seed24Prior
end Q473Plus.Effect.FiniteProof.Project19
