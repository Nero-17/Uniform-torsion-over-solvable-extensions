import Q473Plus.Effect.StdComponentDegree
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
variable (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Type)
    [∀ P, TopologicalSpace (X P)]

def ComponentPolynomials : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
    ∃ (_ : Fintype (ConnectedComponents (X P))) (_ : AddCommGroup (ConnectedComponents (X P)))
      (p : groupCone P →+ ConnectedComponents (X P))
      (H : ConnectedComponents (X P) → Polynomial ℚ) (degree : ConnectedComponents (X P) → ℕ),
      Function.Surjective p ∧ (∀ i, 0 < degree i) ∧
      (∑ i, H i = Polynomial.C (embeddingRank m : ℚ) * Polynomial.X^(4*m)) ∧
      (∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) ∧
      (ConnectedSpace (X P) → ∀ n : ℕ, 0 < n → Function.Surjective fun a : groupCone P => n • a)

theorem components_from_polynomials (h : S.ComponentPolynomials c M X) :
    S.HasComponents c (componentBound m) M X := by
  intro P Q good closed inst law
  obtain ⟨fin,grp,p,H,deg,onto,pos,total,lead,divisible⟩ := h P Q good closed law
  letI := fin
  letI := grp
  exact ⟨ComponentData.ofHilbert m p onto H deg pos total lead divisible⟩
end Q473Plus.Effect.RankTables.StandardChart
