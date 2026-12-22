import Q473Plus.Effect.GroupOnComponents
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
variable (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Type)
    [∀ P, TopologicalSpace (X P)]

def GeometricComponents : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
    ∃ (_ : Fintype (ConnectedComponents (X P))) 
      (point : groupCone P → X P)
      (H : ConnectedComponents (X P) → Polynomial ℚ) (degree : ConnectedComponents (X P) → ℕ),
      (∀ a, ∃ t : X P ≃ₜ X P, ∀ b, t (point b) = point (a+b)) ∧
      (Function.Surjective fun a => ConnectedComponents.mk (point a)) ∧ (∀ i, 0 < degree i) ∧
      (∑ i, H i = Polynomial.C (embeddingRank m : ℚ) * Polynomial.X^(4*m)) ∧
      (∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) ∧
      (ConnectedSpace (X P) → ∀ n : ℕ, 0 < n → Function.Surjective fun a : groupCone P => n • a)


theorem geometric_components (h : S.GeometricComponents c M X) :
    S.ComponentPolynomials c M X := by
  intro P Q good closed inst law
  obtain ⟨fin,point,H,degree,translations,onto,pos,total,lead,divisible⟩ := h P Q good closed law
  obtain ⟨grp,p,surj,_⟩ := group_on_components point onto translations
  exact ⟨fin,grp,p,H,degree,surj,pos,total,lead,divisible⟩
end Q473Plus.Effect.RankTables.StandardChart
