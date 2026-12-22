import Q473Plus.Effect.DenseComponents
import Q473Plus.Effect.GeometricComponents
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
variable (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Type)
    [∀ P, TopologicalSpace (X P)]

def DenseGeometry : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
    ∃ (_ : LocallyConnectedSpace (X P)) (_ : Fintype (ConnectedComponents (X P))) 
      (point : groupCone P → X P)
      (H : ConnectedComponents (X P) → Polynomial ℚ) (degree : ConnectedComponents (X P) → ℕ),
      (∀ a, ∃ t : X P ≃ₜ X P, ∀ b, t (point b) = point (a+b)) ∧
      DenseRange point ∧ (∀ i, 0 < degree i) ∧
      (∑ i, H i = Polynomial.C (embeddingRank m : ℚ) * Polynomial.X^(4*m)) ∧
      (∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) ∧
      (ConnectedSpace (X P) → ∀ n : ℕ, 0 < n → Function.Surjective fun a : groupCone P => n • a)



theorem dense_geometry (h : S.DenseGeometry c M X) :
    S.GeometricComponents c M X := by
  intro P Q good closed inst law
  obtain ⟨loc,fin,point,H,degree,translations,dense,pos,total,lead,divisible⟩ := h P Q good closed law
  letI := loc
  exact ⟨fin,point,H,degree,translations,component_surjective point dense,pos,total,lead,divisible⟩
end Q473Plus.Effect.RankTables.StandardChart
