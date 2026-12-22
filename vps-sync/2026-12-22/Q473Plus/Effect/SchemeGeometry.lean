import Q473Plus.Effect.FiniteTypeComponents
import Q473Plus.Effect.DenseGeometry
open AlgebraicGeometry
open scoped CategoryTheory
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
variable (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Scheme.{0})

def SchemeGeometry : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
    ∃ (f : X P ⟶ Spec (CommRingCat.of Ω)) (_ : LocallyOfFiniteType f) (_ : CompactSpace (X P)) 
      (point : groupCone P → X P)
      (H : ConnectedComponents (X P) → Polynomial ℚ) (degree : ConnectedComponents (X P) → ℕ),
      (∀ a, ∃ t : X P ≅ X P, ∀ b, t.hom (point b) = point (a+b)) ∧
      (∀ x : X P, IsClosed {x} → ∃ a, point a = x) ∧ (∀ i, 0 < degree i) ∧
      (∀ [ftc : Fintype (ConnectedComponents (X P))], ∑ i, H i = Polynomial.C (embeddingRank m : ℚ) * Polynomial.X^(4*m)) ∧
      (∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) ∧
      (ConnectedSpace (X P) → ∀ n : ℕ, 0 < n → Function.Surjective fun a : groupCone P => n • a)




theorem scheme_geometry (h : S.SchemeGeometry c M X) :
    S.DenseGeometry c M (fun P => ↥(X P)) := by
  intro P Q good closed inst law
  obtain ⟨f,ft,compact,point,H,degree,translations,cover,pos,total,lead,divisible⟩ := h P Q good closed law
  letI := ft
  letI := compact
  obtain ⟨loc,fin,dense⟩ := finite_type_components f point cover
  letI := fin
  letI := Fintype.ofFinite (ConnectedComponents (X P))
  refine ⟨loc,inferInstance,point,H,degree,?_,dense,pos,total,lead,divisible⟩
  intro a
  obtain ⟨t,ht⟩ := translations a
  exact ⟨t.hom.homeomorph,ht⟩
end Q473Plus.Effect.RankTables.StandardChart
