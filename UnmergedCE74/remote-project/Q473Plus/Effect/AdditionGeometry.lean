import Q473Plus.Effect.AdditionTranslations
import Q473Plus.Effect.SchemeGeometry
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
open AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
variable (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Scheme.{0})

def AdditionGeometry : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
    ∃ (f : X P ⟶ Spec (CommRingCat.of Ω)) (_ : LocallyOfFiniteType f) (_ : CompactSpace (X P)) 
      (point : groupCone P ≃ {p : Spec (CommRingCat.of Ω) ⟶ X P // p ≫ f = 𝟙 _})
      (_ : IsSeparated f) (_ : IsReduced (X P)) (add : pullback f f ⟶ X P)
      (H : ConnectedComponents (X P) → Polynomial ℚ) (degree : ConnectedComponents (X P) → ℕ),
      add ≫ f = pullback.snd f f ≫ f ∧
      (∀ a b, pullback.lift (point a).val (point b).val
        ((point a).property.trans (point b).property.symm) ≫ add = (point (a+b)).val) ∧
      (∀ i, 0 < degree i) ∧
      (∀ [ftc : Fintype (ConnectedComponents (X P))], ∑ i, H i = Polynomial.C (embeddingRank m : ℚ) * Polynomial.X^(4*m)) ∧
      (∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) ∧
      (ConnectedSpace (X P) → ∀ n : ℕ, 0 < n → Function.Surjective fun a : groupCone P => n • a)





theorem addition_geometry (h : S.AdditionGeometry c M X) :
    S.MorphismGeometry c M X := by
  intro P Q good closed inst law
  obtain ⟨f,ft,compact,point,sep,red,add,H,degree,base,act,pos,total,lead,divisible⟩ :=
    h P Q good closed law
  letI := ft
  letI := sep
  letI := red
  obtain ⟨t,unit,mul,eval⟩ := addition_translations f point add base act
  exact ⟨f,ft,compact,point,t,H,degree,unit,mul,eval,pos,total,lead,divisible⟩
end Q473Plus.Effect.RankTables.StandardChart
