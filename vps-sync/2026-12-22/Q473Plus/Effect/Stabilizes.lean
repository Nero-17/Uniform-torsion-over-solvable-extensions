import Q473Plus.Effect.FamilyDivisor
import Q473Plus.Effect.MatrixSubstitution
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m r : ℕ}

def stabilizes (one : R) (a : Fin r → Fin r → I) (g : Fin m → Formula (R ⊕ I) (Fin r)) :
    Query R I :=
  realize (idealEqual (.inl one)
    (fun i => (g i).matrixSubstitute (.inl one) (Matrix.of fun j l => .inr (a j l))) g)
    Empty.elim

theorem stabilizes_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → k)
    (one : R) (hc : c one = 1) (a : Fin r → Fin r → I)
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (x : I → Ω) :
    holds c (stabilizes one a g) x ↔
      Ideal.span (Set.range fun i => aeval (fun j => ∑ l, C (x (a j l)) * X l)
        ((g i).poly (familyCoeff c x))) = equations (familyCoeff c x) g := by
  rw [stabilizes,realize_spec, show x ∘ (Empty.elim : Empty → I) = Empty.elim from
    funext (fun i => i.elim),idealEqual_spec ref _ _ (by simp [familyCoeff,hc])]
  simp only [Formula.poly_matrixSubstitute]
  rfl
end Q473Plus.Effect.Atlas.Query
