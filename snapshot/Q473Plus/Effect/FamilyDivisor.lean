import Q473Plus.Effect.DivisorEquation
import Q473Plus.Effect.QuerySpecialization
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n m l r : ℕ}

def familyDivisor (one : R) (a : Fin r → Fin l → Formula (R ⊕ I) (Fin n))
    (g : Fin r → Fin m → Formula (R ⊕ I) (Fin n))
    (f : Fin r → Formula (R ⊕ I) (Fin n)) (q : ℕ) : Query R I :=
  eachQuery one fun j => realize (divisorEquation (.inl one) (a j) (g j) (f j) q) Empty.elim

theorem familyDivisor_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → k)
    (one : R) (hc : c one = 1) (a : Fin r → Fin l → Formula (R ⊕ I) (Fin n))
    (g : Fin r → Fin m → Formula (R ⊕ I) (Fin n))
    (f : Fin r → Formula (R ⊕ I) (Fin n)) (q : ℕ) (x : I → Ω) :
    holds c (familyDivisor one a g f q) x ↔
    ∀ j, ((equations (familyCoeff c x) (g j)).map
      (Ideal.Quotient.mk (equations (familyCoeff c x) (a j)))) ^ q =
      Ideal.span {(Ideal.Quotient.mk (equations (familyCoeff c x) (a j))
        ((f j).poly (familyCoeff c x)))} := by
  rw [familyDivisor,eachQuery_spec]
  apply forall_congr'
  intro j
  rw [realize_spec, show x ∘ (Empty.elim : Empty → I) = Empty.elim from funext (fun i => i.elim)]
  exact divisorEquation_spec ref _ _ (by simp [familyCoeff,hc]) _ _ _ _
end Q473Plus.Effect.Atlas.Query
