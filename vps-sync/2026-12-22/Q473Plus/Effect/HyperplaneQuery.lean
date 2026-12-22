import Q473Plus.Effect.FixedSymmetry
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m l r : ℕ}

def normalizedEquations (one : R) (a : Fin l → Formula R (Fin r)) (j : Fin r) :
    Fin (l+1) → Formula R (Fin r) :=
  Fin.cons (.sub (.var j) (.coeff one)) a

def hyperplaneQuery (one : R) (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) : Query R I :=
  .some r (.both (.atom (.neg (matrixAll one fun i : Fin r => .zero (.var (.inl i)))))
    (familyDivisor one
      (fun j i => extendParams (Fin r) (normalizedEquations (.inl one) a j i))
      (fun _ i => extendParams (Fin r) (g i))
      (fun _ => matrixSum (.inl one) fun i : Fin r =>
        .mul (.coeff (.inr (.inl i))) (.var i)) q))

theorem hyperplaneQuery_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) (x : I → Ω) :
    holds c (hyperplaneQuery one a g q) x ↔
    ∃ h : Fin r → Ω, h ≠ 0 ∧ ∀ j : Fin r,
      let π := Ideal.Quotient.mk (equations (familyCoeff c x) (normalizedEquations (.inl one) a j))
      ((equations (familyCoeff c x) g).map π)^q =
        Ideal.span {π (∑ i, C (h i) * X i)} := by
  rw [hyperplaneQuery,holds]
  apply exists_congr
  intro h
  rw [holds,holds,Test.holds,matrixAll_spec,familyDivisor_spec ref c one hc]
  apply and_congr
  · simp [Test.holds,Formula.poly,funext_iff]
  · apply forall_congr'
    intro j
    have eq : equations (familyCoeff c (Sum.elim h x))
        (fun i => extendParams (Fin r) (normalizedEquations (.inl one) a j i)) =
        equations (familyCoeff c x) (normalizedEquations (.inl one) a j) := by
      simp only [equations,extendParams_poly]
    rw [eq]
    simp only [equations,extendParams_poly,matrixSum_poly,Formula.poly]
    rfl
end Q473Plus.Effect.Atlas.Query
