import Q473Plus.Effect.HyperplaneCover
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {l r : ℕ}

def spanTest (one : R) (a : Fin l → Formula (R ⊕ I) (Fin r)) : Query R I :=
  .all r (.imp (.atom (.neg (matrixAll one fun i : Fin r => .zero (.var (.inl i)))))
    (.some r (.both
      (.atom (matrixAll one fun i => .zero ((a i).recode
        (Sum.elim Formula.coeff (fun u => .var (.inr (.inr u)))) (fun j => .var (.inl j)))))
      (.atom (.neg (.zero (matrixSum one fun j : Fin r =>
        .mul (.var (.inr (.inl j))) (.var (.inl j)))))))))

theorem spanTest_spec (c : R → k) (one : R) (a : Fin l → Formula (R ⊕ I) (Fin r)) (x : I → Ω) :
    holds c (spanTest one a) x ↔ ∀ h : Fin r → Ω, h ≠ 0 → ∃ y : Fin r → Ω,
      (∀ i, aeval y ((a i).poly (familyCoeff c x)) = 0) ∧ ∑ i, h i * y i ≠ 0 := by
  rw [spanTest,holds]
  apply forall_congr'
  intro h
  rw [holds,holds,Test.holds,matrixAll_spec,holds]
  apply imp_congr
  · simp [Test.holds,Formula.poly,funext_iff]
  apply exists_congr
  intro y
  rw [holds,holds,matrixAll_spec,holds]
  apply and_congr
  · apply forall_congr'
    intro i
    rw [Test.holds,Formula.recode_eval (familyCoeff c x) c _ _ _ (by
      intro b; cases b <;> simp [familyCoeff,Formula.poly])]
    simp [Formula.poly]
  · simp [Test.holds,matrixSum_spec,Formula.poly]
end Q473Plus.Effect.Atlas.Query
