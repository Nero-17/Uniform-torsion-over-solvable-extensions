import s11_b2741_coefffrac
import s11_b2741_normfrac

open scoped IntermediateField.algebraAdjoinAdjoin

namespace Q473.CoeffNorm2741

theorem coeff_normalization (k : Type*) {L : Type*} [Field k] [Field L]
    [Algebra k L] {n : ℕ} (c : Fin n → L) :
    let A := Algebra.adjoin k (Set.range c)
    let K := IntermediateField.adjoin k (Set.range c)
    A.FG ∧ IsFractionRing A K ∧ IsScalarTower A K L ∧
      {x : L | ∃ u v : L, u ∈ integralClosure A L ∧ v ∈ integralClosure A L ∧
        v ≠ 0 ∧ u / v = x} = (algebraicClosure K L : Set L) := by
  intro A K
  letI : IsFractionRing A K := by
    dsimp only [A, K]
    infer_instance
  letI : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨(Q473.CoeffFrac2741.coeff_fraction k c).1, inferInstance, inferInstance,
    Q473.CE74.NormFrac2741.fractions_eq A K L⟩

end Q473.CoeffNorm2741

#print axioms Q473.CoeffNorm2741.coeff_normalization
