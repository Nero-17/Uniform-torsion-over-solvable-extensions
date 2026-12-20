import NumericRowBound
import Q473Plus.Effect.ContactCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S R : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    [CommRing R] [Algebra K R] {n m l : ℕ}
    (test : Formula K (Fin n) → Bool) (G : Fin m → FractionPair K n)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (φ : R →ₐ[K] S) (inj : Function.Injective φ) (x : Fin m → R)
    (hg : ∀ i, representsFraction v (G i) (φ (x i)))

include hz inj hg in
theorem numericCodeEq (z : FractionPair K n) (y : R) (hy : representsFraction v z (φ y))
    (p : Formula K (Fin m)) : localFormulaCheck test G z p = true ↔ chartExpression x p = y := by
  rw [localFormulaCheck, fractionTest_eval test v hz (FractionPair.subst_rep hg p) hy]
  change chartExpression (fun i => φ (x i)) p = φ y ↔ _
  rw [← expression_map φ x]
  exact inj.eq_iff

def numericCode (Z : Fin l → FractionPair K n)
    (hit : ∀ j, ∃ p, localFormulaCheck test G (Z j) p = true) : Fin l → Formula K (Fin m) :=
  fun j => localFormulaCode test G (Z j) (hit j)

include hz inj hg in
theorem numericCode_correct (full : Algebra.adjoin K (Set.range x) = ⊤)
    (Z : Fin l → FractionPair K n) (y : Fin l → R)
    (hy : ∀ j, representsFraction v (Z j) (φ (y j))) :
    ∃ hit : ∀ j, ∃ p, localFormulaCheck test G (Z j) p = true,
      ∀ j, chartExpression x (numericCode test G Z hit j) = y j := by
  have eq (j : Fin l) := numericCodeEq test G v hz φ inj x hg (Z j) (y j) (hy j)
  have hit (j : Fin l) : ∃ p, localFormulaCheck test G (Z j) p = true := by
    obtain ⟨p,hp⟩ := chartEnum_onto x full (y j)
    exact ⟨(Encodable.decode (α := Formula K (Fin m)) p).getD (.coeff 0),(eq j _).mpr hp⟩
  refine ⟨hit,fun j => (eq j _).mp ?_⟩
  let decode := fun k => (Encodable.decode (α := Formula K (Fin m)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  exact (certificate decode onto (localFormulaCheck test G (Z j)) (hit j)).property
end Q473Plus.Effect.Payload
