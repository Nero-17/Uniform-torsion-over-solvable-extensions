import Q473Plus.Effect.ContactCode
import Q473Plus.Effect.ContactCoordinates

namespace Q473Plus.Effect.Payload
open Atlas

variable {K S : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    [Field S] [Algebra K S] [DecidableEq S] {n m l : ℕ}
    (test : Formula K (Fin n) → Bool) (G : Fin m → FractionPair K n)
    (U : Fin l → FractionPair K n) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def coordinateCode (hit : ∀ i, ∃ p, localFormulaCheck test G (U i) p = true) : Recipe :=
  recipe α gen (fun i => localFormulaCode test G (U i) (hit i))

theorem coordinateCode_correct (v : Fin n → S)
    (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : Subalgebra K S) (x : Fin m → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (u : Fin l → A) (hg : ∀ i, representsFraction v (G i) (x i : S))
    (hu : ∀ i, representsFraction v (U i) (u i : S)) :
    ∃ hit : ∀ i, ∃ p, localFormulaCheck test G (U i) p = true,
      coordinateCode test G U α gen hit = (coordinateRecipe A α x gen full u).val := by
  have hit : ∀ i, ∃ p, localFormulaCheck test G (U i) p = true := by
    intro i
    obtain ⟨h,_⟩ := localFormulaCode_correct test G (U i) v hz A x full (u i) hg (hu i)
    exact h
  refine ⟨hit,?_⟩
  change recipe α gen (fun i => localFormulaCode test G (U i) (hit i)) =
    recipe α gen (fun i => (localFormula x full (u i)).val)
  apply congrArg (recipe α gen)
  funext i
  obtain ⟨_,eq⟩ := localFormulaCode_correct test G (U i) v hz A x full (u i) hg (hu i)
  exact eq

end Q473Plus.Effect.Payload

