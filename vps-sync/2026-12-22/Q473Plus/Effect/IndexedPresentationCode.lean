import Q473Plus.Effect.IndexedPresentations
import Q473Plus.Effect.LocalPresentationCode

namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {l n : ℕ}

set_option maxHeartbeats 1200000 in
theorem indexedPresentationBind [DecidableEq S] [Encodable K]
    {I : Fin l → Type} (test : Formula K (Fin n) → Bool)
    (X : Fin l → FractionPair K n) (U : ∀ q, I q → FractionPair K n)
    (w : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression w p = 0)
    (B : Fin l → Subalgebra K S) (v : Fin l → S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun i => v i / v q))
    (idx : ∀ q, I q → J)
    (back : J → Σ q, I q) (inv : ∀ j, idx (back j).1 (back j).2 = j)
    (cuts : ∀ q, I q → B q) (nz : ∀ q i, (cuts q i : S) ≠ 0)
    (A : J → Subalgebra K S)
    (loc : ∀ q i, A (idx q i) = Algebra.adjoin K (insert (cuts q i : S)⁻¹ (B q : Set S)))
    (E : Fin l → List (Formula K (Fin l))) (rel : ∀ q, relations (fun i => v i / v q) (E q))
    (hx : ∀ i, representsFraction w (X i) (v i))
    (hu : ∀ q i, representsFraction w (U q i) (cuts q i : S)) :
    let P := indexedPresentations B v coord idx back inv cuts nz A loc E rel
    let Y := fun (j : J) i => FractionPair.div test (X i) (X (back j).1)
    let Z := fun j : J => U (back j).1 (back j).2
    ∃ hit : ∀ j, ∃ p, portalUnitCheck test (Y j) (Z j) p = true,
      (∀ j i, representsFraction w (localGeneratorCode test (Y j) (Z j) i) (P.1 j i : S)) ∧
      ∀ j, P.2.val j = refineEquations (E (back j).1)
        (expressionScan (portalUnitCheck test (Y j) (Z j)) (hit j)) := by
  intro P Y Z
  have localData := fun j : J => localPresentationBind test (Y j) (Z j) w hz
    (A j) (B (back j).1) (fun i => v i / v (back j).1) (cuts (back j).1 (back j).2)
    (nz (back j).1 (back j).2) (coord (back j).1)
    ((congrArg A (inv j)).symm.trans (loc _ _)) (E (back j).1) (rel (back j).1)
    (fun i => FractionPair.div_rep hz (hx i) (hx (back j).1)) (hu (back j).1 (back j).2)
  refine ⟨fun j => (localData j).elim fun h _ => h, ?_, ?_⟩
  · intro j
    obtain ⟨_, h, _⟩ := localData j
    exact h
  · intro j
    obtain ⟨_, _, h⟩ := localData j
    exact h

end Q473Plus.Effect.Payload

