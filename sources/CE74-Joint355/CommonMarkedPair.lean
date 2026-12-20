import CommonCertifiedHit
namespace Q473Plus.Effect.Atlas.Query
open Payload
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω]
  [Algebra K Ω] [IsScalarTower K L Ω] {b c : ℕ}

def markedPatch (T : List (Formula K (Fin b ⊕ Fin c))) (x : Fin b → Fin c) : Query K (Fin c) :=
  (vanishes T).rename (Sum.elim x id)

theorem markedPatch_spec (T : List (Formula K (Fin b ⊕ Fin c))) (x : Fin b → Fin c) (y : Fin c → L) :
    holds id (markedPatch T x) (algebraMap L Ω ∘ y) ↔
      ∀ p ∈ T.map (specializeGraphParameter y), chartExpression (y ∘ x) p = 0 := by
  rw [markedPatch, holds_rename]
  have he : (algebraMap L Ω ∘ y) ∘ Sum.elim x id =
      Sum.elim (algebraMap L Ω ∘ (y ∘ x)) (algebraMap L Ω ∘ y) := by
    funext k
    cases k <;> rfl
  rw [he, vanishes_spec]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  change chartExpression (fun i => Algebra.ofId L Ω ((y ∘ x) i)) p = 0 ↔ _
  rw [← ring_expression_map (x := y ∘ x) (v := Algebra.ofId L Ω)]
  exact map_eq_zero_iff _ (Algebra.ofId L Ω).injective

def markedPair (T : List (Formula K (Fin b ⊕ Fin c))) (x w : Fin b → Fin c) (i : Fin b) :
    Query K (Fin c) :=
  .both (markedPatch T x) (.both (markedPatch T w)
    (.atom (.neg (.zero (.sub (.var (x i)) (.var (w i)))))))

theorem markedPair_spec (T : List (Formula K (Fin b ⊕ Fin c))) (x w : Fin b → Fin c)
    (i : Fin b) (y : Fin c → L) :
    holds id (markedPair T x w i) (algebraMap L Ω ∘ y) ↔
      (∀ p ∈ T.map (specializeGraphParameter y), chartExpression (y ∘ x) p = 0) ∧
      (∀ p ∈ T.map (specializeGraphParameter y), chartExpression (y ∘ w) p = 0) ∧
      y (x i) ≠ y (w i) := by
  simp only [markedPair, holds, markedPatch_spec, Test.holds, Formula.poly, map_sub,
    MvPolynomial.aeval_X, Function.comp_apply, sub_eq_zero, (algebraMap L Ω).injective.eq_iff]
#print axioms markedPair_spec
end Q473Plus.Effect.Atlas.Query


