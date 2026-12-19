import Q473Plus.Effect.TupleInverse
import Q473Plus.Effect.QuerySubst
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p t : ℕ}

def compareFamily (one : R) (q : Query R (Fin p ⊕ Fin t × Fin r)) :
    Query R ((Fin r × Fin r) ⊕ Fin p ⊕ Fin p) :=
  let a := rename (Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl) q
  let b := substitute (Sum.elim (fun i => .var (.inr (.inr (.inr i)))) (tupleTransform one)) q
  allTuple t r (.both (.imp a b) (.imp b a))

theorem compareFamily_spec (c : R → k) (one : R) (q : Query R (Fin p ⊕ Fin t × Fin r))
    (M : Matrix (Fin r) (Fin r) Ω) (x y : Fin p → Ω) :
    holds c (compareFamily one q) (Sum.elim (fun ij : Fin r × Fin r => M ij.1 ij.2) (Sum.elim x y)) ↔
      ∀ z, holds c q (Sum.elim x z) ↔ holds c q (Sum.elim y (actTuple M z)) := by
  unfold compareFamily
  rw [allTuple_spec]
  apply forall_congr'
  intro z
  let w := Sum.elim z (Sum.elim (fun ij : Fin r × Fin r => M ij.1 ij.2) (Sum.elim x y))
  have h₁ : w ∘ Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl = Sum.elim x z := by
    funext i; cases i <;> rfl
  have h₂ : (fun i : Fin p ⊕ Fin t × Fin r => MvPolynomial.aeval w
      ((Sum.elim (fun j => Formula.var (.inr (.inr (.inr j)))) (tupleTransform one) i).poly c)) =
      Sum.elim y (actTuple M z) := by
    funext i
    cases i with
    | inl j => simp [Formula.poly,w]
    | inr j => exact tupleTransform_spec c one M x y z j
  dsimp only [w] at h₁ h₂
  simp only [holds,holds_rename,holds_substitute,h₁,h₂,iff_iff_implies_and_implies]
end Q473Plus.Effect.Atlas.Query
