import Q473Plus.Effect.CompareIdeal
import Q473Plus.Effect.GuardedAction
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {r p m : ℕ}

def familyAction (valid : Query R (Fin p)) (one : R)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) :=
  both (rename (Sum.inr ∘ Sum.inr) valid)
    (both (compareFamily one variety) (compareFamily one graph))

theorem familyAction_spec (c : R → k) (one : R) (valid : Query R (Fin p))
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (X : (Fin p → Ω) → Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (G : (Fin p → Ω) → Ideal (MvPolynomial (Fin 3 × Fin r) Ω))
    (hx : ∀ y, holds c valid y → (X y).IsRadical)
    (hg : ∀ y, holds c valid y → (G y).IsRadical)
    (vx : ∀ y, holds c valid y → ∀ z, holds c variety (Sum.elim y z) ↔ z ∈ zeroLocus Ω (X y))
    (vg : ∀ y, holds c valid y → ∀ z, holds c graph (Sum.elim y z) ↔ z ∈ zeroLocus Ω (G y))
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (x y u : Fin p → Ω)
    (hu : holds c valid u)
    (tx : ∀ z, holds c variety (Sum.elim x z) ↔ actTuple M.val z ∈ zeroLocus Ω (X u))
    (tg : ∀ z, holds c graph (Sum.elim x z) ↔ actTuple M.val z ∈ zeroLocus Ω (G u)) :
    holds c (familyAction valid one variety graph)
      (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ↔
      holds c valid y ∧ X u = X y ∧ G u = G y := by
  simp only [familyAction,holds,holds_rename,Function.comp_def,Sum.elim_inr]
  apply and_congr_right
  intro hy
  exact and_congr (compareFamily_ideal c one variety M x y _ _ (hx u hu) (hx y hy) tx (vx y hy))
    (compareFamily_ideal c one graph M x y _ _ (hg u hu) (hg y hy) tg (vg y hy))
end Q473Plus.Effect.Atlas.Query
