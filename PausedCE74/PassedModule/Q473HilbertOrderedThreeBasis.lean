import Q473HilbertOrderedMarkCheck
import HilbertLevelBasis

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload

variable {H k : Type} [AddCommGroup H] [Field k] [DecidableEq k] {m : ℕ}

def orderedThreeBasisCheck473
    (coordinates : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (b c : Fin (m+m) → torsionPoints 3 H)
    (commutator : Fin (m+m) → Fin (m+m) → k) (ζ : k) : Bool :=
  orderedMarkCheck473 (fun i => coordinates (b i)) (fun i => coordinates (c i))
    commutator (fun i j => (standardPowers ζ 3 i j)^2)

theorem orderedThreeBasisRead473
    (coordinates : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (b c : Fin (m+m) → torsionPoints 3 H)
    (commutator : Fin (m+m) → Fin (m+m) → k) (ζ : k)
    (primitive : IsPrimitiveRoot ζ 3)
    (w : torsionPoints 3 H →+ torsionPoints 3 H →+ ZMod 3)
    (liftFormula : ∀ i j, commutator i j = (ζ ^ (w (b i) (b j)).val)^2)
    (hit : orderedThreeBasisCheck473 coordinates b c commutator ζ = true) :
    b = c ∧ ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 H,
      (∀ i, e (Pi.single i 1) = c i) ∧
      ∀ x y, w (e x) (e y) =
        ∑ i, x i * (∑ j, y j * symplecticEntry 3 i j) := by
  unfold orderedThreeBasisCheck473 at hit
  obtain ⟨codes, squares⟩ := (orderedMarkCheck473_spec _ _ _ _).mp hit
  have same : b = c := funext fun i => coordinates.injective (codes i)
  subst c
  refine ⟨rfl, hilbertLevelBasis (show Odd 3 from ⟨1, rfl⟩) ζ primitive b w ?_ ?_⟩
  · rw [Nat.card_congr coordinates.toEquiv, Nat.card_eq_fintype_card]
    simp [Fintype.card_fun, ZMod.card]
  · intro i j
    exact (liftFormula i j).symm.trans (squares i j)

#print axioms orderedThreeBasisRead473
end Q473Plus.Effect.Atlas.Query
