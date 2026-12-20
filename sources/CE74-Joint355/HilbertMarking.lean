import Q473Plus.Effect.PrimitiveCharacter
import Q473Plus.Effect.ThetaTest

namespace Q473Plus.Effect.Atlas.Query

variable {H k : Type} [AddCommGroup H] [Field k] {N m : ℕ} [NeZero N]

theorem hilbertMarking (odd : Odd N) (ζ : k) (primitive : IsPrimitiveRoot ζ N)
    (b : Fin (m+m) → torsionPoints N H)
    (w : torsionPoints N H →+ torsionPoints N H →+ ZMod N)
    (card : Nat.card (torsionPoints N H) = N ^ (m+m)) :
    (∀ i j, (ζ ^ (w (b i) (b j)).val)^2 = (standardPowers ζ N i j)^2) ↔
      ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N H,
        (∀ i, e (Pi.single i 1) = b i) ∧
        ∀ i j, w (e (Pi.single i 1)) (e (Pi.single j 1)) = symplecticEntry N i j := by
  constructor
  · intro squares
    obtain ⟨χ,inj,root,ev⟩ := primitive_character (Ω := k) ζ primitive
    have pair (i j) : w (b i) (b j) = symplecticEntry N i j := by
      apply inj
      apply odd_square_inj odd (root _) (root _)
      rw [← ev, ← ev, ← map_pow, ← map_pow]
      exact congrArg (algebraMap k k) (squares i j)
    obtain ⟨e,he⟩ := symplectic_basis b w pair card
    refine ⟨e,he,fun i j => ?_⟩
    rw [he,he,pair]
  · rintro ⟨e,he,pair⟩ i j
    unfold standardPowers
    rw [← he i,← he j,pair]

end Q473Plus.Effect.Atlas.Query

