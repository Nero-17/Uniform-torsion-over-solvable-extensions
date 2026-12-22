import Mathlib
namespace Q473Plus.Effect.RelativeConstants
theorem away_equiv {k B T : Type} [Field k] [CommRing B] [CommRing T]
    [Algebra k B] [Algebra k T] (e : B ≃ₐ[k] T) (b : B) :
    Nonempty (Localization.Away b ≃ₐ[k] Localization.Away (e b)) :=
  ⟨IsLocalization.algEquivOfAlgEquiv (Localization.Away b) (Localization.Away (e b)) e
    (show Submonoid.map e (Submonoid.powers b) = Submonoid.powers (e b) by
      rw [Submonoid.map_powers])⟩
#print axioms away_equiv
end Q473Plus.Effect.RelativeConstants
