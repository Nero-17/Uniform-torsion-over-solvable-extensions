import AtlasSection29Anchor
import AtlasSection29Index
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry
theorem equationAnchorSame29 {K L M : Type} [Field K] [Field L] [Field M] {b r s p c : ℕ}
    (H : Fin b → List (Formula L (Fin b))) (G : Fin b → List (Formula M (Fin b)))
    [IsIntegral (equationTarget H)] [IsIntegral (equationTarget G)]
    (J : Fin s ↪ Fin b) (n : Fin s → ℕ) (e : Fin r ≃ Σ k, Fin (n k))
    (i : Fin r → live (equationCoordinates H)) (k : Fin r → live (equationCoordinates G))
    (hi : ∀ j, (i j).val = J (e j).1) (hk : ∀ j, (k j).val = J (e j).1)
    (t : Transition27 K r p c) (slot : Fin b → Fin p) :
    t.anchor28 slot (fun j => (i j).val) = t.anchor28 slot (fun j => (k j).val) :=
  congrArg (t.anchor28 slot) (funext fun j => (hi j).trans (hk j).symm)
#print axioms equationAnchorSame29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
