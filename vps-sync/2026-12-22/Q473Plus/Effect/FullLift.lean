import Q473Plus.Effect.LiveLift
import Q473Plus.Effect.Rotate
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K I : Type} [Field K] {n l m : ℕ}
  {X : Scheme.{0}} [IsIntegral X] {g : X ⟶ projective I}
  (e : Fin n ≃ I) (d : Fin l ≃ live g) (C : (Fin m → Fin l) → K)

theorem fullLift [Algebra K X.functionField] (π : X ⟶ Spec (CommRingCat.of K))
    (nz : ∑ w, C w • ∏ a, (pivots g (d (w a)) : X.functionField)⁻¹ ≠ 0)
    (z : ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∃ (i : live g) (h : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i),
        ∑ w, C w * ∏ a, scalarValue y (projectiveRatio g (d (w a)) i) h = 0) :
    (∀ i : live g, ∑ u, liftWords e d C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
    ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, liftWords e d C w * ∏ a, v (w a) = 0 := by
  constructor
  · intro i
    rw [liftWords_generic]
    exact mul_ne_zero nz (pow_ne_zero m (pivots g i).ne_zero)
  intro y hy v hv
  obtain ⟨i,h,hi⟩ := z y hy
  exact (chart_word_zero (RingHom.id K) g y i h e v hv (liftWords e d C)).mpr
    (liftWords_point e d C y i h hi)
end Q473Plus.Effect.Payload
