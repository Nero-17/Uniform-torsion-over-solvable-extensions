import MainBaseRectangles984
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem baseOverlapRead93 {X Y B T : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (h : T ⟶ pullback p q) {P Q : Scheme.{0}} (u : P ⟶ T) (v : Q ⟶ T)
    (U U' : X.Opens) (V V' : Y.Opens) (A : B.Opens) :
    let a := pullback.fst u v ≫ u ≫ h
    let b := pullback.snd u v ≫ v ≫ h
    let W := ((pullback.fst p q ⁻¹ᵁ U ⊓ pullback.snd p q ⁻¹ᵁ V) ⊓
      (pullback.fst p q ⁻¹ᵁ U' ⊓ pullback.snd p q ⁻¹ᵁ V')) ⊓
      pullback.fst p q ⁻¹ᵁ (p ⁻¹ᵁ A)
    a ⁻¹ᵁ W = b ⁻¹ᵁ W ∧
      a ⁻¹ᵁ W = (b ≫ pullback.fst p q) ⁻¹ᵁ (U ⊓ U') ⊓
        (b ≫ pullback.snd p q) ⁻¹ᵁ ((V ⊓ V') ⊓ q ⁻¹ᵁ A) := by
  dsimp only
  rw [← Category.assoc,pullback.condition,Category.assoc,baseRectangles984 p q U U' V V' A]
  exact ⟨rfl,rfl⟩

#print axioms baseOverlapRead93
end Cartier473
