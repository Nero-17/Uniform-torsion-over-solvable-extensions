import MainBaseAffineLift984
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem baseAffineRead93 {X Y B T : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (f : ∀ i, T.affineCover.X i ⟶ X) (g : ∀ i, T.affineCover.X i ⟶ Y)
    (base : ∀ i, f i ≫ p = g i ≫ q)
    (left : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ f i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ f j)
    (right : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ g i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ g j) :
    ∃ h : T ⟶ pullback p q, ∀ i, T.affineCover.f i ≫ h ≫ pullback.fst p q = f i ∧
      T.affineCover.f i ≫ h ≫ pullback.snd p q = g i ∧
      ∀ (U : X.Opens) (V : Y.Opens) (A : B.Opens),
        (T.affineCover.f i ≫ h) ⁻¹ᵁ
          (pullback.fst p q ⁻¹ᵁ U ⊓ pullback.snd p q ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A)) =
        f i ⁻¹ᵁ U ⊓ g i ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A) := by
  obtain ⟨h,hh,_⟩ := baseAffineLift984 (T := T) p q f g base left right
  refine ⟨h,fun i => ⟨(hh i).1,(hh i).2,?_⟩⟩
  intro U V A
  change (T.affineCover.f i ≫ h ≫ pullback.fst p q) ⁻¹ᵁ U ⊓
    (T.affineCover.f i ≫ h ≫ pullback.snd p q) ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A) = _
  rw [(hh i).1,(hh i).2]

#print axioms baseAffineRead93
end Cartier473
