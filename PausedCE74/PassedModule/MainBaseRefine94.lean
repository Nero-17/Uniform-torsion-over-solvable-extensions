import MainBaseAffineLift984
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem baseRefine94 {X Y B T : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (f : ∀ i, T.affineCover.X i ⟶ X) (g : ∀ i, T.affineCover.X i ⟶ Y)
    (base : ∀ i, f i ≫ p = g i ≫ q)
    (left : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ f i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ f j)
    (right : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ g i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ g j) :
    ∀ i j, ∀ {S : Scheme.{0}} (u : S ⟶ T.affineCover.X i) (v : S ⟶ T.affineCover.X j),
      u ≫ T.affineCover.f i = v ≫ T.affineCover.f j →
      u ≫ f i = v ≫ f j ∧ u ≫ g i = v ≫ g j ∧
      ∀ (U : X.Opens) (V : Y.Opens) (A : B.Opens),
        u ⁻¹ᵁ (f i ⁻¹ᵁ U ⊓ g i ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A)) =
        v ⁻¹ᵁ (f j ⁻¹ᵁ U ⊓ g j ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A)) := by
  obtain ⟨h,hh,_⟩ := baseAffineLift984 (T := T) p q f g base left right
  intro i j S u v same
  have hf : u ≫ f i = v ≫ f j := by
    rw [← (hh i).1,← (hh j).1,← Category.assoc,same,Category.assoc]
  have hg : u ≫ g i = v ≫ g j := by
    rw [← (hh i).2,← (hh j).2,← Category.assoc,same,Category.assoc]
  refine ⟨hf,hg,?_⟩
  intro U V A
  change (u ≫ f i) ⁻¹ᵁ U ⊓ (u ≫ g i) ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A) =
    (v ≫ f j) ⁻¹ᵁ U ⊓ (v ≫ g j) ⁻¹ᵁ (V ⊓ q ⁻¹ᵁ A)
  rw [hf,hg]

#print axioms baseRefine94
end Cartier473
