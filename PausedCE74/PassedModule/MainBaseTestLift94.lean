import MainBaseAffineLift984
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem baseTestLift94 {X Y B T : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (f : ∀ i, T.affineCover.X i ⟶ X) (g : ∀ i, T.affineCover.X i ⟶ Y)
    (base : ∀ i, f i ≫ p = g i ≫ q)
    (left : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ f i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ f j)
    (right : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ g i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ g j) :
    ∃ h : T ⟶ pullback p q, ∀ i, ∀ {S : Scheme.{0}} (u : S ⟶ T.affineCover.X i)
      (v : S ⟶ pullback p q), v = u ≫ T.affineCover.f i ≫ h ↔
        v ≫ pullback.fst p q = u ≫ f i ∧ v ≫ pullback.snd p q = u ≫ g i := by
  obtain ⟨h,hh,_⟩ := baseAffineLift984 (T := T) p q f g base left right
  refine ⟨h,?_⟩
  intro i S u v
  constructor
  · rintro rfl
    simp only [Category.assoc,(hh i).1,(hh i).2,and_self]
  · rintro ⟨a,b⟩
    apply pullback.hom_ext
    · rw [a,Category.assoc,Category.assoc,(hh i).1]
    · rw [b,Category.assoc,Category.assoc,(hh i).2]

#print axioms baseTestLift94
end Cartier473
