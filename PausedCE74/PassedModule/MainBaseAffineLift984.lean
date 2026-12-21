import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem baseAffineLift984 {X Y B T : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (f : ∀ i, T.affineCover.X i ⟶ X) (g : ∀ i, T.affineCover.X i ⟶ Y)
    (base : ∀ i, f i ≫ p = g i ≫ q)
    (left : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ f i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ f j)
    (right : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ g i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ g j) :
    ∃! h : T ⟶ pullback p q, ∀ i, T.affineCover.f i ≫ h ≫ pullback.fst p q = f i ∧
      T.affineCover.f i ≫ h ≫ pullback.snd p q = g i := by
  let F := T.affineCover.glueMorphisms f left
  let G := T.affineCover.glueMorphisms g right
  have hf (i) : T.affineCover.f i ≫ F = f i := by simp [F]
  have hg (i) : T.affineCover.f i ≫ G = g i := by simp [G]
  have agree : F ≫ p = G ≫ q := by
    apply T.affineCover.hom_ext
    intro i
    rw [← Category.assoc,hf,← Category.assoc,hg,base]
  refine ⟨pullback.lift F G agree,?_,?_⟩
  · intro i
    rw [pullback.lift_fst,pullback.lift_snd]
    exact ⟨hf i,hg i⟩
  · intro h hh
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply T.affineCover.hom_ext
      intro i
      exact (hh i).1.trans (hf i).symm
    · rw [pullback.lift_snd]
      apply T.affineCover.hom_ext
      intro i
      exact (hh i).2.trans (hg i).symm

#print axioms baseAffineLift984
end Cartier473
