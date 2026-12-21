import TateNative125Chart
import Mathlib.AlgebraicGeometry.Sites.Fpqc
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables

theorem schemeOver130 {B : Scheme} {X Y : Over B} (f : X ⟶ Y)
    [EffectiveEpi f.left] : EffectiveEpi f := by
  have lift : ∀ {W : Over B} (e : X ⟶ W),
      (∀ {Z : Over B} (a b : Z ⟶ X), a ≫ f = b ≫ f → a ≫ e = b ≫ e) →
      ∃ m : Y ⟶ W, f ≫ m = e := by
    intro W e he
    have h : ∀ {Z : Scheme} (a b : Z ⟶ X.left),
        a ≫ f.left = b ≫ f.left → a ≫ e.left = b ≫ e.left := by
      intro Z a b hab
      let P : Over B := Over.mk (a ≫ X.hom)
      let u : P ⟶ X := Over.homMk a rfl
      have hb : b ≫ X.hom = a ≫ X.hom := by
        simpa only [Category.assoc, Over.w] using
          congrArg (fun k => k ≫ Y.hom) hab.symm
      let v : P ⟶ X := Over.homMk b hb
      have huv : u ≫ f = v ≫ f := by
        apply Over.OverMorphism.ext
        exact hab
      exact congrArg (fun k : P ⟶ W => k.left) (he u v huv)
    have hw : EffectiveEpi.desc f.left e.left h ≫ W.hom = Y.hom := by
      apply (cancel_epi f.left).mp
      rw [← Category.assoc, EffectiveEpi.fac, Over.w, Over.w]
    refine ⟨Over.homMk (EffectiveEpi.desc f.left e.left h) hw, ?_⟩
    apply Over.OverMorphism.ext
    exact EffectiveEpi.fac f.left e.left h
  refine ⟨⟨{
    desc := fun e he => (lift e he).choose
    fac := fun e he => (lift e he).choose_spec
    uniq := ?_
  }⟩⟩
  intro W e he m hm
  apply Over.OverMorphism.ext
  apply (cancel_epi f.left).mp
  exact congrArg (fun k : X ⟶ W => k.left)
    (hm.trans (lift e he).choose_spec.symm)

end Q473Plus.Effect.RankTables
