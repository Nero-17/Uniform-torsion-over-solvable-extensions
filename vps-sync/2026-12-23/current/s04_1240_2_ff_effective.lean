import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.FF1240
universe u
variable {S : Scheme.{u}} {X Y : Over S} (q : X ⟶ Y)

private theorem relations [EffectiveEpi q.left] {W : Over S} (e : X ⟶ W)
    (h : ∀ {Z : Over S} (a b : Z ⟶ X), a ≫ q = b ≫ q → a ≫ e = b ≫ e)
    {Z : Scheme.{u}} (a b : Z ⟶ X.left) (hab : a ≫ q.left = b ≫ q.left) :
    a ≫ e.left = b ≫ e.left := by
  let U := Over.mk (a ≫ X.hom)
  let i : U ⟶ X := Over.homMk a rfl
  let j : U ⟶ X := Over.homMk b (by
    change b ≫ X.hom = a ≫ X.hom
    simpa only [Category.assoc, Over.w] using
      congrArg (fun t => t ≫ Y.hom) hab.symm)
  exact congrArg (fun t : U ⟶ W => t.left)
    (h i j (Over.OverMorphism.ext hab))

private theorem slice [EffectiveEpi q.left] : EffectiveEpi q := by
  refine ⟨⟨{
    desc := fun {W} e h =>
      Over.homMk (EffectiveEpi.desc q.left e.left (relations q e h)) (by
        apply (cancel_epi q.left).mp
        rw [← Category.assoc, EffectiveEpi.fac, Over.w, Over.w])
    fac := ?_
    uniq := ?_ }⟩⟩
  · intro W e h
    apply Over.OverMorphism.ext
    exact EffectiveEpi.fac q.left e.left (relations q e h)
  · intro W e h m hm
    apply Over.OverMorphism.ext
    exact EffectiveEpi.uniq q.left e.left (relations q e h) m.left
      (congrArg (fun t : X ⟶ W => t.left) hm)

noncomputable def square :
    pullback X.hom X.hom ⟶ pullback Y.hom Y.hom :=
  pullback.map _ _ _ _ q.left q.left (𝟙 S)
    ((Category.comp_id _).trans (Over.w q).symm)
    ((Category.comp_id _).trans (Over.w q).symm)

theorem descent [IsFinite q.left] [Flat q.left] [Surjective q.left]
    [LocallyOfFinitePresentation q.left] :
    EffectiveEpi q ∧ Epi (prod.map q q) := by
  refine ⟨slice q, ?_⟩
  have stable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsStableUnderComposition] (hq : P q.left) : P (square q) :=
    P.pullbackMap hq hq (Over.w q).symm (Over.w q).symm
  haveI : Flat (square q) := stable @Flat inferInstance
  letI : MorphismProperty.IsStableUnderComposition
      (@Surjective : MorphismProperty Scheme.{u}) := by
    constructor
    intro A B C f g hf hg
    exact ⟨g.surjective.comp f.surjective⟩
  haveI : Surjective (square q) := stable @Surjective inferInstance
  haveI : QuasiCompact (square q) := stable @QuasiCompact inferInstance
  have comm : (prod.map q q).left ≫ (Over.prodLeftIsoPullback Y Y).hom =
      (Over.prodLeftIsoPullback X X).hom ≫ square q := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, Over.prodLeftIsoPullback_hom_fst, square,
        pullback.map, pullback.lift_fst, Over.prodLeftIsoPullback_hom_fst_assoc, Over.comp_left] using
        congrArg (fun t : X ⨯ X ⟶ Y => t.left) (prod.map_fst q q)
    · simpa only [Category.assoc, Over.prodLeftIsoPullback_hom_snd, square,
        pullback.map, pullback.lift_snd, Over.prodLeftIsoPullback_hom_snd_assoc, Over.comp_left] using
        congrArg (fun t : X ⨯ X ⟶ Y => t.left) (prod.map_snd q q)
  haveI : Epi (prod.map q q).left := by
    have eq : (prod.map q q).left =
        ((Over.prodLeftIsoPullback X X).hom ≫ square q) ≫
          (Over.prodLeftIsoPullback Y Y).inv := by
      rw [← comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [eq]
    infer_instance
  constructor
  intro W a b h
  apply Over.OverMorphism.ext
  apply (cancel_epi (prod.map q q).left).mp
  exact congrArg (fun t : X ⨯ X ⟶ W => t.left) h

end Q473.FF1240
