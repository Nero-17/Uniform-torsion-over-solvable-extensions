import Q473Plus.Effect.TranslationLaws
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables.StandardChart
theorem addition_translations {Ω A : Type} [Field Ω] [IsAlgClosed Ω] [AddCommGroup A]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of Ω))
    [LocallyOfFiniteType f] [IsSeparated f] [IsReduced X]
    (point : A ≃ {p : Spec (CommRingCat.of Ω) ⟶ X // p ≫ f = 𝟙 _})
    (add : pullback f f ⟶ X) (base : add ≫ f = pullback.snd f f ≫ f)
    (law : ∀ a b, pullback.lift (point a).val (point b).val
      ((point a).property.trans (point b).property.symm) ≫ add = (point (a+b)).val) :
    ∃ t : A → (X ⟶ X), t 0 = 𝟙 _ ∧ (∀ a b, t a ≫ t b = t (a+b)) ∧
      ∀ a b, (point b).val ≫ t a = (point (a+b)).val := by
  let j : A → (X ⟶ pullback f f) := fun a =>
    pullback.lift (f ≫ (point a).val) (𝟙 X) (by rw [Category.assoc,(point a).property,Category.comp_id,Category.id_comp])
  let t := fun a => j a ≫ add
  have hb (a : A) : t a ≫ f = f := by
    dsimp [t,j]
    rw [Category.assoc,base,pullback.lift_snd_assoc,Category.id_comp]
  have act (a b : A) : (point b).val ≫ t a = (point (a+b)).val := by
    rw [← law]
    dsimp only [t]
    rw [← Category.assoc]
    apply congrArg (fun g => g ≫ add)
    apply pullback.hom_ext
    · dsimp only [j]
      rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,← Category.assoc,(point b).property,Category.id_comp]
    · simp [j]
  exact ⟨t,(translation_laws f point t hb act).1,(translation_laws f point t hb act).2,act⟩
end Q473Plus.Effect.RankTables.StandardChart
