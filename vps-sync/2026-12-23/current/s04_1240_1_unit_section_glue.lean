import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.UnitSectionGlue

universe u v

theorem glue {A S : Scheme.{u}} (p : A ⟶ S) (U : Scheme.OpenCover.{v} S)
    (s : ∀ i, U.X i ⟶ pullback p (U.f i))
    (hs : ∀ i, s i ≫ pullback.snd p (U.f i) = 𝟙 (U.X i))
    (compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ s i ≫ pullback.fst p (U.f i) =
      pullback.snd (U.f i) (U.f j) ≫ s j ≫ pullback.fst p (U.f j)) :
    ∃! e : S ⟶ A, ∃ he : e ≫ p = 𝟙 S, ∀ i,
      pullback.lift (U.f i ≫ e) (𝟙 (U.X i))
        (show (U.f i ≫ e) ≫ p = 𝟙 (U.X i) ≫ U.f i by
          rw [Category.assoc, he, Category.comp_id, Category.id_comp]) = s i := by
  let t : ∀ i, U.X i ⟶ A := fun i => s i ≫ pullback.fst p (U.f i)
  let e := U.glueMorphisms t compat
  have local_eq (i : U.I₀) : U.f i ≫ e = s i ≫ pullback.fst p (U.f i) :=
    U.ι_glueMorphisms t compat i
  have he : e ≫ p = 𝟙 S := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc, local_eq, Category.assoc, pullback.condition,
      ← Category.assoc, hs, Category.id_comp, Category.comp_id]
  refine ⟨e, ⟨he, ?_⟩, ?_⟩
  · intro i
    apply pullback.hom_ext
    · rw [pullback.lift_fst, local_eq]
    · rw [pullback.lift_snd, hs]
  · rintro e' ⟨he', h⟩
    apply U.hom_ext
    intro i
    have eq := congrArg (fun f : U.X i ⟶ pullback p (U.f i) =>
      f ≫ pullback.fst p (U.f i)) (h i)
    rw [local_eq]
    simpa only [pullback.lift_fst] using eq

end Q473.UnitSectionGlue
