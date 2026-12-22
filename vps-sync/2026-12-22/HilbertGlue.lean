import Mathlib.AlgebraicGeometry.Gluing

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

theorem hilbert_glue_over {X Y S : Scheme.{u}} (U : X.OpenCover.{v})
    (p : X ⟶ S) (q : Y ⟶ S) (f : ∀ i, U.X i ⟶ Y)
    (compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i =
      pullback.snd (U.f i) (U.f j) ≫ f j)
    (over : ∀ i, f i ≫ q = U.f i ≫ p) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p := by
  refine ⟨U.glueMorphisms f compat, ⟨U.ι_glueMorphisms f compat, ?_⟩, ?_⟩
  · apply U.hom_ext
    intro i
    rw [← Category.assoc, U.ι_glueMorphisms f compat i, over i]
  · intro g hg
    apply U.hom_ext
    intro i
    exact (hg.1 i).trans (U.ι_glueMorphisms f compat i).symm

end Q473Plus.Effect.Payload
