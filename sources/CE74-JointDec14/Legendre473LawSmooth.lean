import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.Variety.Law

theorem prod_smooth {K : Type} [Field K] (X Y : Over (Spec (.of K)))
    [Smooth X.hom] [Smooth Y.hom] : Smooth (Limits.prod X Y).hom := by
  rw [← Over.w (Limits.prod.fst : Limits.prod X Y ⟶ X),
    ← Over.prodLeftIsoPullback_hom_fst X Y]
  infer_instance

end Q473.Variety.Law
