import Q473Plus.Effect.LevelConjugation

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem fixed_rosati_conjugation {K E : Type} [Field K] [Ring E] [StarRing E]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    {D : Type} (polar : X.Points ≃ D)
    (action : Field.absoluteGaloisGroup K → D → D) (dual : E → D → D)
    (fixed : ∀ a x, polar (a • x) = action a (polar x))
    (natural : ∀ a f z, dual (realConjugation X identify a f) (action a z) =
      action a (dual f z))
    (adj : ∀ f x, polar ((identify (star f)).val x) = dual f (polar x))
    (a : Field.absoluteGaloisGroup K) (f : E) :
    realConjugation X identify a (star f) = star (realConjugation X identify a f) := by
  apply identify.injective
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (MulAction.surjective a :
    Function.Surjective (fun y : X.Points => a • y)) x
  apply polar.injective
  exact (congrArg polar (realConjugation_apply X identify a (star f) y)).trans
    ((fixed a ((identify (star f)).val y)).trans
    ((congrArg (action a) (adj f y)).trans
    ((natural a f (polar y)).symm.trans
    ((congrArg (dual (realConjugation X identify a f)) (fixed a y).symm).trans
    (adj (realConjugation X identify a f) (a • y)).symm))))

end Q473Plus.Effect.RankTables
