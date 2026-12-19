import Q473.PolarBridge.LevelRational
import Q473.PolarBridge.FourNatural

noncomputable section
namespace Q473.PolarBridge.TorsionEmbedding

open Q473.Variety Q473.Main
variable {K : Type} [Field K] {X : AbelianVariety K}
    {T : Type} [AddCommGroup T] {u : ℕ} [Module (ZMod (3 ^ u)) T]
    (D : TorsionEmbedding X u T) (F : IntermediateField K (AlgebraicClosure K))

/-- A complete level marking over the division field, with specified
image after base change to geometric points. -/
def RationalMark (α : LevelFour T ≃+ LevelFour T) : Prop :=
  ∃ β : LevelFour T ≃+
    LevelFour ↥(division (X.fieldPoints (D.fieldOverBase F)) (3 ^ u)),
    ∀ z, FourNatural.map ((X.toGeometric (D.fieldOverBase F)).comp
      (division (X.fieldPoints (D.fieldOverBase F)) (3 ^ u)).subtype) (β z) =
        D.fourEmbedding (α z)

theorem rationalMark (α : LevelFour T ≃+ LevelFour T) : D.RationalMark F α := by
  let pair := (D.marking F).prodCongr (D.marking F)
  refine ⟨α.trans (pair.prodCongr pair), fun z => ?_⟩
  exact Prod.ext (Prod.ext (D.marking_spec F (α z).1.1) (D.marking_spec F (α z).1.2))
    (Prod.ext (D.marking_spec F (α z).2.1) (D.marking_spec F (α z).2.2))

end Q473.PolarBridge.TorsionEmbedding
end
