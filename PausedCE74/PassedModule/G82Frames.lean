import CMark

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem fourth_level_frames_fixed_1395 (B : BinaryProduct X X)
    (P : BinaryProduct B.variety B.variety) (u : ℕ)
    {H G : Type} [AddCommGroup H] [AddCommGroup G]
    (d : ↥(division P.variety.Points (3 ^ u)) ≃+ G × G)
    (α β : H ≃+ G × G) (σ : Field.absoluteGaloisGroup K) :
    (∀ w, σ • (d.symm (α w)).val = (d.symm (α w)).val) ↔
    (∀ w, σ • (d.symm (β w)).val = (d.symm (β w)).val) :=
  (cMark_common_field B P (3 ^ u) (α.trans d.symm) σ).symm.trans
    (cMark_common_field B P (3 ^ u) (β.trans d.symm) σ)

end Q473Plus.Effect.RankTables
