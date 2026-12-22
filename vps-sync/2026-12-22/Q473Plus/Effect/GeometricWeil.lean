import Q473Plus.Effect.RosatiGalois
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {K E : Type} [Field K] [Ring E] [StarRing E]
    (A : AbelianVariety K) (P : BinaryProduct A A)
    (identify : E ≃+* ↥(geometricEndRing P.variety))

theorem perfect_from_geometric
    (data : ∀ u : ℕ, 0 < u →
      let X := P.variety
      let D := ↥(division X.Points (3^u))
      ∃ (W : Type) (pair : D → D → W),
        (∀ y z, (∀ x, pair x y = pair x z) → y = z) ∧
        (∀ a, ∃ twist : W → W, ∀ x y,
          pair (divisionGalois X (3^u) a x) (divisionGalois X (3^u) a y) = twist (pair x y)) ∧
        ∀ (f : E) (x y x' y' : D), x'.val = (identify f).val x.val →
          y'.val = (identify (star f)).val y.val → pair x' y = pair x y') :
    perfectLevels A P identify := by
  intro u hu
  obtain ⟨W,pair,nd,gal,adj⟩ := data u hu
  let t := divisionPair P.points (3^u)
  refine ⟨W,fun x y => pair (t.symm x) (t.symm y),?_,?_,?_⟩
  · intro y z h
    apply t.symm.injective
    apply nd
    intro x
    obtain ⟨v,rfl⟩ := t.symm.surjective x
    exact h v
  · intro a
    obtain ⟨twist,h⟩ := gal a
    refine ⟨twist,?_⟩
    intro x y
    have ht (w) : t.symm (((divisionGalois A (3^u) a).prodCongr (divisionGalois A (3^u) a)) w) =
        divisionGalois P.variety (3^u) a (t.symm w) :=
      Subtype.ext (divisionPair_galois A (3^u) P a w)
    dsimp only
    rw [ht,ht,h]
  · intro f x y
    apply adj f
    · simpa only [AddEquiv.apply_symm_apply] using levelAction_apply P.variety identify t f (t.symm x)
    · simpa only [AddEquiv.apply_symm_apply] using levelAction_apply P.variety identify t (star f) (t.symm y)
end Q473Plus.Effect.RankTables
