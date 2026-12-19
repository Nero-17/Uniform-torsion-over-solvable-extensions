import Q473.PolarBridge.FinitePolarIso
import Q473.PolarBridge.StandardGeometry

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Q473.CountBridge AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K] {X : AbelianVariety K}
    {T : Type} [AddCommGroup T] {u : ℕ}

def pointRepresentation (X : AbelianVariety K) :
    ↥(geometricEndRing X) →+* Module.End ℤ X.Points where
  toFun f := f.val.toIntLinearMap
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

abbrev fourPoints (X : AbelianVariety K) := Betti.fourAction (pointRepresentation X)

theorem fourPoints_injective (X : AbelianVariety K) : Function.Injective (fourPoints X) :=
  Betti.fourAction_injective _ fun _ _ h => Subtype.ext (AddMonoidHom.ext fun x =>
    DFunLike.congr_fun h x)

namespace TorsionEmbedding

variable (D : TorsionEmbedding X u T)

def fourEmbedding : LevelFour T →+ LevelFour X.Points :=
  (D.emb.prodMap D.emb).prodMap (D.emb.prodMap D.emb)

theorem fourEmbedding_apply (x : LevelFour T) :
    D.fourEmbedding x = ((D.emb x.1.1, D.emb x.1.2), (D.emb x.2.1, D.emb x.2.2)) := rfl

theorem fourEmbedding_injective : Function.Injective D.fourEmbedding := by
  intro x y h
  exact Prod.ext (Prod.ext (D.injective (congrArg (fun t => t.1.1) h))
    (D.injective (congrArg (fun t => t.1.2) h)))
    (Prod.ext (D.injective (congrArg (fun t => t.2.1) h))
      (D.injective (congrArg (fun t => t.2.2) h)))

theorem fourEmbedding_action (A : FourMatrix ↥(geometricEndRing X)) (x : LevelFour T) :
    letI := D.geometricModule
    D.fourEmbedding (torsionOperator A x) = fourPoints X A (D.fourEmbedding x) := by
  let _ := D.geometricModule
  rw [fourPoints, Betti.fourAction_apply]
  simp only [fourEmbedding_apply, torsionOperator, ActualTorsion.pairMul,
    Prod.fst_add, Prod.snd_add, map_add, D.geomCompatible]
  rfl

end TorsionEmbedding

variable {F : IntermediateField K (AlgebraicClosure K)} [StarRing ↥(geometricEndRing X)]

/-- Equality of moduli points supplies mutually inverse maps on geometric
points, with the polarization pulled back and actual torsion points matched. -/
def GeometricFrameIso (D : TorsionEmbedding X u T)
    (H J : FourMatrix ↥(fixedEndRing X F))
    (α β : LevelFour T ≃+ LevelFour T) : Prop :=
  ∃ f g : FourMatrix ↥(geometricEndRing X),
    Function.LeftInverse (fourPoints X g) (fourPoints X f) ∧
    Function.RightInverse (fourPoints X g) (fourPoints X f) ∧
    (∀ x, fourPoints X (star f * fieldMatrixMap X F J * f) x =
      fourPoints X (fieldMatrixMap X F H) x) ∧
    ∀ z, fourPoints X f (D.fourEmbedding (α z)) = D.fourEmbedding (β z)

theorem GeometricFrameIso.polarIso {D : TorsionEmbedding X u T}
    {H J : FourMatrix ↥(fixedEndRing X F)} {α β : LevelFour T ≃+ LevelFour T}
    (h : GeometricFrameIso D H J α β) :
    letI := D.geometricModule
    ∃ f : PolarIso H J, ∀ z, torsionOperator f.val.val (α z) = β z := by
  let _ := D.geometricModule
  obtain ⟨f, g, hgf, hfg, he, hm⟩ := h
  have fg : f * g = 1 := by
    apply fourPoints_injective X
    rw [map_mul, map_one]
    exact LinearMap.ext hfg
  have gf : g * f = 1 := by
    apply fourPoints_injective X
    rw [map_mul, map_one]
    exact LinearMap.ext hgf
  refine ⟨⟨⟨f, g, fg, gf⟩, fourPoints_injective X (LinearMap.ext he)⟩, fun z => ?_⟩
  apply D.fourEmbedding_injective
  exact (D.fourEmbedding_action f (α z)).trans (hm z)

end Q473.PolarBridge
end
