import Q473.PolarBridge.FourNatural

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K] {X : AbelianVariety K}

/-- A geometric isomorphism of the represented group functor. -/
structure FourthPowerIso (X : AbelianVariety K) where
  app : ∀ (T : Over (Spec (.of K))), (T ⟶ geometricSpec K) →
    LevelFour (X.sections T) ≃+ LevelFour (X.sections T)
  natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : LevelFour (X.sections T)),
    app S (v ≫ p) (FourNatural.map (X.restrict v) x) =
      FourNatural.map (X.restrict v) (app T p x)

namespace FourthPowerIso

variable (f : FourthPowerIso X)

def hom : FourNatural X where
  app S p := (f.app S p).toAddMonoidHom
  natural := f.natural

def inv : FourNatural X where
  app S p := (f.app S p).symm.toAddMonoidHom
  natural := by
    intro S T v p x
    change (f.app S (v ≫ p)).symm (FourNatural.map (X.restrict v) x) =
      FourNatural.map (X.restrict v) ((f.app T p).symm x)
    apply (f.app S (v ≫ p)).injective
    rw [AddEquiv.apply_symm_apply, f.natural, AddEquiv.apply_symm_apply]

theorem left_inverse : Function.LeftInverse (fourPoints X f.inv.matrix)
    (fourPoints X f.hom.matrix) := by
  intro x
  rw [f.hom.matrix_apply, f.inv.matrix_apply]
  exact (f.app (geometricSpec K) (𝟙 _)).symm_apply_apply x

theorem right_inverse : Function.RightInverse (fourPoints X f.inv.matrix)
    (fourPoints X f.hom.matrix) := by
  intro x
  rw [f.inv.matrix_apply, f.hom.matrix_apply]
  exact (f.app (geometricSpec K) (𝟙 _)).apply_symm_apply x

end FourthPowerIso

variable {F : IntermediateField K (AlgebraicClosure K)}
    {T : Type} [AddCommGroup T] {u : ℕ} [StarRing ↥(geometricEndRing X)]

/-- Geometric isomorphism preserving the two polarizations and marked
points. The transpose dual is evaluated after identifying the dual by
the original principal polarization. -/
def NaturalFrameIso (D : TorsionEmbedding X u T)
    (H J : FourMatrix ↥(fixedEndRing X F))
    (α β : LevelFour T ≃+ LevelFour T) : Prop :=
  ∃ f : FourthPowerIso X,
    (∀ x, fourPoints X (star f.hom.matrix)
      (fourPoints X (fieldMatrixMap X F J) (f.hom.points x)) =
        fourPoints X (fieldMatrixMap X F H) x) ∧
    ∀ z, f.hom.points (D.fourEmbedding (α z)) = D.fourEmbedding (β z)

theorem NaturalFrameIso.geometric {D : TorsionEmbedding X u T}
    {H J : FourMatrix ↥(fixedEndRing X F)} {α β : LevelFour T ≃+ LevelFour T}
    (h : NaturalFrameIso D H J α β) : GeometricFrameIso D H J α β := by
  obtain ⟨f, he, hm⟩ := h
  refine ⟨f.hom.matrix, f.inv.matrix, f.left_inverse, f.right_inverse, ?_, ?_⟩
  · intro x
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, f.hom.matrix_apply]
    exact he x
  · intro z
    rw [f.hom.matrix_apply]
    exact hm z

end Q473.PolarBridge
end
