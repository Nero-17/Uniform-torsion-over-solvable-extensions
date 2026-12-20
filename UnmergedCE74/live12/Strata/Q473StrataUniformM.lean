import Q473StrataSameK
import AtlasSourceIntegral
import CommonSmoothOpen
import SearchOpenTransfer

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem shrinkGeometricFamilyFibres {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    [Smooth a.family.π] [GeometricallyIntegral a.family.π] :
    ∃ (V : a.family.B.Opens) (b : Ranked k) (c : Smaller rank a),
      Nonempty V ∧ IsAffineOpen V ∧ b.family = a.family.rebase V.ι ∧
      b.r = a.r ∧ b.d = a.d ∧ AtlasRegular b ∧ Smooth b.family.t ∧
      Smooth b.family.π ∧ GeometricallyIntegral b.family.π ∧
      (∀ (L : Type) [Field L] (x : Spec (CommRingCat.of L) ⟶ b.family.B),
        IsIntegral (CategoryTheory.Limits.pullback x b.family.π)) ∧ Smooth (b.family.π ≫ b.family.t) ∧
      topologicalKrullDim ↥((V : Set ↥a.family.B)ᶜ) < D ∧
      c.val.family = a.family.closedRebase ⟨(V : Set ↥a.family.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      AtlasLocal c.val := by
  obtain ⟨V,b,c,nv,aff,eq,hr,hd,reg,st,sp,sm,drop,ec,hc⟩ :=
    shrinkSmoothFamilyBase a ha dim lt
  have gi : GeometricallyIntegral b.family.π := by
    rw [eq]
    exact inferInstanceAs (GeometricallyIntegral (CategoryTheory.Limits.pullback.fst V.ι a.family.π))
  refine ⟨V,b,c,nv,aff,eq,hr,hd,reg,st,sp,gi,?_,sm,drop,ec,hc⟩
  intro L fld x
  letI := gi
  exact GeometricallyIntegral.isIntegral_of_subsingleton
    (f := CategoryTheory.Limits.pullback.fst x b.family.π)

#print axioms shrinkGeometricFamilyFibres
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
