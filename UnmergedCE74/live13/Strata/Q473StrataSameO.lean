import Q473StrataSameN

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem twoOpenRelativeDimension {k : Type} [Field k] (a b z : Ranked k)
    (U : a.family.B.Opens) (e : b.family = a.family.rebase U.ι)
    (V : b.family.B.Opens) (ez : z.family = b.family.rebase V.ι) (m : ℕ) :
    SmoothOfRelativeDimension m z.family.π ↔
      SmoothOfRelativeDimension m
        (a.family.rebase (V.ι ≫ eqToHom (congrArg GeometricFamily.B e) ≫ U.ι)).π := by
  obtain ⟨i,hi,_⟩ := twoOpenRebaseIso a.family U b.family e V
  rw [ez, ← hi]
  exact MorphismProperty.cancel_left_of_respectsIso
    (P := fun {_ _ : Scheme.{0}} f => SmoothOfRelativeDimension m f) i.hom _

theorem twoOpenRelativeDimensionFromPatch {k : Type} [Field k]
    (a b z : Ranked k) (U : a.family.B.Opens)
    (e : b.family = a.family.rebase U.ι) (V : b.family.B.Opens)
    (ez : z.family = b.family.rebase V.ι) (m : ℕ)
    (smooth : SmoothOfRelativeDimension m (a.family.rebase U.ι).π) :
    SmoothOfRelativeDimension m z.family.π ∧
      SmoothOfRelativeDimension m
        (a.family.rebase (V.ι ≫ eqToHom (congrArg GeometricFamily.B e) ≫ U.ι)).π := by
  have sb : SmoothOfRelativeDimension m b.family.π := by rw [e]; exact smooth
  have sz : SmoothOfRelativeDimension m z.family.π := by
    rw [ez]
    exact inferInstanceAs (SmoothOfRelativeDimension m (pullback.fst V.ι b.family.π))
  exact ⟨sz,(twoOpenRelativeDimension a b z U e V ez m).mp sz⟩

#print axioms twoOpenRelativeDimensionFromPatch
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

