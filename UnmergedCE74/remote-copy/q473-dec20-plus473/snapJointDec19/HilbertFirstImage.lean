import HilbertChartRecovery
import HilbertLineMinor
import HilbertLineRepresentative

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem firstLines_image {K L : Type} [Field K] [Field L] [Algebra K L]
    {X P : Scheme.{0}} {p : X ⟶ Spec (.of K)} {m : ℕ}
    (U : X.OpenCover.{0}) (g : X ⟶ P) (hg : Mono (prod.lift p g))
    (v : markedPoints p L → Fin m → L) (hv : ∀ x, v x ≠ 0)
    (realize : Submodule L (Fin m → L) → Option (Spec (.of L) ⟶ P))
    (geom : ∀ x, realize (Submodule.span L {v x}) = some (x.val ≫ g))
    (faithful : ∀ a b : Fin m → L, ∀ z : Spec (.of L) ⟶ P,
      realize (Submodule.span L {a}) = some z →
      realize (Submodule.span L {b}) = some z →
      Submodule.span L {a} = Submodule.span L {b})
    {test : (Fin m → L) → Prop}
    (unit : ∀ x, test x → FirstUnit x)
    (defined : ∀ x, test x → (realize (Submodule.span L {x})).isSome = true)
    (fibre : ∀ x, test x → ∀ t, realize (Submodule.span L {x}) = some t →
      IsIso (pullback.snd (prod.lift p g)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) t))) :
    ∀ x, test x → ∃ y, (firstLines U g hg v hv realize geom).encode y = x := by
  let w := firstLines U g hg v hv realize geom
  refine w.image_firstUnit (fun y => (firstCoordinate _ (hv y)).choose_spec.2)
    unit (w.chartRecovery defined fibre) ?_
  intro x _ y h
  exact ofLines_minor U g hg v (fun z => (firstCoordinate _ (hv z)).choose)
    (fun z => (firstCoordinate _ (hv z)).choose_spec.1) realize geom faithful x y h

end Q473Plus.Effect.Payload.HilbertParameterCode
