import HilbertGlobalData
import HilbertUniversalPull

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
set_option maxHeartbeats 1500000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    {r : ℕ}

include sections in
noncomputable def chartFrameOfGlobal
    (frame : ∀ y : markedPoints q L, V (pullback u y.val) ≃ₗ[L] (Fin r → L))
    (a : hilbertChartPoints U p L) :
    V (pullback (pullback.snd u (H.maps U p families a.1)) a.2.val) ≃ₗ[L] (Fin r → L) :=
  (sections (Classical.choose (H.universalChartFibre u U p families a))).symm.trans
    (frame (H.classify _ (H.fibre (families a.1) a.2)))

include sections in
noncomputable def chartFrameOfDimension
    [∀ y : markedPoints q L, FiniteDimensional L (V (pullback u y.val))]
    (dim : ∀ y : markedPoints q L, Module.finrank L (V (pullback u y.val)) = r)
    (a : hilbertChartPoints U p L) :
    V (pullback (pullback.snd u (H.maps U p families a.1)) a.2.val) ≃ₗ[L] (Fin r → L) :=
  H.chartFrameOfGlobal u U p families V sections
    (fun y => (Module.finBasisOfFinrankEq L (V (pullback u y.val)) (dim y)).equivFun) a

end Q473Plus.Effect.Payload.FineHilbertRepresentation
