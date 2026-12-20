import AtlasSectionFrame
import Q473Plus.Effect.ChooseFactors
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2500000
theorem atlas_frame_normalize_of_iso {X : Scheme.{0}} [IsIntegral X] {J : Type}
    (U : J → X.Opens) (D : X.Modules)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (hp : ∀ i, genericPoint X ∈ U i) (i : J) (h : J → X.functionFieldˣ) :
    ∃ t : J → X.functionFieldˣ, ∀ j k,
      chartFactor h t (0,1) j • D.presheaf.germ _ _ (hp j) (frameOfIso D (U j) (f j)) =
      chartFactor h t (0,1) k • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)) := by
  apply atlas_frame_normalize U D f hp i h
  intro j
  have gen := frame_spans D (frameOfIso D (U i) (f i))
    (iso_local_frame D _ (f i)) (genericPoint X) (hp i)
  unfold spansAt at gen
  have mem : D.presheaf.germ _ _ (hp j) (frameOfIso D (U j) (f j)) ∈
      Submodule.span (X.presheaf.stalk (genericPoint X))
        ({D.presheaf.germ _ _ (hp i) (frameOfIso D (U i) (f i))} :
          Set (stalkSpace D (genericPoint X))) := by rw [gen]; trivial
  exact Submodule.mem_span_singleton.mp mem
#print axioms atlas_frame_normalize_of_iso
end Q473Plus.Effect.Payload
