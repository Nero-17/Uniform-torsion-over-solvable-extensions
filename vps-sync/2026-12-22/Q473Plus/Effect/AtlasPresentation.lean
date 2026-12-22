import Q473Plus.Effect.ProjectiveExactSystem
import Q473Plus.Effect.ActualPresentation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] [Fintype J] [Encodable J]
  (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (aff : ∀ i, IsAffineOpen (U i))

theorem transport_frames (D : X.Modules) (V : J → X.Opens) (eq : V = U)
    (p : X) (hp : ∀ i, p ∈ U i) (hv : ∀ i, p ∈ V i)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _) :
    ∃ k : ∀ i, SheafOfModules.over D (V i) ≅ SheafOfModules.unit _,
      ∀ i, D.presheaf.germ _ p (hv i) (frameOfIso D (V i) (k i)) =
        D.presheaf.germ _ p (hp i) (frameOfIso D (U i) (f i)) := by
  subst V
  exact ⟨f,fun _ => rfl⟩

theorem atlas_presentation {l b : ℕ} (h t : J → X.functionFieldˣ)
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor h t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor h t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) (i : J) (c : ℕ) :
    letI := baseField π
    let A := fun j => imageRing π (U j)
    let j := atlasMap π U aff
    ∀ (H : Fin l → X.functionField × (∀ j, A j)) (T : J → X.functionField × (∀ j, A j)),
    (∀ i, H i ∈ tupleSpace A h t (1,0)) →
    (∀ i, T i ∈ tupleSpace A h t (b,-1)) →
    (∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹) →
    (∀ j, IsUnit ((T j).2 j)) →
    ∃ (B : ChartSystem (j i) (posCoords A H i b c))
      (C : ChartSystem (j i) (negCoords A H T i c)),
      Nonempty (tensorLine D C.M ≅ B.M) ∧ isLineModule B.M ∧ isLineModule C.M ∧
      (∀ x : X, ∃ k, spansAt B.M (B.s k) x trivial) ∧
      (∀ x : X, ∃ k, spansAt C.M (C.s k) x trivial) := by
  letI := baseField π
  let A := fun j => imageRing π (U j)
  let j := atlasMap π U aff
  dsimp only
  intro H T hh ht pivot units
  obtain ⟨k,hk⟩ := transport_frames U D (tupleOpen A j) (funext (atlas_range π U aff))
    (genericPoint X) hp (atlas_generic π U aff) f
  refine actual_presentation A h t j H T hh ht pivot units c (atlas_cover π U aff cover)
    (genericPoint X) (atlas_generic π U aff) (RingEquiv.refl _) (atlas_value π U aff) D k ?_ i
  intro a d
  rw [hk,hk]
  exact norm a d
end
end Q473Plus.Effect.Payload
