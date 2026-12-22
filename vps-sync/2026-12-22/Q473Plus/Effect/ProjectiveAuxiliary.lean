import Q473Plus.Effect.SchemeCitations

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem projective_auxiliary {X : Scheme.{0}} [IsIntegral X] {K J : Type}
    [Field K] [Finite J] (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] [IsProper π]
    (refs : SchemeCitations) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i)) (cover : iSup U = ⊤)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (hp : ∀ i, genericPoint X ∈ U i) (h t : J → X.functionFieldˣ)
    (norm : ∀ i k, chartFactor h t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor h t (0,1) k • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))
    {d l : ℕ} (dim : topologicalKrullDim X = d) (hd : 0 < d) (general : ratioDimension π D = d)
    (H : Fin l → X.functionField) (pivot : ∀ k, ∃ q, H q = (h k : X.functionField)⁻¹) :
    letI := baseField π
    ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace (fun k => imageRing π (U k)) h t (-1,a), s ≠ 0 := by
  have mem : genericPoint X ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i,_⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  simp only [chartFactor, zpow_zero, zpow_one, one_mul] at norm
  exact (smooth_inputs π D U f hp t norm (scheme_references refs) cover i dim hd general
    h H pivot aff).2.1

end Q473Plus.Effect.Payload
