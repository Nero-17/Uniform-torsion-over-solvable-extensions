import CommonSection
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 2500000
theorem atlas_frame_normalize {X : Scheme.{0}} [IsIntegral X] {J : Type}
    (U : J → X.Opens) (D : X.Modules)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (hp : ∀ i, genericPoint X ∈ U i) (i : J) (h : J → X.functionFieldˣ)
    (basis : ∀ j, ∃ a : X.functionField, a • D.presheaf.germ _ _ (hp i)
      (frameOfIso D (U i) (f i)) = D.presheaf.germ _ _ (hp j)
        (frameOfIso D (U j) (f j))) :
    ∃ t : J → X.functionFieldˣ, ∀ j k,
      chartFactor h t (0,1) j • D.presheaf.germ _ _ (hp j) (frameOfIso D (U j) (f j)) =
      chartFactor h t (0,1) k • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)) := by
  choose a ha using basis
  have hn : ∀ j, a j ≠ 0 := by
    intro j hj
    have eq := ha j
    rw [hj, zero_smul] at eq
    exact (frame_germ_ne _ _ _ _) eq.symm
  let t := fun j => Units.mk0 (a j) (hn j)
  refine ⟨fun j => (t j)⁻¹, ?_⟩
  intro j k
  rw [← ha j, ← ha k, smul_smul, smul_smul]
  simp [chartFactor, t, hn]
#print axioms atlas_frame_normalize
end Q473Plus.Effect.Payload
