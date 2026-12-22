import Q473Plus.Effect.GenericPowerFrame
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem regular_power_frame (i : J) (m : ℕ) :
    letI := baseField π
    ∃ e : stalkSpace (linePower D m) (genericPoint X) ≃ₗ[X.functionField] X.functionField,
      ∀ (s : Γ(linePower D m,⊤)) (j : J),
        e (genericValue (linePower D m) s) * (t j : X.functionField)^m ∈ imageRing π (U j) := by
  letI := baseField π
  let v := genericFrame (linePower D m) (U i) (hp i) (powerTriv D _ (f i) m)
  let u := (t i ^ m)⁻¹
  refine ⟨v.symm.trans (LinearEquiv.smulOfUnit u),?_⟩
  intro s j
  obtain ⟨a,ha⟩ := local_coefficient _ _ (powerTriv D _ (f i) m) s
  have e : genericValue (linePower D m) s = v (X.germToFunctionField (U i) a) :=
    coefficient_at_generic _ _ (powerTriv D _ (f i) m) (hp i) s a ha
  rw [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change (↑u : X.functionField) * X.germToFunctionField (U i) a * _ ∈ _
  have h := power_regular π D U f hp t norm m s i a ha j
  rw [div_eq_mul_inv,mul_comm (X.germToFunctionField (U i) a)] at h
  simpa [u] using h
end Q473Plus.Effect.Payload
