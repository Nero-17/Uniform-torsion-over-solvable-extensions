import Q473Plus.Effect.ErasedPaddedChartEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem auxiliary_exists [Finite J] (cover : iSup U = ⊤) {d m l : ℕ} (i : J)
    (s : Γ(linePower D m,⊤)) (nz : s ≠ 0) (w : Fin d → Γ(linePower D m,⊤))
    (z : Fin d → X.functionField)
    (ratio : ∀ q, (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial (w q) =
      z q • (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial s)
    (hm : 0 < m) (h : J → X.functionFieldˣ) (H : Fin l → X.functionField)
    (pivot : ∀ k, ∃ q, H q = (h k : X.functionField)⁻¹) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    (∀ k, IsIntegrallyClosed (A k)) → (∀ k, IsFractionRing (A k) X.functionField) →
    IsTranscendenceBasis K z →
    ∃ a : ℕ, 0 < a ∧ ∃ y ∈ chartSpace A h t (-1,a), y ≠ 0 := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  dsimp only
  intro normal frac hz
  letI : ∀ k, IsIntegrallyClosed (A k) := normal
  letI : ∀ k, IsFractionRing (A k) X.functionField := frac
  obtain ⟨u,hu,can,forms⟩ := generic_forms π D U f hp t norm cover i s nz w z ratio
  obtain ⟨j,hj⟩ := pivot i
  have ne : H j ≠ 0 := by rw [hj];exact inv_ne_zero (h i).ne_zero
  obtain ⟨a,ha,y,hy,reg⟩ := big_section z hz u hu hm H j ne A (fun k => (t k : X.functionField)) can forms
  exact ⟨a,ha,y,chart_extend A h t H pivot a y reg,hy⟩
end
end Q473Plus.Effect.Payload
