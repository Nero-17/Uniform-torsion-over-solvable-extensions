import Q473Plus.Effect.BigOfRatios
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

theorem power_line (cover : iSup U = ⊤) (n : ℕ)
    (triv : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _) :
    isLineModule (linePower D n) := by
  intro x
  have hx : x ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨_,hi,⟨powerTriv D _ (triv i) n⟩⟩

include norm in
theorem ratio_inputs [Finite J] (cover : iSup U = ⊤) {d m l : ℕ} (i : J)
    (dim : topologicalKrullDim X = d) (hd : 0 < d) (hm : 0 < m)
    (finite : ∀ M : X.Modules, isLineModule M →
      letI := globalScalars π M
      FiniteDimensional K Γ(M,⊤))
    (s : Γ(linePower D m,⊤)) (nz : s ≠ 0) (w : Fin d → Γ(linePower D m,⊤))
    (z : Fin d → X.functionField)
    (ratio : ∀ q, (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial (w q) =
      z q • (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial s)
    (h : J → X.functionFieldˣ) (H : Fin l → X.functionField)
    (pivot : ∀ k, ∃ q, H q = (h k : X.functionField)⁻¹)
    (aff : ∀ k, IsAffineOpen (U k)) [∀ k, IsIntegrallyClosed Γ(X,U k)] :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    IsTranscendenceBasis K z → bigLine π D ∧
    ∃ a : ℕ, 0 < a ∧ ∃ y ∈ chartSpace A h t (-1,a), y ≠ 0 := by
  letI := baseField π
  dsimp only
  intro hz
  refine ⟨big_of_ratios π D U f hp t norm cover i dim hd hm
    (fun n => finite _ (power_line D U cover n f)) s nz w z ratio hz.1,?_⟩
  exact auxiliary_exists π D U f hp t norm cover i s nz w z ratio hm h H pivot
    (fun k => image_normal π (U k)) (fun k => image_fraction π (U k) (aff k)) hz
end
end Q473Plus.Effect.Payload
