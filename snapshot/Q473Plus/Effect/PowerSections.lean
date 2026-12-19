import Q473Plus.Effect.PowerNonzero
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
theorem power_sections (cover : iSup U = ⊤) {d m : ℕ} (i : J)
    (s : Γ(linePower D m,⊤)) (nz : s ≠ 0) (w : Fin d → Γ(linePower D m,⊤))
    (z : Fin d → X.functionField)
    (ratio : ∀ (a : Γ(X,U i)) (b : Fin d → Γ(X,U i)),
      (linePower D m).presheaf.map (homOfLE le_top).op s =
        a • frameOfIso _ _ (powerTriv D _ (f i) m) →
      (∀ q, (linePower D m).presheaf.map (homOfLE le_top).op (w q) =
        b q • frameOfIso _ _ (powerTriv D _ (f i) m)) →
      ∀ q, z q = X.germToFunctionField (U i) (b q) / (X.germToFunctionField (U i) a : X.functionField)) :
    letI := baseField π
    ∃ u : X.functionField, u ≠ 0 ∧
      (∀ k, u * (t k : X.functionField)^m ∈ imageRing π (U k)) ∧
      ∀ k q, u * z q * (t k : X.functionField)^m ∈ imageRing π (U k) := by
  obtain ⟨a,ha⟩ := local_coefficient _ _ (powerTriv D _ (f i) m) s
  choose b hb using fun q => local_coefficient _ _ (powerTriv D _ (f i) m) (w q)
  have hn := power_nonzero D U f hp t norm cover m s nz i a ha
  rw [funext (ratio a b ha hb)]
  exact ⟨_,power_forms π D U f hp t norm i s w a b hn ha hb⟩
end
end Q473Plus.Effect.Payload
