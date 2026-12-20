import Q473Plus.Effect.GenericCancel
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
theorem generic_forms (cover : iSup U = ⊤) {d m : ℕ} (i : J)
    (s : Γ(linePower D m,⊤)) (nz : s ≠ 0) (w : Fin d → Γ(linePower D m,⊤))
    (z : Fin d → X.functionField)
    (ratio : ∀ q, (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial (w q) =
      z q • (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial s) :
    letI := baseField π
    ∃ u : X.functionField, u ≠ 0 ∧
      (∀ k, u * (t k : X.functionField)^m ∈ imageRing π (U k)) ∧
      ∀ k q, u * z q * (t k : X.functionField)^m ∈ imageRing π (U k) := by
  refine power_sections π D U f hp t norm cover i s nz w z ?_
  intro a b ha hb q
  have hn := power_nonzero D U f hp t norm cover m s nz i a ha
  have ne : (X.germToFunctionField (U i) a : X.functionField) ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective (U i))).mpr hn
  apply (eq_div_iff ne).mpr
  apply generic_cancel _ _ (powerTriv D _ (f i) m) (hp i)
  have eq := ratio q
  rw [coefficient_at_generic _ _ _ (hp i) _ (b q) (hb q),
    coefficient_at_generic _ _ _ (hp i) _ a ha,smul_smul] at eq
  exact eq.symm
end
end Q473Plus.Effect.Payload
