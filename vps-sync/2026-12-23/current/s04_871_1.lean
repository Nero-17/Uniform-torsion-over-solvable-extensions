import Q473Plus.Effect.GeneralTypeEquation
import Q473Plus.Effect.FixedCanonical
import Q473Plus.Effect.AuxiliaryScan
import Q473Plus.Effect.TupleCoordinateTest

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 1800 in
theorem canonicalAuxiliaryScan871
    {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] [DecidableEq J]
    {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] [IsProper π]
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (D : X.Modules) (can : fixedCanonical π D)
    (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i)) (cover : iSup U = ⊤)
    (idx : J → live g) (sub : ∀ i, U i ≤ projectiveOpen g (idx i))
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
    (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))
    (refs : SchemeReferences) {d : ℕ} (dim : topologicalKrullDim X = d)
    (hd : 0 < d) (general : ratioDimension π D = d) (j₀ : J) :
    letI := baseField π
    let A := fun i => imageRing π (U i)
    let h := fun i => pivots g (idx i)
    fixedCanonical π D ∧ bigLine π D ∧
    ∃ valid : ∃ a : ℕ, 0 < a ∧ ∃ y ∈ chartSpace A h t (-1,a), y ≠ 0,
      ∀ (enum : ∀ j, ℕ → A j) (onto : ∀ j, Function.Surjective (enum j)),
      let r := (auxiliaryScan A h t enum onto j₀ valid).val
      0 < r.1 ∧ r.2.1 ≠ 0 ∧ r.2.1 ∈ chartSpace A h t (-1,r.1) ∧
      ∀ i, U i ≤ projectiveOpen g (idx i) ∧
        r.2.1 * chartFactor h t (-1,r.1) i = (r.2.2 i : X.functionField) := by
  letI := baseField π
  let A := fun i => imageRing π (U i)
  let h := fun i => pivots g (idx i)
  let e := Fintype.equivFin J
  let H := fun q => (h (e.symm q) : X.functionField)⁻¹
  have pivot : ∀ i, ∃ q, H q = (h i : X.functionField)⁻¹ := by
    intro i
    exact ⟨e i, by simp [H]⟩
  obtain ⟨big,valid,_⟩ := smooth_inputs π D U f hp t norm refs cover j₀ dim hd general h H pivot aff
  refine ⟨can,big,valid,?_⟩
  intro enum onto
  let r := auxiliaryScan A h t enum onto j₀ valid
  have compat : ∀ i, r.val.2.1 * chartFactor h t (-1,r.val.1) i =
      (r.val.2.2 i : X.functionField) := by
    obtain ⟨s,hs⟩ := r.property.2.1
    rw [← hs]
    intro i
    rfl
  refine ⟨r.property.1, (tuple_ne_zero_iff A h t _ _ compat).mp r.property.2.2,
    ?_, fun i => ⟨sub i,compat i⟩⟩
  intro i
  rw [compat i]
  exact (r.val.2.2 i).property

#print axioms canonicalAuxiliaryScan871
end
end Q473Plus.Effect.Payload
