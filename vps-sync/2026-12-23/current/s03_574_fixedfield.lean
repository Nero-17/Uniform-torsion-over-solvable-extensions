import Mathlib

namespace Q473.FixedField574

theorem fixedField_comap {F E J : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (f : (E ≃ₐ[F] E) →* J) (hf : Continuous f) (U : OpenSubgroup J) :
    let H := U.toSubgroup.comap f
    let K := IntermediateField.fixedField H
    IsOpen (H : Set (E ≃ₐ[F] E)) ∧ IsClosed (H : Set (E ≃ₐ[F] E)) ∧
      FiniteDimensional F K ∧ K.fixingSubgroup = H := by
  intro H K
  have ho : IsOpen (H : Set (E ≃ₐ[F] E)) := U.isOpen.preimage hf
  have hc : IsClosed (H : Set (E ≃ₐ[F] E)) := U.isClosed.preimage hf
  let D : ClosedSubgroup (E ≃ₐ[F] E) := ⟨H, hc⟩
  have he : K.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField D
  refine ⟨ho, hc, (InfiniteGalois.isOpen_iff_finite K).mp ?_, he⟩
  rw [he]
  exact ho

end Q473.FixedField574
