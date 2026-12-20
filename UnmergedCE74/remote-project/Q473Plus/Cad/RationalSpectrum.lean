import Q473Plus.Cad.RationalChart
import Q473Plus.Cad.DenseSpectrum
open Set TensorProduct PrimeSpectrum
namespace Q473Plus.Cad
variable {K k X : Type} [Field K] [Field k] [Algebra K k] [TopologicalSpace X]
    (R : Subalgebra K (X → K))
theorem rational_spectrum (op : ∀ r : R, IsOpen {x | r.val x ≠ 0}) :
    let v := fun x => (scalarEvaluation (k := k) (coordinateValue R x)).toRingHom
    Continuous (evaluationSpectrum v) ∧ DenseRange (evaluationSpectrum v) := by
  intro v
  constructor
  · apply isTopologicalBasis_basic_opens.continuous_iff.mpr
    rintro _ ⟨z,rfl⟩
    let b := Module.Free.chooseBasis K k
    obtain ⟨s,r,h⟩ := tensor_basis_sum b z
    have he : evaluationSpectrum v ⁻¹' (basicOpen z : Set (PrimeSpectrum (k ⊗[K] R))) =
        ⋃ i ∈ s, {x | (r i).val x ≠ 0} := by
      ext x
      rw [mem_preimage,show evaluationSpectrum v x ∈ (basicOpen z : Set _) ↔ _ from mem_basicOpen z _]
      change (¬ scalarEvaluation (coordinateValue R x) z = 0) ↔ _
      rw [h,map_sum]
      simp only [scalarEvaluation_tmul,mem_iUnion,mem_setOf_eq]
      constructor
      · intro hn
        by_contra! hc
        apply hn
        exact Finset.sum_eq_zero fun i hi => by
          rw [show coordinateValue R x (r i) = 0 from hc i hi, zero_smul]
      · rintro ⟨i,hi,hx⟩ he
        exact hx (linearIndependent_iff'.mp b.linearIndependent s
          (fun j => coordinateValue R x (r j)) he i hi)
    rw [he]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => op (r i)
  · rw [denseRange_iff_closure_range]
    obtain ⟨s,hs⟩ := (isClosed_iff_zeroLocus _).mp
       (isClosed_closure (s := Set.range (evaluationSpectrum v)))
    rw [hs]
    apply eq_univ_of_forall
    intro x z hz
    have eq : z = 0 := by
      apply rational_density (coordinateValue R) (coordinate_separates R)
        (fun t => scalarEvaluation (coordinateValue R t)) (fun t => scalarEvaluation_tmul _)
      intro t
      have hx : evaluationSpectrum v t ∈ zeroLocus s := hs ▸
        (subset_closure (Set.mem_range_self t) : evaluationSpectrum v t ∈ closure (Set.range (evaluationSpectrum v)))
      exact hx hz
    rw [eq]
    exact x.asIdeal.zero_mem
end Q473Plus.Cad
