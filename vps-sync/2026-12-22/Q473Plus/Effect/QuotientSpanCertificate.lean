import Q473Plus.Effect.StepRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {K : Type} [Field K] {n d : ℕ}

theorem quotient_span_certificate (I : Ideal (MvPolynomial (Fin n) K))
    (s : Fin d → MvPolynomial (Fin n) K)
    (a : Fin d → K) (b : Fin n → Fin d → Fin d → K)
    (one : 1 - ∑ j, a j • s j ∈ I)
    (step : ∀ i j, s j * MvPolynomial.X i - ∑ k, b i j k • s k ∈ I) :
    ∃ S : Finset (MvPolynomial (Fin n) K ⧸ I),
      Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I)) = ⊤ ∧ S.card ≤ d := by
  classical
  let φ := Ideal.Quotient.mkₐ K I
  let S := Finset.univ.image (fun j => φ (s j))
  have lin (f : MvPolynomial (Fin n) K) (c : Fin d → K)
      (h : f - ∑ j, c j • s j ∈ I) :
      φ f ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I)) := by
    have eq : φ f = φ (∑ j, c j • s j) := Ideal.Quotient.eq.mpr h
    rw [eq,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (show φ (s j) ∈ S from Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  refine ⟨S,span_of_step_relations I S ?_ ?_,by simpa using
    (Finset.card_image_le (s := Finset.univ) (f := fun j => φ (s j)))⟩
  · simpa using lin 1 a one
  · intro i u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    have h := lin _ _ (step i j)
    rw [map_mul] at h
    exact h
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
