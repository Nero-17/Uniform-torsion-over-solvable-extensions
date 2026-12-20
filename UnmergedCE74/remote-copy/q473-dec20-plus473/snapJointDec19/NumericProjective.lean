import NumericField
import Q473Plus.Effect.GeneratedLine
import Q473Plus.Effect.LiveIndices
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas GeometricFamily Cardinal

variable {K I : Type} [Field K] [Fintype I] {n : ℕ}
  {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K))
  (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)

noncomputable def numericProjMap (i : live g) :
    PrimeSpectrum Γ(T,projectiveOpen g i) → PrimeSpectrum (MvPolynomial (Fin n) K) :=
  letI := (baseRing t (projectiveOpen g i)).toAlgebra
  PrimeSpectrum.comap (MvPolynomial.aeval (R := K) (fun j => allRatio g (e j) i)).toRingHom

theorem numericProjEmb (i : live g) : Topology.IsClosedEmbedding (numericProjMap t g e i) := by
  letI := (baseRing t (projectiveOpen g i)).toAlgebra
  have full : Algebra.adjoin K (Set.range fun j => allRatio g (e j) i) = ⊤ := by
    apply top_unique
    rw [← projective_generates t g i]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j.val,by simp only [e.apply_symm_apply]⟩
  let q := (MvPolynomial.aeval (R := K) (fun j => allRatio g (e j) i)).toRingHom
  have onto : Function.Surjective q := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro r
    have h : r ∈ (MvPolynomial.aeval (R := K) (fun j => allRatio g (e j) i)).range := by
      rw [full]; trivial
    exact h
  exact PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ q onto

theorem numericProjCover {l : ℕ} (d : Fin l ≃ live g) (z : T) :
    ∃ i, ∃ x, (projective_affine g t (d i)).fromSpec x = z := by
  have hz : z ∈ iSup (projectiveOpen g) := by rw [projective_cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  refine ⟨d.symm i,?_⟩
  change z ∈ Set.range (projective_affine g t (d (d.symm i))).fromSpec
  rw [IsAffineOpen.range_fromSpec,d.apply_symm_apply]
  exact hi
end Q473Plus.Effect.Payload
