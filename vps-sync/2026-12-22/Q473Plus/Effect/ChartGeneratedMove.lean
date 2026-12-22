import Q473Plus.Effect.ConeDegree

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

noncomputable def degreeSpan (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ) :
    Ideal (MvPolynomial (Fin 1 × Fin r) Ω) :=
  Ideal.span (↑(I.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d) :
    Set (MvPolynomial (Fin 1 × Fin r) Ω))

theorem degreeSpan_map_le (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    Ideal.map (framePull 1 f).toRingHom (degreeSpan I d) ≤
      degreeSpan (Ideal.map (framePull 1 f).toRingHom I) d := by
  rw [Ideal.map_le_iff_le_comap, degreeSpan, Ideal.span_le]
  intro P hP
  change P ∈ I ∧ P.IsHomogeneous d at hP
  change framePull 1 f P ∈ degreeSpan (Ideal.map (framePull 1 f).toRingHom I) d
  unfold degreeSpan
  apply Ideal.subset_span
  exact ⟨Ideal.mem_map_of_mem (framePull 1 f).toRingHom hP.1, framePull_degree f P hP.2⟩

theorem degreeSpan_radical_move [IsAlgClosed Ω]
    (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : (degreeSpan I d).radical = I) :
    (degreeSpan (Ideal.map (framePull 1 f).toRingHom I) d).radical =
      Ideal.map (framePull 1 f).toRingHom I := by
  have inv : (framePull 1 f.symm).toRingHom.comp (framePull 1 f).toRingHom =
      RingHom.id (MvPolynomial (Fin 1 × Fin r) Ω) := by
    apply RingHom.ext
    exact framePull_inverse f
  have back := degreeSpan_map_le (Ideal.map (framePull 1 f).toRingHom I) d f.symm
  rw [Ideal.map_map, inv, Ideal.map_id] at back
  apply le_antisymm
  · intro P hP
    obtain ⟨n, hn⟩ := hP
    have hmem : framePull 1 f.symm P ∈ I := by
      rw [← h]
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact back (Ideal.mem_map_of_mem (framePull 1 f.symm).toRingHom hn)
    have hm : framePull 1 f (framePull 1 f.symm P) ∈ Ideal.map (framePull 1 f).toRingHom I :=
      Ideal.mem_map_of_mem (framePull 1 f).toRingHom hmem
    have he : framePull 1 f (framePull 1 f.symm P) = P := framePull_inverse f.symm P
    rwa [he] at hm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [← h] at hP
    obtain ⟨n, hn⟩ := hP
    change framePull 1 f P ∈ (degreeSpan (Ideal.map (framePull 1 f).toRingHom I) d).radical

    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact degreeSpan_map_le I d f (Ideal.mem_map_of_mem (framePull 1 f).toRingHom hn)

end Q473Plus.Effect.Atlas.Query


