import NumericProjective
import NumericCompare
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas PrimeSpectrum GeometricFamily.Ranked.ChildTags
variable {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype I] {n : ℕ}
  {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K))
  (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)

theorem numericProjImage (E : Fin n → List (Formula K (Fin n))) (rel : allPatchRelations t g e E)
    (i : live g) (y : Fin n → Ω) :
    Atlas.Query.holds id (patchBase (E (e.symm i.val))) y ↔
      numericKernel (K := K) y ∈ Set.range (numericProjMap t g e i) := by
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
  have eq : RingHom.ker q = Ideal.span ((fun p : Formula K (Fin n) => p.poly id) ''
      {p | p ∈ E (e.symm i.val)}) := allPatchRelations.liveOnly t g e E rel i
  change _ ↔ numericKernel (K := K) y ∈ Set.range (PrimeSpectrum.comap q)
  rw [patchBase_spec,range_comap_of_surjective _ q onto,eq]
  change _ ↔ Ideal.span _ ≤ (numericKernel (K := K) y).asIdeal
  rw [Ideal.span_le]
  constructor
  · rintro h _ ⟨p,hp,rfl⟩
    change MvPolynomial.aeval y (p.poly id) = 0
    rw [expression_aeval]
    exact h p hp
  · intro h p hp
    rw [← expression_aeval]
    exact h ⟨p,hp,rfl⟩
end Q473Plus.Effect.Payload
