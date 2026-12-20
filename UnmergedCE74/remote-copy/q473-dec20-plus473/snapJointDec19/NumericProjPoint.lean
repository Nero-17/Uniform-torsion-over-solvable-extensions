import NumericProjImage
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas PrimeSpectrum
variable {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype I] {n : ℕ}
  {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K))
  (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)

set_option backward.isDefEq.respectTransparency false in
theorem numericProjPoint (E : Fin n → List (Formula K (Fin n))) (rel : allPatchRelations t g e E)
    (i : live g) (y : Fin n → Ω) (x : PrimeSpectrum Γ(T,projectiveOpen g i))
    (eq : numericProjMap t g e i x = numericKernel (K := K) y) :
    letI := (baseRing t (projectiveOpen g i)).toAlgebra
    ∃ w : Γ(T,projectiveOpen g i) →ₐ[K] Ω, (∀ k, w (allRatio g (e k) i) = y k) ∧
      Spec.map (CommRingCat.ofHom w.toRingHom) (IsLocalRing.closedPoint Ω) = x := by
  letI := (baseRing t (projectiveOpen g i)).toAlgebra
  have full : Algebra.adjoin K (Set.range fun j => allRatio g (e j) i) = ⊤ := by
    apply top_unique
    rw [← projective_generates t g i]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j.val,by simp only [e.apply_symm_apply]⟩
  have h := (numericProjImage t g e E rel i y).mpr ⟨x,eq⟩
  obtain ⟨w,hw⟩ := (patch_points _ full _ (allPatchRelations.liveOnly t g e E rel i) y).mp
    ((GeometricFamily.Ranked.ChildTags.patchBase_spec _ _).mp h)
  refine ⟨w,hw,(numericProjEmb t g e i).injective ?_⟩
  rw [eq]
  have law : w.comp (MvPolynomial.aeval (R := K) (fun k => allRatio g (e k) i)) =
      MvPolynomial.aeval y := by ext k; simp [hw]
  apply PrimeSpectrum.ext
  ext p
  change w (MvPolynomial.aeval (R := K) (fun k => allRatio g (e k) i) p) ∈
    IsLocalRing.maximalIdeal Ω ↔ MvPolynomial.aeval y p = 0
  rw [← law,AlgHom.comp_apply]
  change _ ∈ nonunits Ω ↔ _
  simp [isUnit_iff_ne_zero]
end Q473Plus.Effect.Payload
