import Q473StrataPointsB

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

theorem atlasPresentedFibreTree (b : Ranked K) {ι σ : Type} (s : Finset ι)
    (U : ι → Set ↥b.family.X) (n : ι → ℕ)
    (cov : ∀ y ∈ b.family.total, ∃ i ∈ s, y ∈ U i)

    (charts : ∀ i ∈ s, ∀ z, b.family.valid z →
      ∃ (A : Type) (instR : CommRing A) (instA : Algebra K A), ∃ presentation : MvPolynomial σ K →ₐ[K] A, Function.Surjective presentation ∧
      ∃ points : ({b.family with total := b.family.total ∩ U i} :
          GeometricFamily K).points z ≃ (A →ₐ[K] K),
      ∃ std : Fin (n i) → σ →₀ ℕ, ∀ p : MvPolynomial σ K,
        ∃ c : Fin (n i) → K, presentation p = presentation
          (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1)) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  refine atlasStandardMonomialLeafTree (σ := σ) b s U n cov ?_
  intro i hi z hz
  obtain ⟨A,ringA,algA,q,hq,points,std,reduce⟩ := charts i hi z hz
  let coord := fun x t => points x (q (MvPolynomial.X t))
  have ev (x) : MvPolynomial.aeval (coord x) = (points x).comp q := by
    ext t
    simp [coord]
  refine ⟨coord,?_,std,?_⟩
  · intro x y he
    apply points.injective
    apply AlgHom.ext
    intro a
    obtain ⟨p,rfl⟩ := hq a
    have eq := ev x
    rw [he, ev y] at eq
    exact DFunLike.congr_fun eq.symm p
  · intro p
    obtain ⟨c,hc⟩ := reduce p
    refine ⟨c,?_⟩
    intro x
    have h := congrArg (points x) hc
    have he (r : MvPolynomial σ K) :
        MvPolynomial.eval (coord x) r = points x (q r) := by
      simpa using DFunLike.congr_fun (ev x) r
    rw [he p, h, ← he]
    simp

#print axioms atlasPresentedFibreTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


