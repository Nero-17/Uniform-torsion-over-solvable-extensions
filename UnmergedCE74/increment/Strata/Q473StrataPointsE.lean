import Q473StrataPointsB

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

theorem atlasSpecLiftLeafTree (b : Ranked K) {ι σ : Type} (s : Finset ι)
    (U : ι → Set ↥b.family.X) (n : ι → ℕ)
    (cov : ∀ y ∈ b.family.total, ∃ i ∈ s, y ∈ U i)
    (charts : ∀ i ∈ s, ∀ z, b.family.valid z →
      ∃ (A : Type) (instR : CommRing A) (instA : Algebra K A)
        (q : MvPolynomial σ K →ₐ[K] A), Function.Surjective q ∧
      ∃ j : Spec (CommRingCat.of A) ⟶ b.family.X,
      (∀ x : ({b.family with total := b.family.total ∩ U i} :
          GeometricFamily K).points z, ∃ f : A →ₐ[K] K,
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j = x.val) ∧
      ∃ std : Fin (n i) → σ →₀ ℕ, ∀ p : MvPolynomial σ K,
        ∃ c : Fin (n i) → K, q p = q
          (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1)) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  classical
  refine atlasStandardMonomialLeafTree (σ := σ) b s U n cov ?_
  intro i hi z hz
  obtain ⟨A,ringA,algA,q,hq,j,lift,std,reduce⟩ := charts i hi z hz
  choose f hf using lift
  let coord := fun x t => f x (q (MvPolynomial.X t))
  have ev (x) : MvPolynomial.aeval (coord x) = (f x).comp q := by
    ext t
    simp [coord]
  refine ⟨coord,?_,std,?_⟩
  · intro x y he
    have eq := ev x
    rw [he, ev y] at eq
    have same : f x = f y := by
      apply AlgHom.ext
      intro a
      obtain ⟨p,rfl⟩ := hq a
      exact DFunLike.congr_fun eq.symm p
    apply Subtype.ext
    rw [← hf x, ← hf y, same]
  · intro p
    obtain ⟨c,hc⟩ := reduce p
    refine ⟨c,?_⟩
    intro x
    have he (r : MvPolynomial σ K) :
        MvPolynomial.eval (coord x) r = f x (q r) := by
      simpa using DFunLike.congr_fun (ev x) r
    rw [he p, hc, ← he]
    simp

#print axioms atlasSpecLiftLeafTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
