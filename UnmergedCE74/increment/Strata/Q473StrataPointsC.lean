import Q473StrataPointsB

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {K : Type} [Field K]

theorem atlasIdealNormalFormTree (b : Ranked K) {ι σ : Type} [Fintype ι]
    (U : ι → b.family.X.Opens) (cover : iSup U = ⊤) (n : ι → ℕ)
    (charts : ∀ i, ∀ z, b.family.valid z →
      ∃ coord : ({b.family with total := b.family.total ∩ (U i : Set ↥b.family.X)} :
          GeometricFamily K).points z → σ → K, Function.Injective coord ∧
      ∃ I : Ideal (MvPolynomial σ K), (∀ x, I ≤ RingHom.ker (MvPolynomial.eval (coord x))) ∧
      ∃ std : Fin (n i) → σ →₀ ℕ, ∀ p : MvPolynomial σ K,
        ∃ c : Fin (n i) → K, p - (∑ j, MvPolynomial.C (c j) *
          MvPolynomial.monomial (std j) 1) ∈ I) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  classical
  refine atlasStandardMonomialLeafTree (σ := σ) b Finset.univ
    (fun i => (U i : Set ↥b.family.X)) n ?_ ?_
  · intro y _
    have hy : y ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intro i _ z hz
    obtain ⟨coord,sep,I,vanish,std,reduce⟩ := charts i z hz
    refine ⟨coord,sep,std,?_⟩
    intro p
    obtain ⟨c,hc⟩ := reduce p
    refine ⟨c,?_⟩
    intro x
    have h := RingHom.mem_ker.mp (vanish x hc)
    rw [map_sub, sub_eq_zero] at h
    simpa only [map_sum, map_mul, MvPolynomial.eval_C] using h

#print axioms atlasIdealNormalFormTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
