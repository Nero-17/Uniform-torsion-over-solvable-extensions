import AtlasFinitePieces
import Mathlib

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

private theorem chartNormalFormBound {X σ : Type} {n k : ℕ}
    (coord : X → σ → K) (sep : Function.Injective coord)
    (std : Fin n → σ →₀ ℕ)
    (normal : ∀ p : MvPolynomial σ K, ∃ c : Fin n → K, ∀ x,
      MvPolynomial.eval (coord x) p =
        ∑ j, c j * MvPolynomial.eval (coord x) (MvPolynomial.monomial (std j) 1))
    (e : Fin k ↪ X) : k ≤ n := by
  classical
  let L : (Fin n → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun c i => ∑ j, c j *
        MvPolynomial.eval (coord (e i)) (MvPolynomial.monomial (std j) 1)
      map_add' := by
        intro c d
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        ext i
        simp [Finset.mul_sum, mul_assoc] }
  have surj : Function.Surjective L := by
    intro y
    have pairs (i j : Fin k) : ∃ p : MvPolynomial σ K,
        MvPolynomial.eval (coord (e i)) p = 1 ∧
        (i ≠ j → MvPolynomial.eval (coord (e j)) p = 0) := by
      by_cases h : i = j
      · exact ⟨1, map_one _, fun hn => (hn h).elim⟩
      have hne : coord (e i) ≠ coord (e j) := fun he => h (e.injective (sep he))
      obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
      refine ⟨(MvPolynomial.X t - MvPolynomial.C (coord (e j) t)) *
        MvPolynomial.C ((coord (e i) t - coord (e j) t)⁻¹), ?_, ?_⟩
      · simp [sub_ne_zero.mpr ht]
      · intro _
        simp
    choose p hp hz using pairs
    obtain ⟨c,hc⟩ := normal (∑ i, MvPolynomial.C (y i) * ∏ j, p i j)
    refine ⟨c,?_⟩
    ext i
    change (∑ j, c j * MvPolynomial.eval (coord (e i))
      (MvPolynomial.monomial (std j) 1)) = y i
    rw [← hc (e i), map_sum, Finset.sum_eq_single i]
    · simp [map_prod, hp]
    · intro j _ hji
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (hz j i hji), mul_zero]
    · simp
  have h := LinearMap.finrank_range_le L
  rw [LinearMap.range_eq_top.mpr surj] at h
  simpa using h

theorem atlasStandardMonomialLeafTree (b : Ranked K) {ι σ : Type} (s : Finset ι)
    (U : ι → Set ↥b.family.X) (n : ι → ℕ)
    (cov : ∀ y ∈ b.family.total, ∃ i ∈ s, y ∈ U i)
    (charts : ∀ i ∈ s, ∀ z, b.family.valid z →
      ∃ coord : ({b.family with total := b.family.total ∩ U i} :
        GeometricFamily K).points z → σ → K, Function.Injective coord ∧
      ∃ std : Fin (n i) → σ →₀ ℕ, ∀ p : MvPolynomial σ K,
        ∃ c : Fin (n i) → K, ∀ x, MvPolynomial.eval (coord x) p =
          ∑ j, c j * MvPolynomial.eval (coord x) (MvPolynomial.monomial (std j) 1)) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  refine atlasFiniteTree b s (fun i => b.family.total ∩ U i)
    (fun i => .finite (n i)) ?_ ?_ ?_
  · rintro i hi k ⟨z,hz,⟨e⟩⟩
    obtain ⟨coord,sep,std,normal⟩ := charts i hi z hz
    exact Represents.finite (chartNormalFormBound coord sep std normal e)
  · intro z _ x
    obtain ⟨i,hi,hu⟩ := cov _ x.property.2
    exact ⟨i,hi,x.property.2,hu⟩
  · intro i hi c hc
    simp [Machine.support] at hc

#print axioms atlasStandardMonomialLeafTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
