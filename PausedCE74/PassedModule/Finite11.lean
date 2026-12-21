import Finite09
import TowerPeriod26ADom

open MvPolynomial
namespace Cartier473

variable {k ι : Type} [Field k] [Finite ι]

theorem homogeneous_generators11 (K : Ideal (MvPolynomial ι k))
    (graded : ∀ p ∈ K, ∀ d : ℕ, homogeneousComponent d p ∈ K) :
    ∃ g : Finset (MvPolynomial ι k), Ideal.span (↑g : Set (MvPolynomial ι k)) = K ∧
      ∀ y ∈ g, ∃ d : ℕ, y.IsHomogeneous d := by
  classical
  letI := Fintype.ofFinite ι
  apply homogeneous_finite09 K (fun p => ∃ d : ℕ, p.IsHomogeneous d)
  intro p hp
  have build : ∀ S : Finset ℕ, (∑ d ∈ S, homogeneousComponent d p) = p →
      ∃ g : Finset (MvPolynomial ι k),
        (∀ y ∈ g, y ∈ K ∧ ∃ d : ℕ, y.IsHomogeneous d) ∧
        p ∈ Ideal.span (↑g : Set (MvPolynomial ι k)) := by
    intro S eqn
    refine ⟨S.image (fun d => homogeneousComponent d p), ?_, ?_⟩
    · intro y hy
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨graded p hp d, d, homogeneousComponent_isHomogeneous d p⟩
    · have hsum : (∑ d ∈ S, homogeneousComponent d p) ∈
          Ideal.span (↑(S.image (fun d => homogeneousComponent d p)) :
            Set (MvPolynomial ι k)) := by
        apply Submodule.sum_mem
        intro d hd
        exact Ideal.subset_span (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
      rw [eqn] at hsum
      exact hsum
  exact build _ (sum_homogeneousComponent p)

theorem cone_generators11 {S : Type} [CommRing S] [Algebra k S] (z : ι → S) :
    ∃ g : Finset (MvPolynomial ι k),
      Ideal.span (↑g : Set (MvPolynomial ι k)) = Q473Plus.Cad.cadConeIdeal k z ∧
      ∀ y ∈ g, ∃ d : ℕ, y.IsHomogeneous d := by
  exact homogeneous_generators11 _ (Q473Plus.Cad.cadCone_hom z)

end Cartier473
