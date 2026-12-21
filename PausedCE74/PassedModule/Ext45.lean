import Ext30
open scoped Pointwise
open MvPolynomial
namespace Cartier473
theorem paddedTest45 {σ R : Type*} [CommSemiring R]
    (g k : Finset (MvPolynomial σ R)) (N r s : ℕ)
    (hg : ∀ p ∈ g, ∃ d ≤ r, p.IsHomogeneous d)
    (hk : ∀ p ∈ k, ∃ d ≤ s, p.IsHomogeneous d)
    (L : MvPolynomial σ R) (hl : L.IsHomogeneous 1)
    (A B : Ideal (MvPolynomial σ R))
    (test : ∀ p : MvPolynomial σ R, p.IsHomogeneous (max 1 (max (2*N*r) s)) → (p ∈ A ↔ p ∈ B))
    (j : σ) (p : MvPolynomial σ R)
    (hp : p ∈ ((g : Set (MvPolynomial σ R)) ^ (2*N) ∪ (k : Set _) ∪ {L})) :
    ∃ d ≤ max 1 (max (2*N*r) s), p.IsHomogeneous d ∧
      (p * X j ^ (max 1 (max (2*N*r) s) - d) ∈ A ↔ p * X j ^ (max 1 (max (2*N*r) s) - d) ∈ B) := by
  obtain ⟨d, hd, h, hpad⟩ := doubleKernel30 g k N r s hg hk L hl j p hp
  exact ⟨d, hd, h, test _ hpad⟩
end Cartier473
