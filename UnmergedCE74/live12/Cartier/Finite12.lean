import Finite11

open MvPolynomial
namespace Cartier473

theorem chart_generators12 {k ι : Type} [Field k] [Finite ι]
    {α : Type*} {B : α → Type*} [∀ j, CommRing (B j)]
    (q : ∀ j, MvPolynomial ι k →+* B j)
    (K : Ideal (MvPolynomial ι k))
    (graded : ∀ p ∈ K, ∀ d : ℕ, homogeneousComponent d p ∈ K) :
    ∃ g : Finset (MvPolynomial ι k),
      (∀ y ∈ g, ∃ d : ℕ, y.IsHomogeneous d) ∧
      ∀ j, Ideal.span (q j '' (↑g : Set (MvPolynomial ι k))) = Ideal.map (q j) K := by
  obtain ⟨g, hg, hh⟩ := homogeneous_generators11 K graded
  refine ⟨g, hh, fun j => ?_⟩
  rw [← Ideal.map_span, hg]

theorem cone_chart_generators12 {k ι S : Type} [Field k] [Finite ι]
    [CommRing S] [Algebra k S] (z : ι → S)
    {α : Type*} {B : α → Type*} [∀ j, CommRing (B j)]
    (q : ∀ j, MvPolynomial ι k →+* B j) :
    ∃ g : Finset (MvPolynomial ι k),
      (∀ y ∈ g, ∃ d : ℕ, y.IsHomogeneous d) ∧
      ∀ j, Ideal.span (q j '' (↑g : Set (MvPolynomial ι k))) =
        Ideal.map (q j) (Q473Plus.Cad.cadConeIdeal k z) := by
  exact chart_generators12 q _ (Q473Plus.Cad.cadCone_hom z)

end Cartier473
