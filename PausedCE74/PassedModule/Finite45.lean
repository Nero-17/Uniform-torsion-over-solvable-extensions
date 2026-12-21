import Finite25

open MvPolynomial
namespace Cartier473

theorem quotient_generators45 {k ι : Type} [Field k] [Finite ι]
    (I : Ideal (MvPolynomial ι k))
    (graded : ∀ a ∈ I, ∀ n : ℕ, homogeneousComponent n a ∈ I)
    (cutoff : ℕ) {α : Type*} (J : α → Ideal (MvPolynomial ι k)) :
    ∃ g : Finset (MvPolynomial ι k), ∃ D ≥ cutoff,
      (∀ a ∈ g, ∃ d ≤ D, a.IsHomogeneous d) ∧
      ∀ j, Ideal.span ((Ideal.Quotient.mk (J j)) '' (↑g : Set (MvPolynomial ι k))) =
        Ideal.map (Ideal.Quotient.mk (J j)) I := by
  obtain ⟨g, m, hg, hm⟩ := bounded_generators25 I graded
  refine ⟨g, max cutoff m, le_max_left _ _, ?_, ?_⟩
  · intro a ha
    obtain ⟨d, hd, hh⟩ := hm a ha
    exact ⟨d, hd.trans (le_max_right _ _), hh⟩
  · intro j
    rw [← Ideal.map_span, hg]

end Cartier473
