import Finite11

open MvPolynomial
namespace Cartier473

theorem bounded_generators25 {k ι : Type} [Field k] [Finite ι]
    (I : Ideal (MvPolynomial ι k))
    (graded : ∀ a ∈ I, ∀ n : ℕ, homogeneousComponent n a ∈ I) :
    ∃ g : Finset (MvPolynomial ι k), ∃ D : ℕ,
      Ideal.span (↑g : Set (MvPolynomial ι k)) = I ∧
      ∀ a ∈ g, ∃ d ≤ D, a.IsHomogeneous d := by
  classical
  obtain ⟨g, gen, hom⟩ := homogeneous_generators11 I graded
  have pick : ∀ a : ↥g, ∃ d : ℕ, a.val.IsHomogeneous d :=
    fun a => hom a.val a.property
  choose degree hd using pick
  refine ⟨g, Finset.univ.sup degree, gen, ?_⟩
  intro a ha
  exact ⟨degree ⟨a, ha⟩, Finset.le_sup (f := degree) (Finset.mem_univ (⟨a, ha⟩ : ↥g)),
    hd ⟨a, ha⟩⟩

end Cartier473
