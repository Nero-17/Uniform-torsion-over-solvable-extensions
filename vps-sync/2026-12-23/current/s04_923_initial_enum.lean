import s04_923_1_GenericInitial
import s04_923_standard_box
import s04_923_standard_span

namespace Q473.CE74.InitialEnum923
open MvPolynomial GenericInitial

variable {σ K : Type*} [Finite σ] [DecidableEq σ] [Field K]

theorem initial_enum (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ K)) :
    ∃ G : Finset (MvPolynomial σ K),
      (∀ p ∈ G, p ∈ J ∧ p ≠ 0) ∧
      (J = ⊥ → G = ∅) ∧
      Standard923.initial m J = Ideal.span (lm m '' (G : Set (MvPolynomial σ K))) ∧
      Standard923.standard m J = StandardBox923.standard (G.image m.degree) ∧
      ((Standard923.standard m J).Finite ↔ StandardBox923.pure (G.image m.degree)) ∧
      ((Standard923.standard m J).Finite → ∀ d,
        d ∈ StandardBox923.enumerate (G.image m.degree) ↔ d ∈ Standard923.standard m J) := by
  classical
  obtain ⟨G, hG, he, _, hz⟩ := finite_initial m J
  have hi : Standard923.initial m J =
      Ideal.span (lm m '' (G : Set (MvPolynomial σ K))) := by
    unfold Standard923.initial
    rw [Set.image_image]
    exact he.symm
  have hi' : Standard923.initial m J =
      Ideal.span ((fun d => monomial d (1 : K)) ''
        ((G.image m.degree : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ))) := by
    rw [Finset.coe_image, Set.image_image]
    exact hi
  have hs : Standard923.standard m J = StandardBox923.standard (G.image m.degree) := by
    ext d
    change (monomial d (1 : K) ∉ Standard923.initial m J) ↔
      ¬ ∃ g ∈ G.image m.degree, g ≤ d
    rw [hi', mem_ideal_span_monomial_image]
    simp
  refine ⟨G, hG, hz, hi, hs, ?_, ?_⟩
  · rw [hs]
    exact StandardBox923.finite_iff _
  · rw [hs]
    intro hf d
    exact StandardBox923.mem_enumerate _ ((StandardBox923.finite_iff _).mp hf) d

end Q473.CE74.InitialEnum923
