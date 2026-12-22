import Q473Plus.Effect.QueryConjugate
import Q473Plus.Effect.QueryRecode
namespace Q473Plus.Effect.Atlas.Query

theorem conjugate_coefficients {R I K k : Type} [Field K] [Field k] [Algebra K k]
    (σ : k ≃ₐ[K] k) (c : R → k) (q : Query R I) (x : I → k) :
    holds c q x ↔ holds (σ ∘ c) q (σ ∘ x) := by
  let v : R → Formula Empty (R ⊕ I) := fun r => .var (.inl r)
  let w : I → Formula Empty (R ⊕ I) := fun i => .var (.inr i)
  let d : Empty → k := Empty.elim
  have hs (a : R → k) (y : I → k) :
      holds d (q.recode v w) (Sum.elim a y) ↔ holds a q y := by
    rw [recode_spec a d v w (Sum.elim a y) (by intro r; simp [v, Formula.poly])]
    simp [w, Formula.poly]
  rw [← hs c x, ← hs (σ ∘ c) (σ ∘ x), ← aut_elim]
  exact (conjugate σ d (fun r => nomatch r) _ _).symm

theorem root_conjugate {N : ℕ} (hn : 0 < N) {ζ ξ : AlgebraicClosure ℚ}
    (hz : IsPrimitiveRoot ζ N) (hx : IsPrimitiveRoot ξ N) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ζ = ξ ∧
      ∀ (I : Type) (q : Query ℕ I) (x : I → AlgebraicClosure ℚ),
        holds (fun i => ζ ^ i) q x ↔ holds (fun i => ξ ^ i) q (σ ∘ x) := by
  have he : Polynomial.aeval ζ (minpoly ℚ ξ) = 0 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hx hn,
      Polynomial.cyclotomic_eq_minpoly_rat hz hn, minpoly.aeval]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic ξ) he
  refine ⟨σ,hσ,?_⟩
  intro I q x
  have eq : (σ ∘ fun i : ℕ => ζ ^ i) = fun i => ξ ^ i := by
    funext i
    simp [hσ]
  rw [conjugate_coefficients σ _ q x,eq]

theorem root_sentence {N : ℕ} (hn : 0 < N) {ζ ξ : AlgebraicClosure ℚ}
    (hz : IsPrimitiveRoot ζ N) (hx : IsPrimitiveRoot ξ N) (q : Query ℕ Empty) :
    holds (fun i => ζ ^ i) q (Empty.elim : Empty → AlgebraicClosure ℚ) ↔
      holds (fun i => ξ ^ i) q (Empty.elim : Empty → AlgebraicClosure ℚ) := by
  obtain ⟨σ,_,h⟩ := root_conjugate hn hz hx
  have eq : σ ∘ (Empty.elim : Empty → AlgebraicClosure ℚ) = Empty.elim := by
    funext i
    exact Empty.elim i
  rw [h,eq]

end Q473Plus.Effect.Atlas.Query
