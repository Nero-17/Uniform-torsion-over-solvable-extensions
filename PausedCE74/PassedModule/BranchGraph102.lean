import BranchIdeal101
namespace Q473Plus.Effect.FiniteProof
open MvPolynomial Extend19
variable {σ τ K : Type} [Field K]

noncomputable def branchGraph102 (r : σ → τ) (i : τ) (p : List (MvPolynomial σ K))
    (a b : MvPolynomial σ K) : Set (MvPolynomial τ K) :=
  insert (rename r b * X i - rename r a) ((rename r) '' {g | g ∈ p})

theorem branchGraphEval102 (r : σ → τ) (i : τ) (p q : List (MvPolynomial σ K))
    (a b : MvPolynomial σ K) (x : σ → K) (y : τ → K) (h : y ∘ r = x)
    (sat : satisfies p q x) (graph : eval x b * y i = eval x a)
    (p' q' : List (MvPolynomial τ K))
    (zero : ∀ g ∈ p', g ∈ Ideal.span (branchGraph102 r i p a b))
    (unitTest : ∀ g ∈ q', ∃ u ∈ q, ∃ t, g * t - rename r u ∈
        Ideal.span (branchGraph102 r i p a b)) : satisfies p' q' y := by
  have pull (g : MvPolynomial σ K) : eval y (rename r g) = eval x g := by
    have eq : (eval y).comp (rename r).toRingHom = eval x := by
      subst x
      ext j <;> simp
    exact DFunLike.congr_fun eq g
  have van : ∀ g ∈ branchGraph102 r i p a b, eval y g = 0 := by
    rintro g (rfl | ⟨v,hv,rfl⟩)
    · rw [map_sub,map_mul,eval_X,pull,pull,graph,sub_self]
    · rw [pull]
      exact sat.1 v hv
  refine ⟨fun g hg => branchIdeal101 y _ van g (zero g hg),?_⟩
  intro g hg
  obtain ⟨u,hu,t,ht⟩ := unitTest g hg
  exact branchNonzero101 y _ van g t (rename r u) (by rw [pull]; exact sat.2 u hu) ht

#print axioms branchGraphEval102
end Q473Plus.Effect.FiniteProof
