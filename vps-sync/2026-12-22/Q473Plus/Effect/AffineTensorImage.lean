import Q473Plus.Effect.LineLocalization
import Q473Plus.Effect.LineInjective
import Q473Plus.Effect.TensorLattice
import Q473Plus.Effect.LineRank
import Q473Plus.Effect.FibreTensor

namespace Q473Plus.Effect.Degree

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I] {n : I → ℕ}

theorem line_regular_on_affine (A : Subring K) (m : I → ℕ) (x : ∀ i, Fin (n i) → K)
    (c : I → K) (hn : productWord k m x c ≠ 0) (h0 : regularProduct k m x c 1)
    (h1 : ∀ i j, regularProduct k m x c (x i j))
    (O : ValuationSubring K) [IsDiscreteValuationRing O] (hc : ∀ t : k, algebraMap k K t ∈ O)
    (ha : A ≤ O.toSubring) (s : Submodule.span A (Set.range (ratioGenerators x))) :
    s.val • productWord k m x c ∈ wordLattice k n m O.toSubring := by
  have hs : s.val ∈ Submodule.span O.toSubring (Set.range (ratioGenerators x)) := by
    rw [line_span _ A O.toSubring ha]
    exact Submodule.subset_span s.property
  obtain ⟨f,_,value,range_eq⟩ := line_injective O.toSubring (ratioGenerators x) _ hn
  apply regular_lattice m x c h0 h1 O hc
  rw [← range_eq]
  exact ⟨⟨s.val,hs⟩,value _⟩

theorem affine_tensor_image (A : Subring K) [IsFractionRing A K]
    (m : I → ℕ) (x : ∀ i, Fin (n i) → K) (c : I → K)
    (hn : productWord k m x c ≠ 0) (h0 : regularProduct k m x c 1)
    (h1 : ∀ i j, regularProduct k m x c (x i j)) :
    (Submodule.span A (Set.range (ratioGenerators x))).FG ∧
    Module.finrank A (Submodule.span A (Set.range (ratioGenerators x))) = 1 ∧
    ∃ f : Submodule.span A (Set.range (ratioGenerators x)) →ₗ[A] differentialBlocks k K n m,
      Function.Injective f ∧ (∀ s, f s = s.val • productWord k m x c) ∧
      ∀ (O : ValuationSubring K) [IsDiscreteValuationRing O],
        (∀ t : k, algebraMap k K t ∈ O) → A ≤ O.toSubring →
        ∀ s, f s ∈ wordLattice k n m O.toSubring := by
  obtain ⟨f,inj,eq,_⟩ := line_injective A (ratioGenerators x) _ hn
  refine ⟨line_fg A _,line_finrank A _ ⟨none,one_ne_zero⟩,f,inj,eq,?_⟩
  intro O hd hc ha s
  rw [eq]
  exact line_regular_on_affine A m x c hn h0 h1 O hc ha s

end Q473Plus.Effect.Degree
