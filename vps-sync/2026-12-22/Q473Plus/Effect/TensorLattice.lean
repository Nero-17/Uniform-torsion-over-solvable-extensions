import Q473Plus.Effect.ProductLine
namespace Q473Plus.Effect.Degree
open TensorProduct
variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I]
    {n : I → ℕ}

abbrev differentialBlocks (k K : Type) [Field k] [Field K] [Algebra k K] (n m : I → ℕ) :=
  ⨂[K] i : I, (⨂[K] (_ : Fin (m i)), (⨂[K] (_ : Fin (n i)), KaehlerDifferential k K))

noncomputable def wordLattice (k : Type) [Field k] [Algebra k K] (n m : I → ℕ) (A : Subring K) :
    Submodule A (differentialBlocks k K n m) :=
  Submodule.span A {w | ∃ (a : I → A) (u : ∀ i, Fin (n i) → A),
    w = productWord k m (fun i j => (u i j : K)) (fun i => (a i : K))}

def ratioGenerators (x : ∀ i, Fin (n i) → K) : Option (Σ i, Fin (n i)) → K
  | none => 1
  | some p => x p.1 p.2

theorem regular_lattice (m : I → ℕ) (x : ∀ i, Fin (n i) → K) (c : I → K)
    (h0 : regularProduct k m x c 1) (h1 : ∀ i j, regularProduct k m x c (x i j))
    (O : ValuationSubring K) [IsDiscreteValuationRing O] (hc : ∀ t : k, algebraMap k K t ∈ O) :
    Submodule.span O.toSubring (Set.range fun i => ratioGenerators x i • productWord k m x c)
      ≤ wordLattice k n m O.toSubring := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  cases i with
  | none => exact h0 O inferInstance hc
  | some p => exact h1 p.1 p.2 O inferInstance hc

end Q473Plus.Effect.Degree
