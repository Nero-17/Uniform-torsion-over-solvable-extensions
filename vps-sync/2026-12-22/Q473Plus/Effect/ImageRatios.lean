import Q473Plus.Effect.GlobalRatioField
import Q473Plus.Effect.TensorLattice

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {I k : Type} [Field k] [Algebra k X.functionField]
    {n : I → ℕ}

theorem image_ratios (N M : X.Modules)
    (φ : N.presheaf.stalk (genericPoint X) → M.presheaf.stalk (genericPoint X))
    (inj : Function.Injective φ) (linear : ∀ (r : X.functionField) s, φ (r • s) = r • φ s)
    (x : ∀ i, Fin (n i) → X.functionField)
    (s : Option (Σ i, Fin (n i)) → Γ(N,⊤))
    (t : M.presheaf.stalk (genericPoint X)) (ht : t ≠ 0)
    (hs : ∀ a, φ (N.presheaf.germ ⊤ (genericPoint X) trivial (s a)) =
      ratioGenerators x a • t)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) X.functionField) :
    N.presheaf.germ ⊤ (genericPoint X) trivial (s none) ≠ 0 ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (sectionRatios N (s none))) X.functionField := by
  have he : φ (N.presheaf.germ ⊤ (genericPoint X) trivial (s none)) = t :=
    (hs none).trans (one_smul _ _)
  constructor
  · intro hz
    have zero := linear 0 0
    rw [zero_smul, zero_smul] at zero
    exact ht (he.symm.trans ((congrArg φ hz).trans zero))
  · apply global_ratio_field N (s none) x (fun i j => s (some ⟨i,j⟩)) _ ha
    intro i j
    apply inj
    rw [linear, he]
    exact hs _
end Q473Plus.Effect.Degree
