import Q473HilbertActualLower


open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_actual_component_dimension
    {X Y : Scheme.{0}} [IsIntegral Y] (g : X ⟶ Y) (onto : Function.Surjective g)
    (k : Type) [Field k] [Algebra k Y.functionField] (n : ℕ)
    (hn : Algebra.trdeg k Y.functionField = n)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (upper : ∀ W : irreducibleComponents X, topologicalKrullDim W.val ≤ n)
    (models : ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap k Y.functionField)).toAlgebra
          Algebra.trdeg k B.functionField = m) :
    ∃ W : irreducibleComponents X,
      g (genericPoints.ofComponent W).val = genericPoint Y ∧
      topologicalKrullDim W.val = n := by
  obtain ⟨W,hit,lo⟩ := hilbert_actual_dominant_lower g onto k n hn dn models
  rw [dn] at lo
  exact ⟨W,hit,le_antisymm (upper W) lo⟩

end Q473Plus.Effect.Payload
