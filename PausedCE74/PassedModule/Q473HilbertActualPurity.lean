import Q473HilbertActualLower
import ClassPurity
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_actual_lower_integral
    {X Y : Scheme.{0}} [IsIntegral Y] [IsReduced X] (g : X ⟶ Y) (bij : Function.Bijective g)
    (k : Type) [Field k] [Algebra k Y.functionField] (n : ℕ)
    (hn : Algebra.trdeg k Y.functionField = n)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (models : ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap k Y.functionField)).toAlgebra
          Algebra.trdeg k B.functionField = m)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (pureDim : ∀ Z W : irreducibleComponents X,
      topologicalKrullDim Z.val = topologicalKrullDim W.val)
    (drop : ∀ Z : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' Z.val) →
        topologicalKrullDim Z.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X := by
  obtain ⟨W, _, lower⟩ := hilbert_actual_dominant_lower g bij.2 k n hn dn models
  refine hilbert_integral_of_component_images g bij chart ?_
  intro Z
  by_contra missing
  have strict := drop Z missing
  rw [pureDim Z W] at strict
  exact (not_lt_of_ge lower) strict

end Q473Plus.Effect.Payload
