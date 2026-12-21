import Q473HilbertActualLower
import ClassPurity
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_integral_generic_dimension473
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
    (pure : ∀ W C : irreducibleComponents X,
      topologicalKrullDim W.val = topologicalKrullDim C.val)
    (image : ∀ C : irreducibleComponents X, topologicalKrullDim C.val ≤
      topologicalKrullDim (closure (g '' C.val)))
    (strict : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X := by
  obtain ⟨W, _, lower⟩ := hilbert_actual_dominant_lower g bij.2 k n hn dn models
  apply hilbert_integral_of_generic_images g bij
  intro C
  refine ⟨_, genericPoints.isGenericPoint_ofComponent C, ?_⟩
  have eq : closure (g '' C.val) =
      closure ({g (genericPoints.ofComponent C).val} : Set Y) := by
    have point := genericPoints.isGenericPoint_ofComponent C
    apply le_antisymm
    · apply closure_minimal _ isClosed_closure
      rintro _ ⟨x, hx, rfl⟩
      exact specializes_iff_mem_closure.mp ((point.specializes hx).map g.continuous)
    · apply closure_mono
      exact Set.singleton_subset_iff.mpr ⟨_, point.mem, rfl⟩
  by_contra ne
  have bound := (lower.trans (pure W C).le).trans (image C)
  rw [eq] at bound
  exact (not_lt_of_ge bound) (strict _ ne)

end Q473Plus.Effect.Payload
