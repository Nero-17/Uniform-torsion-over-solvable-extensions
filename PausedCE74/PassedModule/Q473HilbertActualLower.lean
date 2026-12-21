import Q473HilbertActualGeneric
import Q473HilbertBranchStalk

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_actual_dominant_lower
    {X Y : Scheme.{0}} [IsIntegral Y] (g : X ⟶ Y) (onto : Function.Surjective g)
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
          Algebra.trdeg k B.functionField = m) :
    ∃ W : irreducibleComponents X,
      g (genericPoints.ofComponent W).val = genericPoint Y ∧
      topologicalKrullDim (closure ({genericPoint Y} : Set Y)) ≤
        topologicalKrullDim W.val := by
  obtain ⟨W, hit⟩ := hilbert_actual_dominant_component g onto
  obtain ⟨B, hB, i, hi, m, dm, hm⟩ := models W hit
  letI : IsIntegral B := hB
  have hw : IsGenericPoint (i (genericPoint B)) W.val := by
    rw [hi]
    exact genericPoints.isGenericPoint_ofComponent W
  have h : g (i (genericPoint B)) = genericPoint Y := (congrArg g hi).trans hit
  refine ⟨W, hit, hilbert_branch_stalk_dimension g W i hw h k n m hn dn (hm h) ?_⟩
  have hclosure : closure ({i (genericPoint B)} : Set X) = W.val := hw
  rw [hclosure]
  exact dm

#print axioms hilbert_actual_dominant_lower
end Q473Plus.Effect.Payload

