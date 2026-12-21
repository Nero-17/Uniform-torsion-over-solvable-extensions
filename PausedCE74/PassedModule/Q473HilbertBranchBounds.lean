import Q473HilbertBranchOrder
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import CommonRatio

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_branch_dimensions_bounds473
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (pureDim : ∀ Z W : irreducibleComponents X,
      topologicalKrullDim Z.val = topologicalKrullDim W.val)
    (generic : ∀ Z : irreducibleComponents X, ∃ z : X, IsGenericPoint z Z.val)
    [LocallyOfFiniteType g]
    [∀ Z : irreducibleComponents X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {k : Type} [Field k] [Algebra k Y.functionField]
    (targetDim : ∃ n : ℕ, (n : Cardinal) ≤ Algebra.trdeg k Y.functionField ∧
      topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (fields : ∀ W : irreducibleComponents X, ∀ w : X, IsGenericPoint w W.val →
      g w = genericPoint Y → ∃ (B : Scheme.{0}) (_ : IsIntegral B),
        ∃ _ : Algebra k B.functionField, Nonempty (Y.functionField →ₐ[k] B.functionField) ∧
        ∃ m : ℕ, Algebra.trdeg k B.functionField ≤ m ∧ topologicalKrullDim W.val = m)
    (dropDim : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∀ Z : irreducibleComponents X, ∀ z : X, IsGenericPoint z Z.val →
      g z = genericPoint Y ∧ topologicalKrullDim Z.val =
        topologicalKrullDim (closure ({g z} : Set Y)) := by
  obtain ⟨a, ha⟩ := bij.2 (genericPoint Y)
  let W : irreducibleComponents X :=
    ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a⟩
  obtain ⟨w, hw⟩ := generic W
  have hit : g w = genericPoint Y := by
    have aw : a ∈ closure ({w} : Set X) := by
      change closure ({w} : Set X) = W.val at hw
      rw [hw]
      exact mem_irreducibleComponent
    have sub : closure ({w} : Set X) ⊆ g ⁻¹' closure ({g w} : Set Y) := by
      apply closure_minimal _ (isClosed_closure.preimage g.continuous)
      exact Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton _))
    have hy : g a ∈ closure ({g w} : Set Y) := sub aw
    rw [ha] at hy
    have eq : closure ({genericPoint Y} : Set Y) = closure ({g w} : Set Y) := by
      apply Set.Subset.antisymm
      · exact closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure
      · rw [show closure ({genericPoint Y} : Set Y) = Set.univ from genericPoint_spec Y]
        exact Set.subset_univ _
    by_contra hn
    have bad := dropDim (g w) hn
    rw [eq] at bad
    exact lt_irrefl _ bad
  obtain ⟨n, hn, dn⟩ := targetDim
  obtain ⟨B, hB, alg, ⟨emb⟩, m, hm, dm⟩ := fields W w hw hit
  letI : IsIntegral B := hB
  letI : Algebra k B.functionField := alg
  have bound := trdeg_le_of_injective emb emb.injective
  have nm : n ≤ m := by exact_mod_cast hn.trans (bound.trans hm)
  have reverse : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) ≤
      topologicalKrullDim W.val := by
    rw [dn, dm]
    exact_mod_cast nm
  intro Z z hz
  have upper := (hilbert_branch_image_bound g bij.1 Z z hz).2
  have lower := reverse.trans (pureDim W Z).le
  have h : g z = genericPoint Y := by
    by_contra bad
    exact (not_lt_of_ge (lower.trans upper)) (dropDim (g z) bad)
  refine ⟨h, le_antisymm upper ?_⟩
  rw [h]
  exact lower
end Q473Plus.Effect.Payload
