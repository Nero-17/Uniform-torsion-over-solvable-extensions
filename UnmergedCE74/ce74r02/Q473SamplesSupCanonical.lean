import Q473SamplesCanonical

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_exists_bound_canonical_children {K : Type} [Field K]
    (F : Payload.GeometricFamily K) (n : ℕ)
    (V : ∀ i, Set ↥(F.powers.W i))
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W n,
      z ≫ F.powers.q n ≫ F.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V n)
    (base : ∃ B : ℕ, ∀ k, (F.powers.basePart V).occurs k → k ≤ B)
    (children : ∀ i < n, ∃ M : ℕ, ∀ k, (F.powers.fibrePart V i).occurs k → k ≤ M) :
    ∃ N : ℕ, ∀ m, F.occurs m → m ≤ N := by
  obtain ⟨B, hb⟩ := base
  have witnesses : ∀ i : Fin n, ∃ M : ℕ, ∀ k,
      (F.powers.fibrePart V i.val).occurs k → k ≤ M :=
    fun i => children i.val i.isLt
  obtain ⟨cost, hc⟩ := Classical.axiomOfChoice witnesses
  refine ⟨max B (Finset.univ.sup cost), ?_⟩
  apply projection_bound_canonical_children F n V avoid B (Finset.univ.sup cost) hb
  intro i hi k hk
  exact (hc ⟨i, hi⟩ k hk).trans
    (Finset.le_sup (f := cost) (Finset.mem_univ (⟨i, hi⟩ : Fin n)))

#print axioms projection_exists_bound_canonical_children
end Q473Plus.Effect.FiniteProof
