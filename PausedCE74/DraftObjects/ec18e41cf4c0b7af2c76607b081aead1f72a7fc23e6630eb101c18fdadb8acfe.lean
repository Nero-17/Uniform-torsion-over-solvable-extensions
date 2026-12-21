import Q473SamplesCanonical

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_canonical_reindexed_bounds {K α β : Type} [Field K]
    (F : Payload.GeometricFamily K) (n : ℕ)
    (V : ∀ i, Set ↥(F.powers.W i))
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W n,
      z ≫ F.powers.q n ≫ F.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ V n)
    (family : α → Payload.GeometricFamily K) (ρ : β → α)
    (b : β) (fs : List β) (len : fs.length = n)
    (base : family (ρ b) = F.powers.basePart V)
    (fibres : ∀ i < n, family ((fs.map ρ)[i]?.getD (ρ b)) = F.powers.fibrePart V i)
    (cost : β → ℕ)
    (subtree : ∀ j ∈ b :: fs, ∀ k, (family (ρ j)).occurs k → k ≤ cost j)
    (m : ℕ) (hm : F.occurs m) :
    m ≤ max (cost b) ((Finset.range n).sup (fun i => cost (fs[i]?.getD b))) := by
  refine projection_bound_canonical_children F n V avoid (cost b)
    ((Finset.range n).sup (fun i => cost (fs[i]?.getD b))) ?_ ?_ m hm
  · intro k hk
    rw [← base] at hk
    exact subtree b (by simp) k hk
  · intro i hi k hk
    have hfs : i < fs.length := by omega
    have mem : fs[i]?.getD b ∈ b :: fs := by
      rw [List.getElem?_eq_getElem hfs, Option.getD_some]
      exact List.mem_cons_of_mem _ (List.getElem_mem hfs)
    have key : (fs.map ρ)[i]?.getD (ρ b) = ρ (fs[i]?.getD b) := by
      rw [List.getElem?_map]
      cases fs[i]? <;> rfl
    rw [← fibres i hi, key] at hk
    exact (subtree _ mem k hk).trans
      (Finset.le_sup (f := fun j => cost (fs[j]?.getD b)) (Finset.mem_range.mpr hi))

end Q473Plus.Effect.FiniteProof
