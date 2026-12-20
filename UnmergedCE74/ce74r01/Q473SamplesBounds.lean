import A1010

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_sample_child_bound {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (cost : α → ℕ)
    (baseBound : ∀ m, (family b).occurs m → m ≤ cost b)
    (child : ∀ i < fs.length, ∀ k, (family (fs[i]?.getD b)).occurs k →
      k ≤ cost (fs[i]?.getD b))
    (m : ℕ) (hm : (family a).occurs m) :
    m ≤ max (cost b) ((Finset.range fs.length).sup (fun i => cost (fs[i]?.getD b))) := by
  let M := (Finset.range fs.length).sup (fun i => cost (fs[i]?.getD b))
  have bounds : ∀ i < fs.length, ∀ k, (family (fs[i]?.getD b)).occurs k → k ≤ M := by
    intro i hi k hk
    exact (child i hi k hk).trans
      (Finset.le_sup (f := fun j => cost (fs[j]?.getD b)) (Finset.mem_range.mpr hi))
  by_cases h : M < m
  · exact le_max_of_le_left (baseBound m
      (projection_exceptional_sample family a b fs V base fibres avoid M m bounds h hm))
  · exact le_max_of_le_right (Nat.le_of_not_gt h)

#print axioms projection_sample_child_bound
end Q473Plus.Effect.FiniteProof
