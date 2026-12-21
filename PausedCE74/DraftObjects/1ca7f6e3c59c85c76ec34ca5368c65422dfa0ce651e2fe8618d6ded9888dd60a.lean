import A1010

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_exceptional_sample_reindex {K α β : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (ρ : β → α)
    (renamed : β → Payload.GeometricFamily K)
    (same : ∀ j, renamed j = family (ρ j))
    (a b : β) (fs : List β)
    (V : ∀ i, Set ↥((family (ρ a)).powers.W i))
    (base : family (ρ b) = (family (ρ a)).powers.basePart V)
    (fibres : ∀ i < (fs.map ρ).length,
      family ((fs.map ρ)[i]?.getD (ρ b)) = (family (ρ a)).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family (ρ a)).powers.W fs.length,
      z ≫ (family (ρ a)).powers.q fs.length ≫ (family (ρ a)).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (M m : ℕ) (bounds : ∀ i < fs.length, ∀ k,
      (renamed (fs[i]?.getD b)).occurs k → k ≤ M)
    (large : M < m) (hm : (renamed a).occurs m) : (renamed b).occurs m := by
  have h : renamed = fun j => family (ρ j) := funext same
  subst renamed
  refine projection_exceptional_sample (fun j => family (ρ j)) a b fs V base ?_
    avoid M m bounds large hm
  intro i hi
  have child := fibres i (by simpa using hi)
  have key : (fs.map ρ)[i]?.getD (ρ b) = ρ (fs[i]?.getD b) := by
    rw [List.getElem?_map]
    cases fs[i]? <;> rfl
  rw [key] at child
  exact child

end Q473Plus.Effect.FiniteProof
