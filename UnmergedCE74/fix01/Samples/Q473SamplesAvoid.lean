import A1010

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_sample_from_target {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    {U Y : Scheme.{0}} (ι : U ⟶ (family a).powers.W fs.length) [IsOpenImmersion ι]
    (f : U ⟶ Y) (t : Y ⟶ Spec (CommRingCat.of K))
    (hCompat : f ≫ t = ι ≫ (family a).powers.q fs.length ≫ (family a).t)
    (C : Set Y)
    (cover : ∀ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint K) ∈ C)
    (domain : V fs.length ⊆ ι '' (f ⁻¹' Cᶜ))
    (M m : ℕ) (bounds : ∀ i < fs.length, ∀ k,
      (family (fs[i]?.getD b)).occurs k → k ≤ M)
    (large : M < m) (hm : (family a).occurs m) : (family b).occurs m := by
  refine projection_exceptional_sample family a b fs V base fibres ?_ M m bounds large hm
  intro z hz mem
  obtain ⟨x, hx, ex⟩ := domain mem
  have sub : Set.range z ⊆ Set.range ι := by
    rintro _ ⟨p, rfl⟩
    exact ⟨x, ex.trans (congrArg (fun q => z q) (Subsingleton.elim _ p))⟩
  let u := IsOpenImmersion.lift ι z sub
  have fac : u ≫ ι = z := IsOpenImmersion.lift_fac ι z sub
  have sec : (u ≫ f) ≫ t = 𝟙 _ := by
    rw [Category.assoc, hCompat, ← Category.assoc, fac, hz]
  have ux : u (IsLocalRing.closedPoint K) = x := by
    apply ι.isOpenEmbedding.injective
    exact (congrArg (fun g : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length =>
      g (IsLocalRing.closedPoint K)) fac).trans ex.symm
  have hc : f (u (IsLocalRing.closedPoint K)) ∈ C := cover (u ≫ f) sec
  rw [ux] at hc
  exact hx hc

#print axioms projection_sample_from_target
end Q473Plus.Effect.FiniteProof

