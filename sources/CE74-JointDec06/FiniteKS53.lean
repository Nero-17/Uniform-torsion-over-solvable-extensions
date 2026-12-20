import TowerPeriod26FKS

namespace Q473Plus.Cad

theorem fks_sigma_finite_representatives
    {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    {ι : Type*} [Finite ι] {I X G : ι → Type*} [∀ i, Group (G i)]
    (pieces : ∀ i, List (I i))
    (model : ∀ i, Multiset (I i) → Type*)
    [∀ i m, AddCommGroup (model i m)] [∀ i m, Module R (model i m)]
    (action : ∀ i m, G i →* (model i m ≃ₗ[R] model i m))
    (ρ : ∀ i, X i → G i →* (V ≃ₗ[R] V))
    (part rest : ∀ i, X i → List (I i))
    (matching : ∀ i x, (part i x ++ rest i x).Perm (pieces i))
    (e : ∀ i x, V ≃ₗ[R] model i (part i x : Multiset (I i)))
    (he : ∀ i x g v, e i x (ρ i x g v) =
      action i (part i x : Multiset (I i)) g (e i x v)) :
    ∃ s : Set (Σ i, X i), s.Finite ∧ ∀ i (x : X i), ∃ y : X i,
      (⟨i, y⟩ : Σ i, X i) ∈ s ∧ ∃ u : V ≃ₗ[R] V,
        (∀ g, u * ρ i x g * u⁻¹ = ρ i y g) ∧
        (fun t => u * t * u⁻¹) '' Set.range (ρ i x) = Set.range (ρ i y) := by
  classical
  choose s hs using fun i =>
    fks_finite_representatives (pieces i) (model i) (action i) (ρ i)
      (part i) (rest i) (matching i) (e i) (he i)
  refine ⟨⋃ i, (Sigma.mk i : X i → Σ j, X j) '' s i,
    Set.finite_iUnion (fun i => (hs i).1.image _), ?_⟩
  intro i x
  obtain ⟨y, hy, hu⟩ := (hs i).2 x
  exact ⟨y, Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩, hu⟩

end Q473Plus.Cad
