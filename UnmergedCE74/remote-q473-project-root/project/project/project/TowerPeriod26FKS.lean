import TowerPeriod25Multiset

namespace Q473Plus.Cad

variable {R : Type*} [CommRing R] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module R V]
  {I X : Type*}

/-- Read a Krull-Schmidt matching of the concatenated lists of
indecomposables as a submultiset, retaining the intertwiner on V. -/
theorem fks_finite_representatives
    (pieces : List I)
    (model : Multiset I → Type*) [∀ m, AddCommGroup (model m)]
    [∀ m, Module R (model m)]
    (action : ∀ m, G →* (model m ≃ₗ[R] model m))
    (ρ : X → G →* (V ≃ₗ[R] V))
    (part rest : X → List I)
    (matching : ∀ x, (part x ++ rest x).Perm pieces)
    (e : ∀ x, V ≃ₗ[R] model (part x : Multiset I))
    (he : ∀ x g v, e x (ρ x g v) = action (part x : Multiset I) g (e x v)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ u : V ≃ₗ[R] V,
      (∀ g, u * ρ x g * u⁻¹ = ρ y g) ∧
      (fun t => u * t * u⁻¹) '' Set.range (ρ x) = Set.range (ρ y) := by
  apply ks_complement_image_representatives (pieces : Multiset I) model action ρ
  intro x
  refine ⟨(part x : Multiset I), (rest x : Multiset I), ?_, e x, he x⟩
  exact Multiset.coe_eq_coe.mpr (matching x)

end Q473Plus.Cad
