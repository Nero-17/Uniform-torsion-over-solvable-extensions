import TowerPeriod25Multiset

namespace Q473Plus.Cad

/-- The finite list of ambient images is allowed to have different acting
groups, models and multiplicity data.  Representatives are taken from the
original family of summands, even when a fibre of this family is empty. -/
theorem period26_integral_images
    {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    {D : Type} [Finite D] (X : D → Type)
    (G : D → Type) [∀ d, Group (G d)]
    (I : D → Type) (ambient : ∀ d, Multiset (I d))
    (model : ∀ d, Multiset (I d) → Type)
    [∀ d m, AddCommGroup (model d m)] [∀ d m, Module R (model d m)]
    (action : ∀ d m, G d →* (model d m ≃ₗ[R] model d m))
    (ρ : ∀ d, X d → G d →* (V ≃ₗ[R] V))
    (decompose : ∀ d (x : X d), ∃ a b : Multiset (I d), a + b = ambient d ∧
      ∃ e : V ≃ₗ[R] model d a, ∀ g v, e (ρ d x g v) = action d a g (e v)) :
    ∃ s : Set (Σ d, X d), s.Finite ∧
      ∀ d (x : X d), ∃ y ∈ s, ∃ u : V ≃ₗ[R] V,
        (fun t => u * t * u⁻¹) '' Set.range (ρ d x) =
          Set.range (ρ y.1 y.2) := by
  classical
  choose s hs cover using fun d =>
    ks_complement_image_representatives (ambient d) (model d) (action d) (ρ d)
      (decompose d)
  letI : ∀ d, Finite (s d) := fun d => (hs d).to_subtype
  let rep : (Σ d, ↥(s d)) → Σ d, X d := fun p => ⟨p.1, p.2.val⟩
  refine ⟨Set.range rep, Set.finite_range rep, ?_⟩
  intro d x
  obtain ⟨y, hy, u, _, hu⟩ := cover d x
  exact ⟨⟨d,y⟩, ⟨⟨d,⟨y,hy⟩⟩,rfl⟩, u, hu⟩

end Q473Plus.Cad
