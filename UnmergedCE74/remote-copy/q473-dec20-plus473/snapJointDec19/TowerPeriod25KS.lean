import Mathlib

namespace Q473Plus.Cad

variable {R : Type*} [CommRing R] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module R V]
  {W : Type*} [AddCommGroup W] [Module R W]

/-- Two integral identifications with the same sum of indecomposables
give a single change of basis for the whole image. -/
theorem summand_integral_conjugacy
    (ρ σ : G →* (V ≃ₗ[R] V)) (τ : G →* (W ≃ₗ[R] W))
    (e f : V ≃ₗ[R] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x))
    (hf : ∀ g x, f (σ g x) = τ g (f x)) :
    ∃ u : V ≃ₗ[R] V, (∀ g, u * ρ g * u⁻¹ = σ g) ∧
      (fun t => u * t * u⁻¹) '' Set.range ρ = Set.range σ := by
  let u := e.trans f.symm
  have hu (g : G) (x : V) : u (ρ g x) = σ g (u x) := by
    apply f.injective
    rw [hf]
    change f (f.symm (e (ρ g x))) = τ g (f (f.symm (e x)))
    rw [f.apply_symm_apply, f.apply_symm_apply, he]
  have hc (g : G) : u * ρ g * u⁻¹ = σ g := by
    ext x
    change u (ρ g (u.symm x)) = σ g x
    rw [hu, u.apply_symm_apply]
  refine ⟨u, hc, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (hc g).symm⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨ρ g, ⟨g, rfl⟩, hc g⟩

/-- The model for a submultiset can have arbitrary rank. Only submultisets
realised on V contribute representatives, all taken from the original family. -/
theorem finite_integral_summand_representatives
    {I X : Type*} (pieces : Multiset I)
    (model : Multiset I → Type*) [∀ m, AddCommGroup (model m)]
    [∀ m, Module R (model m)]
    (action : ∀ m, G →* (model m ≃ₗ[R] model m))
    (ρ : X → G →* (V ≃ₗ[R] V))
    (split : ∀ x, ∃ m ≤ pieces, ∃ e : V ≃ₗ[R] model m,
      ∀ g v, e (ρ x g v) = action m g (e v)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ u : V ≃ₗ[R] V,
      (∀ g, u * ρ x g * u⁻¹ = ρ y g) ∧
      (fun t => u * t * u⁻¹) '' Set.range (ρ x) = Set.range (ρ y) := by
  classical
  choose m hm e he using split
  have hfin : (Set.range m).Finite := by
    apply pieces.powerset.toFinset.finite_toSet.subset
    rintro _ ⟨x, rfl⟩
    simpa only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset] using hm x
  let representative : Set.range m → X := fun a => Classical.choose a.property
  refine ⟨Set.range representative, ?_, ?_⟩
  · letI := hfin.fintype
    exact Set.finite_range representative
  · intro x
    let a : Set.range m := ⟨m x, x, rfl⟩
    let y := representative a
    have h : m y = m x := Classical.choose_spec a.property
    have hmodel : ∃ f : V ≃ₗ[R] model (m x),
        ∀ g v, f (ρ y g v) = action (m x) g (f v) := by
      rw [← h]
      exact ⟨e y, he y⟩
    obtain ⟨f, hf⟩ := hmodel
    exact ⟨y, ⟨a, rfl⟩, summand_integral_conjugacy
      (ρ x) (ρ y) (action (m x)) (e x) f (he x) hf⟩

end Q473Plus.Cad
