import Q473Plus.Cad.RegularOpen

open PrimeSpectrum TopologicalSpace
namespace Q473Plus.Cad

theorem regular_cover {G R : Type*} [Group G] [Fintype G] [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (σ : G →* (R ≃ₐ[ℚ] R)) (c : G → R)
    (coord : ∀ u x : G, σ u (c x) = c (x * u⁻¹)) :
    ∃ (n : ℕ) (f : Fin n → R), (∀ i g, σ g (f i) = f i) ∧
      (∀ i, (basicOpen (f i) : Set _) ⊆ regularOpen c) ∧
      ∀ x ∈ regularOpen c, ∃ i, x ∈ basicOpen (f i) := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℚ R
  choose f inv mem sub using fun p : ↥(regularOpen c) =>
    regularOpen_basic σ c coord p.val p.property
  obtain ⟨t,ht⟩ := (NoetherianSpace.isCompact (regularOpen c)).elim_finite_subcover
    (fun p => (basicOpen (f p) : Set (PrimeSpectrum R)))
    (fun p => (basicOpen _).isOpen)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩, mem ⟨p,hp⟩⟩)
  refine ⟨t.card,fun i => f (t.equivFin.symm i).val,fun i => inv _,fun i => sub _,?_⟩
  intro x hx
  obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine ⟨t.equivFin ⟨p,hp⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  exact h

end Q473Plus.Cad


