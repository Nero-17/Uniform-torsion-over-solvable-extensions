import IImageZarhin

namespace Q473Plus.Cad

/-- Transport of a conjugate image between two choices of Tate lattice. -/
private theorem zarhinTransport473 {R V U : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]
    (a b : V ≃ₗ[R] U) (S T : Set (V ≃ₗ[R] V))
    (h : (fun t : V ≃ₗ[R] V => a.symm.trans (t.trans a)) '' S =
         (fun t : V ≃ₗ[R] V => b.symm.trans (t.trans b)) '' T) :
    ∃ e : V ≃ₗ[R] V, (fun t => e * t * e⁻¹) '' S = T := by
  refine ⟨a.trans b.symm, ?_⟩
  have cancel (s t : V ≃ₗ[R] V)
      (eq : a.symm.trans (s.trans a) = b.symm.trans (t.trans b)) :
      (a.trans b.symm) * s * (a.trans b.symm)⁻¹ = t := by
    apply LinearEquiv.ext
    intro x
    apply b.injective
    have hx := congrArg (fun u : U ≃ₗ[R] U => u (b x)) eq
    change a (s (a.symm (b x))) = b (t (b.symm (b x))) at hx
    change b (b.symm (a (s (a.symm (b x))))) = b (t x)
    rw [b.apply_symm_apply]
    rwa [b.symm_apply_apply] at hx
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    have mem : a.symm.trans (s.trans a) ∈
        (fun t : V ≃ₗ[R] V => a.symm.trans (t.trans a)) '' S := ⟨s, hs, rfl⟩
    rw [h] at mem
    obtain ⟨u, hu, eq⟩ := mem
    change (a.trans b.symm) * s * (a.trans b.symm)⁻¹ ∈ T
    rw [cancel s u eq.symm]
    exact hu
  · intro ht
    have mem : b.symm.trans (t.trans b) ∈
        (fun t : V ≃ₗ[R] V => b.symm.trans (t.trans b)) '' T := ⟨t, ht, rfl⟩
    rw [← h] at mem
    obtain ⟨s, hs, eq⟩ := mem
    exact ⟨s, hs, cancel s t eq⟩

/-- A principal-family representative need not be a Zarhin product.
Choose a member of the original family in each inhabited fibre of the
representative map before taking the invariant first factor. -/
theorem zarhin_family_images473 (p : ℕ) [Fact p.Prime] {V W U X Y : Type*}
    [AddCommGroup V] [Module ℤ_[p] V] [Module.Finite ℤ_[p] V]
    [AddCommGroup W] [Module ℤ_[p] W] [Module.Finite ℤ_[p] W]
    [AddCommGroup U] [Module ℤ_[p] U]
    {G : X → Type*} [∀ x, Group (G x)]
    (ρ : ∀ x, G x →* (V ≃ₗ[ℤ_[p]] V)) (σ : ∀ x, G x →* (W ≃ₗ[ℤ_[p]] W))
    (principal : Y → Set (U ≃ₗ[ℤ_[p]] U))
    (product : X → Y)
    (tate : ∀ x : X, (Fin 4 → V × W) ≃ₗ[ℤ_[p]] U)
    (compat : ∀ x, (fun t : (Fin 4 → V × W) ≃ₗ[ℤ_[p]] (Fin 4 → V × W) =>
      (tate x).symm.trans (t.trans (tate x))) ''
      Set.range (zarhinRep473 (ρ x) (σ x)) = principal (product x))
    (finite : ∃ s : Set Y, s.Finite ∧ ∀ y, ∃ z ∈ s, ∃ u : U ≃ₗ[ℤ_[p]] U,
      (fun t => u * t * u⁻¹) '' principal y = principal z) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ e : V ≃ₗ[ℤ_[p]] V,
      (fun t => e * t * e⁻¹) '' Set.range (ρ x) = Set.range (ρ y) := by
  classical
  apply zarhin_finite_images p ρ σ
  obtain ⟨s, hs, cover⟩ := finite
  choose f hf u hu using fun x => cover (product x)
  have hfin : (Set.range f).Finite := hs.subset (by
    rintro _ ⟨x, rfl⟩
    exact hf x)
  let _ := hfin.fintype
  choose rep hrep using fun z : Set.range f => z.property
  have image (x : X) :
      (fun t : (Fin 4 → V × W) ≃ₗ[ℤ_[p]] (Fin 4 → V × W) =>
        ((tate x).trans (u x)).symm.trans (t.trans ((tate x).trans (u x)))) ''
        Set.range (zarhinRep473 (ρ x) (σ x)) = principal (f x) := by
    rw [← hu x, ← compat x, Set.image_image]
    rfl
  refine ⟨Set.range rep, Set.finite_range _, fun x => ?_⟩
  let z : Set.range f := ⟨f x, x, rfl⟩
  refine ⟨rep z, ⟨z, rfl⟩, ?_⟩
  apply zarhinTransport473 ((tate x).trans (u x)) ((tate (rep z)).trans (u (rep z)))
  rw [image, image, hrep z]

end Q473Plus.Cad
