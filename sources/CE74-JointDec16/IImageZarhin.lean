import IImageGlobal
import IIdemPadic
import ITateAction
import ITateSplit

namespace Q473Plus.Cad

theorem zarhin_finite_images (p : ℕ) [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module ℤ_[p] V] [Module.Finite ℤ_[p] V]
    [AddCommGroup W] [Module ℤ_[p] W] [Module.Finite ℤ_[p] W]
    {G : X → Type*} [∀ x, Group (G x)]
    (ρ : ∀ x, G x →* (V ≃ₗ[ℤ_[p]] V)) (σ : ∀ x, G x →* (W ≃ₗ[ℤ_[p]] W))
    (large : ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s,
      ∃ u : (Fin 4 → V × W) ≃ₗ[ℤ_[p]] (Fin 4 → V × W),
        (fun t => u * t * u⁻¹) '' Set.range (zarhinRep473 (ρ x) (σ x)) =
          Set.range (zarhinRep473 (ρ y) (σ y))) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ e : V ≃ₗ[ℤ_[p]] V,
      (fun t => e * t * e⁻¹) '' Set.range (ρ x) = Set.range (ρ y) := by
  classical
  obtain ⟨s,hs,h⟩ := large
  choose y hy u hu using h
  let τ := fun x => ((MulAut.conj (u x)).toMonoidHom).comp (zarhinRep473 (ρ x) (σ x))
  have fin : (Set.range fun x => (τ x).range).Finite := by
    apply (hs.image (fun x => (zarhinRep473 (ρ x) (σ x)).range)).subset
    rintro _ ⟨x,rfl⟩
    refine ⟨y x, hy x, ?_⟩
    apply SetLike.coe_injective
    change Set.range (zarhinRep473 (ρ (y x)) (σ (y x))) = Set.range (τ x)
    rw [← hu x]
    ext a
    constructor
    · rintro ⟨_, ⟨g,rfl⟩, rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨_, ⟨g,rfl⟩, rfl⟩
  have split (x : X) := zarhinTateRetract (ρ x) (σ x) (τ x) (u x).symm (by
    intro g v
    change (u x).symm (u x (zarhinRep473 (ρ x) (σ x) g ((u x).symm v))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl)
  choose i r hi ha hb using split
  letI := idem_padic_finite p
  exact finite_retract_images (IsLocalRing.maximalIdeal ℤ_[p])
    (idem_padic_jacobson p) ρ τ i r hi ha hb fin

end Q473Plus.Cad
