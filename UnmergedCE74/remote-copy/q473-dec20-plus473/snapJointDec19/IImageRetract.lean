import Mathlib

namespace Q473Plus.Cad

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

theorem image_retract_equiv
    (i j : V →ₗ[R] W) (r s : W →ₗ[R] V)
    (hi : ∀ v, r (i v) = v) (hj : ∀ v, s (j v) = v)
    (u : W ≃ₗ[R] W) (hu : ∀ w, u (i (r w)) = j (s (u w))) :
    ∃ e : V ≃ₗ[R] V, ∀ v, j (e v) = u (i v) := by
  have a (v : V) : j (s (u (i v))) = u (i v) := by rw [← hu, hi]
  have b (v : V) : i (r (u.symm (j v))) = u.symm (j v) := by
    apply u.injective
    rw [hu, u.apply_symm_apply, hj]
  let e : V ≃ₗ[R] V :=
    { s.comp (u.toLinearMap.comp i) with
      invFun := fun v => r (u.symm (j v))
      left_inv := by
        intro v
        change r (u.symm (j (s (u (i v))))) = v
        rw [a, u.symm_apply_apply, hi]
      right_inv := by
        intro v
        change s (u (i (r (u.symm (j v))))) = v
        rw [b, u.apply_symm_apply, hj] }
  exact ⟨e, a⟩

theorem image_retract_conjugacy {G H : Type*} [Group G] [Group H]
    (ρ : G →* (V ≃ₗ[R] V)) (σ : H →* (V ≃ₗ[R] V))
    (τ : G →* (W ≃ₗ[R] W)) (υ : H →* (W ≃ₗ[R] W))
    (i j : V →ₗ[R] W) (r s : W →ₗ[R] V)
    (hi : ∀ v, r (i v) = v) (hj : ∀ v, s (j v) = v)
    (ha : ∀ g v, i (ρ g v) = τ g (i v)) (hb : ∀ h v, j (σ h v) = υ h (j v))
    (same : Set.range τ = Set.range υ)
    (u : W ≃ₗ[R] W) (hu : ∀ w, u (i (r w)) = j (s (u w)))
    (comm : ∀ g w, u (τ g w) = τ g (u w)) :
    ∃ e : V ≃ₗ[R] V, (fun t => e * t * e⁻¹) '' Set.range ρ = Set.range σ := by
  obtain ⟨e, he⟩ := image_retract_equiv i j r s hi hj u hu
  have inj : Function.Injective j := Function.LeftInverse.injective (g := s) hj
  have eq (g : G) (h : H) (p : τ g = υ h) : e * ρ g * e⁻¹ = σ h := by
    apply LinearEquiv.ext
    intro v
    apply inj
    change j (e (ρ g (e.symm v))) = j (σ h v)
    rw [he, ha, comm, p, ← he, e.apply_symm_apply, hb]
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨g,rfl⟩,rfl⟩
    have mem : τ g ∈ Set.range υ := by rw [← same]; exact ⟨g,rfl⟩
    obtain ⟨h,p⟩ := mem
    exact ⟨h, (eq g h p.symm).symm⟩
  · rintro _ ⟨h,rfl⟩
    have mem : υ h ∈ Set.range τ := by rw [same]; exact ⟨h,rfl⟩
    obtain ⟨g,p⟩ := mem
    exact ⟨ρ g, ⟨g,rfl⟩, eq g h p⟩

end Q473Plus.Cad
