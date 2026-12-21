import Mathlib

namespace Q473Plus.Cad

noncomputable section

variable {K L G : Type*} [Field K] [Field L] [Algebra K L] [Group G]

def orbitCoordinate (χ : (L ≃ₐ[K] L) →* G) (α : L) (g : G) : L := by
  classical
  exact if h : ∃ σ, χ σ = g then (Classical.choose h) α else 0

theorem orbitCoordinate_image (χ : (L ≃ₐ[K] L) →* G)
    (hinj : Function.Injective χ) (α : L) (σ : L ≃ₐ[K] L) :
    orbitCoordinate χ α (χ σ) = σ α := by
  classical
  have h : ∃ τ, χ τ = χ σ := ⟨σ, rfl⟩
  unfold orbitCoordinate
  rw [dif_pos h, hinj (Classical.choose_spec h)]

theorem orbitCoordinate_equivariant (χ : (L ≃ₐ[K] L) →* G)
    (hinj : Function.Injective χ) (α : L) (τ : L ≃ₐ[K] L) (g : G) :
    orbitCoordinate χ α (χ τ * g) = τ (orbitCoordinate χ α g) := by
  classical
  by_cases h : ∃ σ, χ σ = g
  · obtain ⟨σ, rfl⟩ := h
    rw [← map_mul, orbitCoordinate_image χ hinj,
      orbitCoordinate_image χ hinj]
    rfl
  · have h' : ¬ ∃ σ, χ σ = χ τ * g := by
      rintro ⟨σ, he⟩
      exact h ⟨τ⁻¹ * σ, by rw [map_mul, map_inv, he, inv_mul_cancel_left]⟩
    unfold orbitCoordinate
    rw [dif_neg h', dif_neg h, map_zero]

theorem orbitCoordinate_free (χ : (L ≃ₐ[K] L) →* G)
    (hinj : Function.Injective χ) (α : L) (hne : α ≠ 0)
    (hfree : ∀ σ : L ≃ₐ[K] L, σ α = α → σ = 1)
    (g : G) (hg : orbitCoordinate χ α g = orbitCoordinate χ α 1) :
    g = 1 := by
  classical
  have h1 : orbitCoordinate χ α 1 = α := by
    simpa only [map_one, AlgEquiv.one_apply] using
      orbitCoordinate_image χ hinj α 1
  rw [h1] at hg
  by_cases h : ∃ σ, χ σ = g
  · obtain ⟨σ, rfl⟩ := h
    rw [orbitCoordinate_image χ hinj] at hg
    rw [hfree σ hg, map_one]
  · unfold orbitCoordinate at hg
    rw [dif_neg h] at hg
    exact (hne hg.symm).elim

def orbitFrame (χ : (L ≃ₐ[K] L) →* G) (α : L) (g : G) : G → L :=
  fun j => orbitCoordinate χ α (g * j)

theorem orbitFrame_equivariant (χ : (L ≃ₐ[K] L) →* G)
    (hinj : Function.Injective χ) (α : L)
    (τ : L ≃ₐ[K] L) (g j : G) :
    orbitFrame χ α (χ τ * g) j = τ (orbitFrame χ α g j) := by
  unfold orbitFrame
  rw [mul_assoc, orbitCoordinate_equivariant χ hinj]

theorem orbitFrame_injective (χ : (L ≃ₐ[K] L) →* G)
    (hinj : Function.Injective χ) (α : L) (hne : α ≠ 0)
    (hfree : ∀ σ : L ≃ₐ[K] L, σ α = α → σ = 1) :
    Function.Injective (orbitFrame χ α) := by
  intro g h he
  have hx := congrFun he h⁻¹
  unfold orbitFrame at hx
  rw [mul_inv_cancel] at hx
  exact mul_inv_eq_one.mp (orbitCoordinate_free χ hinj α hne hfree _ hx)

end

end Q473Plus.Cad
