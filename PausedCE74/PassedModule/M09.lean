import L09
import Q473VolumeDiscFibreFinite
open Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem volume_disc_fibre_list_drop {K : Type*} [Field K] {P C : Type}
    [Group P] [Fintype C] [DecidableEq C]
    (t : P) (ε length : ℚ) (short : ε * length < 1)
    (ray : C → Ray) (e : C → ℕ)
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (rays : List C) (covers : ∀ c, (ray c).marked ε → c ∈ rays)
    (R : C → Type*) [∀ c, CommRing (R c)] [∀ c, IsDomain (R c)]
    [∀ c, Algebra K (R c)] (z : ∀ c, R c) (hz : ∀ c, z c ≠ 0)
    (B : Type*) [CommRing B] [Algebra K B] [Module.Finite K B]
    (m : C → Ideal B)
    (quot : ∀ c : ↥(Finset.univ.filter fun c => (ray c).marked ε),
      (B ⧸ m c.val) ≃ₐ[K] (R c.val ⧸ (Ideal.span {z c.val} : Ideal (R c.val))))
    {F : Type*} [AddCommGroup F] [Module K F]
    (split : F ≃ₗ[K] markedRayQuotients ray ε e R z)
    (r : ℕ) (p q : Polynomial ℝ)
    (lower : (p - Polynomial.C (finrank K F : ℝ) * q).degree < (r : WithBot ℕ)) :
    let mass := ∑ c ∈ rays.toFinset.filter (fun c => (ray c).marked ε),
      e c * finrank K (B ⧸ m c)
    finrank K F = mass ∧
      (p - Polynomial.C (mass : ℝ) * q).degree < (r : WithBot ℕ) := by
  let marked := Finset.univ.filter fun c => (ray c).marked ε
  let deg := fun c => finrank K (B ⧸ m c)
  let V := fun c : ↥marked => R c.val ⧸ (Ideal.span {z c.val} : Ideal (R c.val)) ^ e c.val
  let inclusion : ∀ c : ↥marked, V c →ₗ[K] (∀ i, V i) := fun c => LinearMap.single K V c
  have result := volume_disc_finite_fibre_drop (K := K) (F := F)
    t ε length short ray e deg hl he hf ho marked (by simp [marked])
    (fun c => R c.val) (fun c => z c.val) (fun c => hz c.val)
    B (fun c => m c.val) quot (fun _ => rfl)
    (fun c => (LinearMap.proj c).comp split.toLinearMap)
    (fun c => split.symm.toLinearMap.comp (inclusion c))
    (by
      intro x h
      apply split.injective
      rw [map_zero]
      funext c
      exact h c)
    (by
      intro c x
      change split (split.symm (inclusion c x)) c = x
      rw [split.apply_symm_apply]
      change (Pi.single c x : ∀ i, V i) c = x
      simp)
    (by
      intro c b h x
      change split (split.symm (inclusion b x)) c = 0
      rw [split.apply_symm_apply]
      change (Pi.single b x : ∀ i, V i) c = 0
      simp [h])
    r p q lower
  let localized := rays.toFinset.filter fun c => (ray c).marked ε
  have membership : ∀ c, c ∈ discMarked t ((ε * length : ℚ) : ℝ) e ↔ c ∈ localized := by
    rw [← short_branch_marking t ε length short ray e hl he hf ho]
    intro c
    simp only [localized, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun h => ⟨covers c h, h⟩, And.right⟩
  let matchRay : ↥(discMarked t ((ε * length : ℚ) : ℝ) e) ≃ ↥localized :=
    { toFun := fun c => ⟨c.val, (membership c.val).mp c.property⟩
      invFun := fun c => ⟨c.val, (membership c.val).mpr c.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have massEq := localized_ray_mass_equiv _ localized matchRay e deg e deg (fun _ => rfl)
  rw [massEq] at result
  exact result

end Q473Plus.Cad

