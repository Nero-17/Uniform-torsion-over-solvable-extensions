import TowerPeriod25Factor
import TowerPeriod25Fixed

namespace Q473Plus.Cad

variable {U V H X : Type} [Group U] [Group V] [Group H]

theorem period26_vfactor (π : U →* V) (onto : Function.Surjective π)
    (γ : U →* H) (S : Subgroup H) (ρ : U →* Equiv.Perm X) (x : X)
    (loops : Function.Surjective (fun u : U => (↑(γ u) : H ⧸ S)))
    (connected : Function.Surjective (fun u : U => ρ u x))
    (stab : ∀ u, ρ u x = x ↔ γ u ∈ S)
    (triv : ∀ u ∈ π.ker, ∀ y, ρ u y = y) :
    ∃ σ : V →* Equiv.Perm X, ∃ e : (H ⧸ S) ≃ X,
      (∀ u, σ (π u) = ρ u) ∧ e (↑(1 : H)) = x ∧
      ∀ u : U, ∀ q : H ⧸ S, e (γ u • q) = σ (π u) (e q) := by
  obtain ⟨σ, hs, _⟩ := period25_factor π onto ρ triv
  obtain ⟨e, he, act⟩ := period25_endpoint γ S ρ x loops connected stab
  refine ⟨σ, e, hs, he, ?_⟩
  intro u q
  rw [hs, act]

theorem period26_vfactor_fixed (π : U →* V) (γ : U →* H) (S : Subgroup H)
    (σ : V →* Equiv.Perm X) (e : (H ⧸ S) ≃ X)
    (act : ∀ u : U, ∀ q : H ⧸ S, e (γ u • q) = σ (π u) (e q)) (u : U) :
    Nonempty ({q : H ⧸ S // γ u • q = q} ≃ {y : X // σ (π u) y = y}) := by
  refine ⟨Equiv.subtypeEquiv e ?_⟩
  intro q
  change γ u • q = q ↔ σ (π u) (e q) = e q
  rw [← act, e.injective.eq_iff]

end Q473Plus.Cad
