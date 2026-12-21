import ITateProd
import Q473Tate8

namespace Q473Plus.Cad
open Q473.ITateProd

/-- On compatible sequences the first Zarhin projection is the
coordinate projection at every level, including level zero. -/
theorem zarhin_tower_projector473
    {R G M N : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : ℕ)
    (f : G → M →+ M) (k : G → N →+ N)
    (ρ : G →* (tower R p M ≃ₗ[R] tower R p M))
    (σ : G →* (tower R p N ≃ₗ[R] tower R p N))
    (τ : G →* (tower R p (Fin 4 → M × N) ≃ₗ[R] tower R p (Fin 4 → M × N)))
    (hm : ∀ g x, ρ g x = onTower R p (f g) x)
    (hn : ∀ g x, σ g x = onTower R p (k g) x)
    (ht : ∀ g x, τ g x = onTower R p (diagonal M N (f g) (k g)) x) :
    let c := zarhinEquiv R p M N
    let i := c.symm.toLinearMap.comp (zarhinIn53 R (tower R p M) (tower R p N))
    let r := (zarhinOut53 R (tower R p M) (tower R p N)).comp c.toLinearMap
    r.comp i = LinearMap.id ∧
    i.comp r ∈ frameCommutant τ ∧
    (i.comp r).comp (i.comp r) = i.comp r ∧
    LinearMap.range (i.comp r) = LinearMap.range i ∧
    LinearMap.ker (i.comp r) = LinearMap.ker r ∧
    (∀ x n, (r x).val n = (x.val n 0).1) ∧
    (∀ g v, r (τ g (i v)) = ρ g v) := by
  have equiv (g : G) (x : tower R p (Fin 4 → M × N)) (j : Fin 4) :
      zarhinEquiv R p M N (τ g x) j =
        (ρ g (zarhinEquiv R p M N x j).1, σ g (zarhinEquiv R p M N x j).2) := by
    rw [ht, hm, hn]
    exact zarhinEquiv_equivariant R p M N (f g) (k g) x j
  obtain ⟨hs, hc, hp, him, hk, _, ha⟩ :=
    zarhin_transport_projector473 ρ σ τ (zarhinEquiv R p M N)
      (fun g x j => congrArg Prod.fst (equiv g x j))
      (fun g x j => congrArg Prod.snd (equiv g x j))
  exact ⟨hs, hc, hp, him, hk, fun _ _ => rfl, ha⟩

end Q473Plus.Cad
