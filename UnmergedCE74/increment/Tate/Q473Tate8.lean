import FiniteProjector53
import FiniteZarhin53

namespace Q473Plus.Cad

/-- Transport the first Zarhin factor to a marked large lattice.
The coordinate identities transport both the inclusion and retraction. -/
theorem zarhin_transport_projector473
    {R G V W U : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup U] [Module R U]
    (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W))
    (τ : G →* (U ≃ₗ[R] U))
    (c : U ≃ₗ[R] (Fin 4 → V × W))
    (fst : ∀ g u j, (c (τ g u) j).1 = ρ g (c u j).1)
    (snd : ∀ g u j, (c (τ g u) j).2 = σ g (c u j).2) :
    let i := c.symm.toLinearMap.comp (zarhinIn53 R V W)
    let r := (zarhinOut53 R V W).comp c.toLinearMap
    r.comp i = LinearMap.id ∧
    i.comp r ∈ frameCommutant τ ∧
    (i.comp r).comp (i.comp r) = i.comp r ∧
    LinearMap.range (i.comp r) = LinearMap.range i ∧
    LinearMap.ker (i.comp r) = LinearMap.ker r ∧
    (∀ u, c ((i.comp r) u) = zarhinIn53 R V W (c u 0).1) ∧
    (∀ g v, r (τ g (i v)) = ρ g v) := by
  let i := c.symm.toLinearMap.comp (zarhinIn53 R V W)
  let r := (zarhinOut53 R V W).comp c.toLinearMap
  have ci (v : V) : c (i v) = zarhinIn53 R V W v :=
    c.apply_symm_apply _
  have split (v : V) : r (i v) = v := by
    change zarhinOut53 R V W (c (i v)) = v
    rw [ci, zarhin_retract53]
  have hs : r.comp i = LinearMap.id := LinearMap.ext split
  have hi (g : G) (v : V) : i (ρ g v) = τ g (i v) := by
    apply c.injective
    have h : c (τ g (i v)) = zarhinAct53 ρ σ g (c (i v)) := by
      funext j
      exact Prod.ext (fst g (i v) j) (snd g (i v) j)
    rw [h, ci, ci, zarhin_in_equivariant53]
  have hr (g : G) (u : U) : r (τ g u) = ρ g (r u) := fst g u 0
  obtain ⟨hc, hp, him, hk⟩ := finiteProjector53 ρ τ i r hi hr hs
  refine ⟨hs, hc, hp, him, hk, fun u => ci (r u), ?_⟩
  intro g v
  change r (τ g (i v)) = ρ g v
  rw [hr, split]

end Q473Plus.Cad
