import FiniteZarhin53
import FiniteProjector53

namespace Q473Plus.Cad

theorem zarhinTateSplit {R G V W L : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup L] [Module R L]
    (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W)) (τ : G →* (L ≃ₗ[R] L))
    (e : L ≃ₗ[R] (Fin 4 → V × W))
    (he : ∀ g x, e (τ g x) = zarhinAct53 ρ σ g (e x)) :
    ∃ (i : V →ₗ[R] L) (r : L →ₗ[R] V),
      (∀ g v, i (ρ g v) = τ g (i v)) ∧
      (∀ g x, r (τ g x) = ρ g (r x)) ∧
      r.comp i = LinearMap.id ∧
      IsCompl (LinearMap.range i) (LinearMap.ker r) ∧
      (∀ g x, x ∈ LinearMap.range i → τ g x ∈ LinearMap.range i) ∧
      (∀ g x, x ∈ LinearMap.ker r → τ g x ∈ LinearMap.ker r) ∧
      i.comp r ∈ frameCommutant τ ∧
      (i.comp r).comp (i.comp r) = i.comp r ∧
      LinearMap.range (i.comp r) = LinearMap.range i ∧
      LinearMap.ker (i.comp r) = LinearMap.ker r := by
  let i := e.symm.toLinearMap.comp (zarhinIn53 R V W)
  let r := (zarhinOut53 R V W).comp e.toLinearMap
  have ei (v : V) : e (i v) = zarhinIn53 R V W v := e.apply_symm_apply _
  have hi (g : G) (v : V) : i (ρ g v) = τ g (i v) := by
    apply e.injective
    rw [ei, he, ei, zarhin_in_equivariant53]
  have hr (g : G) (x : L) : r (τ g x) = ρ g (r x) := by
    change zarhinOut53 R V W (e (τ g x)) = ρ g (zarhinOut53 R V W (e x))
    rw [he, zarhin_out_equivariant53]
  have ri (v : V) : r (i v) = v := by
    change zarhinOut53 R V W (e (i v)) = v
    rw [ei, zarhin_retract53]
  have hs : r.comp i = LinearMap.id := LinearMap.ext ri
  refine ⟨i, r, hi, hr, hs, ?_, ?_, ?_, finiteProjector53 ρ τ i r hi hr hs⟩
  · constructor
    · rw [disjoint_iff]
      apply le_antisymm _ bot_le
      intro x hx
      obtain ⟨⟨v, rfl⟩, hv⟩ := (Submodule.mem_inf.mp hx)
      rw [LinearMap.mem_ker, ri] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    · rw [codisjoint_iff]
      apply top_unique
      intro x _
      refine Submodule.mem_sup.mpr ⟨i (r x), ⟨r x, rfl⟩, x - i (r x), ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, ri, sub_self]
      · abel
  · rintro g _ ⟨v, rfl⟩
    exact ⟨ρ g v, hi g v⟩
  · intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hr, hx, map_zero]

theorem zarhinTateRetract {R G V W L : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup L] [Module R L]
    (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W)) (τ : G →* (L ≃ₗ[R] L))
    (e : L ≃ₗ[R] (Fin 4 → V × W))
    (he : ∀ g x, e (τ g x) = zarhinAct53 ρ σ g (e x)) :
    ∃ (i : V →ₗ[R] L) (r : L →ₗ[R] V), (∀ v, r (i v) = v) ∧
      (∀ g v, i (ρ g v) = τ g (i v)) ∧ (∀ g x, r (τ g x) = ρ g (r x)) := by
  obtain ⟨i,r,hi,hr,hs,_⟩ := zarhinTateSplit ρ σ τ e he
  refine ⟨i,r,?_,hi,hr⟩
  intro v
  change (r.comp i) v = v
  rw [hs]
  rfl

end Q473Plus.Cad
