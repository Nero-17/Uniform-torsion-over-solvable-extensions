import TowerPeriod26FEnd

namespace Q473Plus.Cad

theorem finiteProjector53 {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : G →* (V ≃ₗ[R] V)) (τ : G →* (W ≃ₗ[R] W))
    (i : V →ₗ[R] W) (r : W →ₗ[R] V)
    (hi : ∀ g v, i (ρ g v) = τ g (i v))
    (hr : ∀ g w, r (τ g w) = ρ g (r w))
    (hs : r.comp i = LinearMap.id) :
    i.comp r ∈ frameCommutant τ ∧
    (i.comp r).comp (i.comp r) = i.comp r ∧
    LinearMap.range (i.comp r) = LinearMap.range i ∧
    LinearMap.ker (i.comp r) = LinearMap.ker r := by
  have leftInv (v : V) : r (i v) = v := by
    change (r.comp i) v = v
    rw [hs]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g w
    change i (r (τ g w)) = τ g (i (r w))
    rw [hr, hi]
  · apply LinearMap.ext
    intro w
    change i (r (i (r w))) = i (r w)
    rw [leftInv]
  · ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨r x, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨i v, congrArg i (leftInv v)⟩
  · ext w
    change i (r w) = 0 ↔ r w = 0
    constructor
    · intro h
      simpa only [leftInv, map_zero] using congrArg r h
    · intro h
      rw [h, map_zero]

end Q473Plus.Cad
