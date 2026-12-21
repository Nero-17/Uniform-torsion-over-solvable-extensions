import B04Kernel
namespace Q473Plus.Lie.Nearby
theorem f04_range_of_reduction {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (π : X →ₗ[R] Y) (t : Y →ₗ[R] X) (q : R)
    (inj : Function.Injective fun x : X => q • x)
    (left : ∀ x, t (π x) = q • x) (right : ∀ y, π (t y) = q • y) :
    let N := LinearMap.range (q • (LinearMap.id : Y →ₗ[R] Y))
    LinearMap.ker (N.mkQ.comp π) = t.range := by
  intro N
  ext x
  change N.mkQ (π x) = 0 ↔ ∃ y, t y = x
  rw [(b04Kernel π q).2 x]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y, inj (by change q • t y = q • x; rw [← left x, hy, map_smul])⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,right y⟩
end Q473Plus.Lie.Nearby
