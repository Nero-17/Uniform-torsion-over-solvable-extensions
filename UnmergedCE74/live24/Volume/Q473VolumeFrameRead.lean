import Q473VolumeResolutionImage
open Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem marked_resolution_frame_read {ι K W : Type} {m : ℕ}
    [Field K] [Field W] [Algebra ℂ K] [Algebra ℂ W]
    (X : Resolution ι m) (L : Submodule ℂ K) (σ : K ≃ₐ[ℂ] W) (u : Wˣ)
    (read : X.M →ₗ[ℂ] W) (generic : X.A →ₗ[ℂ] K)
    (cover : L ≤ LinearMap.range generic)
    (transition : ∀ a, read (X.pull a) = (u : W) * σ (generic a))
    (hr : Function.Injective read) (j : X.J) (t : L)
    (embed : X.R (X.center j) →+* K) (hi : Function.Injective embed)
    (frame : Kˣ) (v : (X.R (X.center j))ˣ)
    (chartRead : ∀ a, generic a =
      embed (X.chart (X.center j) a) * (frame : K) ^ m)
    (c : X.R (X.center j))
    (hc : t.val = embed c * (embed (v : X.R (X.center j)) * (frame : K)) ^ m) :
    X.logChart j (volume_field_pull L σ u read hr
      (marked_mem_resolution X L σ u read generic cover transition) t) =
      (X.C j).multiplier * X.pullRing j c *
        (X.pullRing j (v : X.R (X.center j))) ^ m := by
  obtain ⟨a, ha⟩ := cover t.property
  have eq : X.chart (X.center j) a = c * (v : X.R (X.center j)) ^ m := by
    apply hi
    apply mul_right_cancel₀ (pow_ne_zero m frame.ne_zero)
    rw [← chartRead, ha, hc, map_mul, map_pow, mul_pow, mul_assoc]
  rw [marked_resolution_logChart X L σ u read generic cover transition hr j t a ha,
    eq, map_mul, map_pow, mul_assoc]

end Q473Plus.Cad
