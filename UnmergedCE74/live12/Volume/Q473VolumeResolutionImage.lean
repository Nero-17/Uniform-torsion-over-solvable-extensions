import Q473VolumeFieldPull
open AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
noncomputable section
variable {ι K W : Type} {m : ℕ} [Field K] [Field W] [Algebra ℂ K] [Algebra ℂ W]
    (X : Resolution ι m) (L : Submodule ℂ K) (σ : K ≃ₐ[ℂ] W) (u : Wˣ)
    (read : X.M →ₗ[ℂ] W) (generic : X.A →ₗ[ℂ] K)
    (cover : L ≤ LinearMap.range generic)
    (transition : ∀ a, read (X.pull a) = (u : W) * σ (generic a))

include cover transition in
theorem marked_mem_resolution (t : L) :
    (u : W) * σ t.val ∈ LinearMap.range read := by
  obtain ⟨a, ha⟩ := cover t.property
  exact ⟨X.pull a, by rw [transition, ha]⟩

include cover transition in
theorem marked_resolution_logChart (hr : Function.Injective read)
    (j : X.J) (t : L) (a : X.A) (ha : generic a = t.val) :
    X.logChart j (volume_field_pull L σ u read hr
      (marked_mem_resolution X L σ u read generic cover transition) t) =
      (X.C j).multiplier * X.pullRing j (X.chart (X.center j) a) := by
  rw [← X.transition j a]
  apply congrArg (X.logChart j)
  apply hr
  rw [volume_field_pull_read, transition, ha]

end
end Q473Plus.Cad
