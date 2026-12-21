import Q473VolumeResolutionImage
open Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_faithful_generic_read {ι K : Type} {m : ℕ}
    [Field K] [Algebra ℂ K] (X : Resolution ι m) (generic : X.A →ₗ[ℂ] K)
    (embed : ∀ i, X.R i →+* K) (hi : ∀ i, Function.Injective (embed i))
    (frame : X.I → Kˣ)
    (chartRead : ∀ i a, generic a = embed i (X.chart i a) * (frame i : K) ^ m) :
    Function.Injective generic := by
  obtain ⟨j, hj, _, _⟩ := X.faithful
  intro a b h
  apply hj
  apply hi (X.center j)
  apply mul_right_cancel₀ (pow_ne_zero m (frame (X.center j)).ne_zero)
  rw [← chartRead, ← chartRead]
  exact h

theorem volume_unique_marked_extension {ι K : Type} {m : ℕ}
    [Field K] [Algebra ℂ K] (X : Resolution ι m) (generic : X.A →ₗ[ℂ] K)
    (embed : ∀ i, X.R i →+* K) (hi : ∀ i, Function.Injective (embed i))
    (frame : X.I → Kˣ)
    (chartRead : ∀ i a, generic a = embed i (X.chart i a) * (frame i : K) ^ m)
    (t : K) (existsChart : ∃ a : X.A, ∀ i,
      embed i (X.chart i a) * (frame i : K) ^ m = t) :
    ∃! a : X.A, generic a = t := by
  obtain ⟨a, ha⟩ := existsChart
  obtain ⟨j, _⟩ := X.faithful
  have h : generic a = t := (chartRead (X.center j) a).trans (ha (X.center j))
  exact ⟨a, h, fun b hb => volume_faithful_generic_read X generic embed hi frame chartRead
    (hb.trans h.symm)⟩

end Q473Plus.Cad
