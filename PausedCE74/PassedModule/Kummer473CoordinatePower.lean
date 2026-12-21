import Mathlib

namespace Q473.Kummer473

theorem coordinatePowerRadical {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (x : R) (t : S) (e : ℕ)
    (he : 0 < e) (hx : f x = t^e) (hp : (Ideal.span {t}).IsPrime)
    (hsat : ∀ z : S, f x * z ∈ Set.range f → z ∈ Set.range f) :
    (Ideal.span {x}).radical = (Ideal.span {t}).comap f := by
  apply le_antisymm
  · intro y hy
    change ∃ n : ℕ, y ^ n ∈ Ideal.span ({x} : Set R) at hy
    obtain ⟨n, hn⟩ := hy
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hn
    change f y ∈ Ideal.span {t}
    apply hp.mem_of_pow_mem n
    rw [← map_pow, hw, map_mul, hx]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_pow_self t he.ne') _)
  · intro y hy
    change f y ∈ Ideal.span {t} at hy
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    have h : f (y^e) = f x * w^e := by rw [map_pow, hw, mul_pow, hx]
    obtain ⟨z, hz⟩ := hsat (w^e) ⟨y^e, h⟩
    change ∃ n : ℕ, y ^ n ∈ Ideal.span ({x} : Set R)
    refine ⟨e, Ideal.mem_span_singleton.mpr ⟨z, hf ?_⟩⟩
    rw [map_mul, hz, h]

theorem coordinateInvariantPower {S : Type} [CommRing S] [IsDomain S]
    (A : Subring S) {ι : Type} (σ : ι → S ≃+* S)
    (hA : ∀ z : S, z ∈ A ↔ ∀ i, σ i z = z)
    (x : A) (t : S) (e : ℕ) (he : 0 < e) (hx : (x : S) = t^e)
    (ht : t ≠ 0) (hp : (Ideal.span {t}).IsPrime) :
    (Ideal.span {x}).radical = (Ideal.span {t}).comap A.subtype := by
  apply coordinatePowerRadical A.subtype Subtype.val_injective x t e he hx hp
  rintro z ⟨w, hw⟩
  change (w : S) = (x : S) * z at hw
  have hz : z ∈ A := by
    apply (hA z).mpr
    intro i
    have h := (hA w).mp w.property i
    rw [hw, map_mul, (hA x).mp x.property i] at h
    exact mul_left_cancel₀ (show (x : S) ≠ 0 by rw [hx]; exact pow_ne_zero e ht) h
  exact ⟨⟨z, hz⟩, rfl⟩

theorem coordinateCartierRestriction {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (t : S) (e : ℕ) (hx : f x = t^e) :
    Ideal.map f (Ideal.span {x}) = (Ideal.span {t}) ^ e := by
  rw [Ideal.map_span, Set.image_singleton, hx, Ideal.span_singleton_pow]

end Q473.Kummer473