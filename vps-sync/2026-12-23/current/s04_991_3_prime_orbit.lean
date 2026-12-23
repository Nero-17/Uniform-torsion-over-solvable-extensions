import Mathlib

namespace Q473.CE74.PrimeOrbit991
open scoped Pointwise

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]
  [MulSemiringAction G S]

def act (S : Type*) [CommRing S] [MulSemiringAction G S] (g : G) : S →+* S where
  toFun x := g • x
  map_one' := smul_one g
  map_zero' := smul_zero g
  map_add' := smul_add g
  map_mul' := smul_mul' g

theorem comap_act (g : G) (P : Ideal S) :
    Ideal.comap (act S g⁻¹) P = g • P := by
  change Ideal.comap (act S g⁻¹) P = Ideal.map (act S g) P
  apply le_antisymm
  · intro s hs
    change g⁻¹ • s ∈ P at hs
    have h := Ideal.mem_map_of_mem (act S g) hs
    change g • (g⁻¹ • s) ∈ Ideal.map (act S g) P at h
    rwa [smul_inv_smul] at h
  · apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    change g⁻¹ • (g • s) ∈ P
    rwa [inv_smul_smul]

def sigma (S : Type*) [CommRing S] [MulSemiringAction G S] (g : G) :
    PrimeSpectrum S ≃ₜ PrimeSpectrum S where
  toFun := PrimeSpectrum.comap (act S g⁻¹)
  invFun := PrimeSpectrum.comap (act S g)
  left_inv x := by
    apply PrimeSpectrum.ext
    ext s
    change g⁻¹ • (g • s) ∈ x.asIdeal ↔ s ∈ x.asIdeal
    rw [inv_smul_smul]
  right_inv x := by
    apply PrimeSpectrum.ext
    ext s
    change g • (g⁻¹ • s) ∈ x.asIdeal ↔ s ∈ x.asIdeal
    rw [smul_inv_smul]
  continuous_toFun := PrimeSpectrum.continuous_comap _
  continuous_invFun := PrimeSpectrum.continuous_comap _

variable (G) [Finite G] (i : R →+* S)
  (fixed : ∀ s : S, (∃ r : R, i r = s) ↔ ∀ g : G, g • s = s)

include fixed in
theorem ideal_orbit (x y : PrimeSpectrum S) :
    PrimeSpectrum.comap i y = PrimeSpectrum.comap i x ↔
      ∃ g : G, g • x.asIdeal = y.asIdeal := by
  letI : SMulCommClass G ℤ S := ⟨fun g z s => map_zsmul (act S g) z s⟩
  let B := FixedPoints.subalgebra ℤ S G
  constructor
  · intro h
    have he : x.asIdeal.under ↥B = y.asIdeal.under ↥B := by
      ext b
      change b.val ∈ x.asIdeal ↔ b.val ∈ y.asIdeal
      obtain ⟨r, hr⟩ := (fixed b.val).mpr b.property
      rw [← hr]
      change r ∈ (PrimeSpectrum.comap i x).asIdeal ↔ r ∈ (PrimeSpectrum.comap i y).asIdeal
      rw [h]
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      ↥B S G x.asIdeal y.asIdeal he
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, hg⟩
    apply PrimeSpectrum.ext
    ext r
    change i r ∈ y.asIdeal ↔ i r ∈ x.asIdeal
    rw [← hg, ← comap_act]
    change g⁻¹ • i r ∈ x.asIdeal ↔ i r ∈ x.asIdeal
    rw [(fixed (i r)).mp ⟨r, rfl⟩ g⁻¹]

include fixed in
theorem orbit (x y : PrimeSpectrum S) :
    PrimeSpectrum.comap i y = PrimeSpectrum.comap i x ↔
      ∃ g : G, sigma S g x = y := by
  rw [ideal_orbit G i fixed x y]
  apply exists_congr
  intro g
  have eq : (sigma S g x).asIdeal = g • x.asIdeal := comap_act g x.asIdeal
  rw [← eq]
  exact ⟨PrimeSpectrum.ext, congrArg PrimeSpectrum.asIdeal⟩

end Q473.CE74.PrimeOrbit991
