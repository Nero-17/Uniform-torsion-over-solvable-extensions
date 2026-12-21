import Q473VolumeRootUnitDescent
import Q473VolumeReducedTripleCut

namespace Q473Plus.Cad

theorem volume_normalized_triple_cut {R k : Type*} [CommRing R] [IsDomain R] [CommRing k]
    (res : R →+* k) (σ : R →+* R) (A : Subring R)
    (fixed : ∀ f : R, f ∈ A ↔ σ f = f)
    (r e : ℕ) (he : e ∣ r) (x t s χ : R) (v : Rˣ)
    (hx : x = s * t ^ r) (hs : σ s = s) (ht : σ t = χ * t)
    (hv : (v : R) ^ r = s) (residue : ∀ f, res (σ f) = res f)
    (unique : ∀ f : R, f ^ r = s → res f = res (v : R) → f = (v : R))
    (w w' w'' a b c : A) (hw : w ≠ 0) (N m j : ℕ) (u y z : Aˣ)
    (read : (w : R) = t ^ (r / e)) (read' : (w' : R) = ((v : R) * t) ^ (r / e))
    (h2 : w'' = (z : A) * w')
    (ab : a * (w ^ e) ^ j = b * (w' ^ e) ^ j * (u : A) ^ m)
    (bc : b * (w' ^ e) ^ j = c * (w'' ^ e) ^ j * (y : A) ^ m) :
    ∃ d : Aˣ, ((d : A) : R) ^ e = s ∧ (w' : R) ^ e = x ∧ w' = (d : A) * w ∧
      let q := Ideal.Quotient.mk (Ideal.span ({w ^ (e * N)} : Set A))
      q a = q c * q ((y : A) * (u : A)) ^ m * q ((z : A) * (d : A)) ^ (e * j) := by
  obtain ⟨_, _, hpow, hfix, hmul, hx'⟩ :=
    volume_root_unit_descent res σ r e he x t s χ v hx hs ht hv residue unique
  let V := v ^ (r / e)
  have hV : σ (V : R) = (V : R) := by
    simpa only [V, volume_triple_unit_pow] using hfix
  have hi : σ (↑(V⁻¹) : R) = (↑(V⁻¹) : R) := by
    apply mul_left_cancel₀ V.ne_zero
    calc
      (V : R) * σ (↑(V⁻¹) : R) = σ ((V : R) * (↑(V⁻¹) : R)) := by rw [map_mul, hV]
      _ = (V : R) * (↑(V⁻¹) : R) := by rw [V.mul_inv, map_one]
  let d : Aˣ :=
    { val := ⟨(V : R), (fixed _).mpr hV⟩
      inv := ⟨(↑(V⁻¹) : R), (fixed _).mpr hi⟩
      val_inv := Subtype.ext V.mul_inv
      inv_val := Subtype.ext V.inv_mul }
  have hd : ((d : A) : R) = (v : R) ^ (r / e) := volume_triple_unit_pow v (r / e)
  have h1 : w' = (d : A) * w := by
    apply Subtype.ext
    change (w' : R) = ((d : A) : R) * (w : R)
    rw [hd, read, read', hmul]
  exact ⟨d, by rw [hd, hpow], by rw [read', hx'], h1,
    volume_reduced_triple_cut w w' w'' a b c hw e N m j u d y z h1 h2 ab bc⟩

end Q473Plus.Cad

