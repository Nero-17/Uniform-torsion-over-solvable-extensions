import s05_gram_expand
import s05_gram_pair_b

open scoped Matrix
namespace GramExpand1361

variable {R S : Type*} [Ring R] [StarRing R] [Ring S] [Algebra ℚ S] [StarRing S]

theorem gram_integral_image (ι : R →+* S) (hι : ∀ z, ι (star z) = star (ι z))
    (Z : R) (hz : star Z = -Z) (a c p : ℤ) (hp : p ≠ 0)
    (ha : p^2 ∣ 1 + a^2) (hc : p^2 ∣ 1 + 2*a*c) :
    ∃ G : Matrix (Fin 2) (Fin 2) R,
      ι.mapMatrix G = (T a c p (ι Z))ᴴ * T a c p (ι Z) := by
  obtain ⟨U,V,W,X,hU,hV,hW,hX⟩ :=
    Q473.CE74.GramShear.integral_blocks Z hz a c p ha hc
  have transport (m : ℤ) (x : R) : ι (m • x) = (m : ℚ) • ι x := by
    rw [Int.cast_smul_eq_zsmul, map_zsmul]
  have eU := congrArg ι hU
  have eV := congrArg ι hV
  have eW := congrArg ι hW
  have eX := congrArg ι hX
  simp only [map_add, transport, map_one, map_mul, hι, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_one, Int.cast_ofNat] at eU eV eW eX
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  refine ⟨!![U,V;W,X], ?_⟩
  rw [gram_expand a c p hp]
  ext i j
  fin_cases i <;> fin_cases j
  · change ι U = ((p : ℚ)^2)⁻¹ • (u a • (1 : S) + v a c • ι Z +
      v a c • star (ι Z) + w a c • (star (ι Z) * ι Z))
    unfold w v u
    rw [eU, inv_smul_smul₀ (pow_ne_zero 2 hp')]
  · exact eV.symm
  · exact eW.symm
  · change ι X = ((p : ℚ)^2 * w a c) • (1 : S)
    rw [mul_smul]
    exact eX.symm

end GramExpand1361
