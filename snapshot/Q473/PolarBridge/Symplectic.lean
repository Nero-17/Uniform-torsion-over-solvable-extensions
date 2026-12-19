import Q473.PolarBridge.Descent
import Q473.Polar.Matrix

namespace Q473.PolarBridge

open Q473.Polar

variable {P u : ℕ} {G V R : Type*} [AddCommGroup G] [AddCommGroup V]
  [Ring R] [StarRing R]

private theorem undo_level_scalar {p : ℕ} {r d : ℤ}
    (h : r * (p : ℤ) + d * 3 ^ u = 1)
    (hV : ∀ v : V, (3 : ℕ) ^ u • v = 0) (v : V) :
    r • (p • v) = v := by
  have hz : (3 : ℤ) ^ u • v = 0 := by
    have hcast : (((3 : ℕ) ^ u : ℕ) : ℤ) • v = 0 := by rw [natCast_zsmul, hV]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hv := congrArg (fun n : ℤ => n • v) h
  simpa only [add_zsmul, mul_zsmul, hz, zsmul_zero, add_zero, one_zsmul,
    natCast_zsmul] using hv

/-- The numerator applied to an inverse marked vector is multiplication by p. -/
theorem levelChange_inverse_numerator (s : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) (x : G × G) :
    polarNum s.p s.a s.c Z ((levelChange s Z hN).symm x) = s.p • x := by
  obtain ⟨r, d, h, hT, _⟩ := levelChange_spec s Z hN
  have hprod (v : G × G) : (3 : ℕ) ^ u • v = 0 := Prod.ext (hN v.1) (hN v.2)
  have hclear (v : G × G) :
      s.p • levelChange s Z hN v = polarNum s.p s.a s.c Z v := by
    rw [hT, smul_comm]
    exact undo_level_scalar h hprod _
  rw [← hclear, AddEquiv.apply_symm_apply]

/-- Pull back the pairing by the integral numerator and then cancel the
square of its denominator on the group of pairing values. -/
theorem level_symplectic (s : PolarPrime P) (z : R) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) (hV : ∀ v : V, (3 : ℕ) ^ u • v = 0)
    (pair : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R) → (G × G) → (G × G) → V)
    (hscale : ∀ (n : ℤ) H x y, pair (n • H) x y = n • pair H x y)
    (hbil : ∀ (n : ℕ) x y, pair 1 (n • x) (n • y) = n ^ 2 • pair 1 x y)
    (hpull : ∀ x y, pair (star (polarNumerator (s.p : ℤ) s.a s.c (skewBlock z)) *
        polarNumerator (s.p : ℤ) s.a s.c (skewBlock z)) x y =
      pair 1 (polarNum s.p s.a s.c Z x) (polarNum s.p s.a s.c Z y))
    (H : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R))
    (hH : star (polarNumerator (s.p : ℤ) s.a s.c (skewBlock z)) *
        polarNumerator (s.p : ℤ) s.a s.c (skewBlock z) = ((s.p : ℤ) ^ 2) • H)
    (x y : G × G) :
    pair H ((levelChange s Z hN).symm x) ((levelChange s Z hN).symm y) = pair 1 x y := by
  obtain ⟨r, d, h, _, _⟩ := levelChange_spec s Z hN
  have hinj : Function.Injective (fun v : V => s.p • v) := by
    intro a b hab
    exact (undo_level_scalar h hV a).symm.trans
      ((congrArg (fun v : V => r • v) hab).trans (undo_level_scalar h hV b))
  have hxy := hpull ((levelChange s Z hN).symm x) ((levelChange s Z hN).symm y)
  rw [hH, hscale, ← Nat.cast_pow, natCast_zsmul, levelChange_inverse_numerator,
    levelChange_inverse_numerator, hbil, pow_two, mul_smul, mul_smul] at hxy
  exact hinj (hinj hxy)

end Q473.PolarBridge
