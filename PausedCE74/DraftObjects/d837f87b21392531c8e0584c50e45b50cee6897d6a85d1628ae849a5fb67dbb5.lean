import CadFrameTateCongruence

namespace Q473Plus.Cad
open Q473.ITateProd

variable (R : Type*) [CommRing R] {W : Type} [AddCommGroup W] [Module R W]

def frameTowerHom2970 : (W ≃+ W) →* (tower R 3 W ≃+ tower R 3 W) where
  toFun a := frameTowerAut2970 a
  map_one' := by
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    funext n
    rfl
  map_mul' a b := by
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    funext n
    rfl

theorem frameTowerAut_mul2970 (a b : W ≃+ W) :
    frameTowerAut2970 (R := R) (a * b) =
      frameTowerAut2970 (R := R) a * frameTowerAut2970 (R := R) b :=
  map_mul (frameTowerHom2970 R) a b

theorem frameTowerAut_pow_eq_one2970 (a : W ≃+ W) {n : ℕ} (h : a ^ n = 1) :
    frameTowerAut2970 (R := R) a ^ n = 1 := by
  change (frameTowerHom2970 R a) ^ n = 1
  rw [← map_pow, h, map_one]

theorem frameTowerAut_finiteOrder2970 (a : W ≃+ W) (h : IsOfFinOrder a) :
    IsOfFinOrder (frameTowerAut2970 (R := R) a) := by
  obtain ⟨n, hn, ha⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, frameTowerAut_pow_eq_one2970 R a ha⟩

end Q473Plus.Cad
