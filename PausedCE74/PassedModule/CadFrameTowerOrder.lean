import CadFrameTateCongruence
import CadTateThreeRigid

namespace Q473Plus.Cad
open Q473.ITateProd

variable (R : Type*) [CommRing R] {W : Type} [AddCommGroup W] [Module R W]

def frameTowerHom2970 : (AddAut W) →* (AddAut ↥(tower R 3 W)) where
  toFun a := frameTowerAut2970 (R := R) a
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

theorem frameTowerAut_mul2970 (a b : AddAut W) :
    frameTowerHom2970 R (a * b) = frameTowerHom2970 R a * frameTowerHom2970 R b :=
  map_mul (frameTowerHom2970 R) a b

theorem frameTowerAut_pow_eq_one2970 (a : AddAut W) {n : ℕ} (h : a ^ n = 1) :
    (frameTowerHom2970 R a) ^ n = 1 := by
  rw [← map_pow, h, map_one]

theorem frameTowerAut_finiteOrder2970 (a : AddAut W) (h : IsOfFinOrder a) :
    IsOfFinOrder (frameTowerHom2970 R a) := by
  obtain ⟨n, hn, ha⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, frameTowerAut_pow_eq_one2970 R a ha⟩

end Q473Plus.Cad
