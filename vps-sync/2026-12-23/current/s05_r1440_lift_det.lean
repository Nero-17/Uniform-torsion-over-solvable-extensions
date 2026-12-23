import Mathlib

namespace Q473.CE74.Minor1440

def reduce (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

variable {p r : ℕ} (M : Matrix (Fin r) (Fin r) (ZMod (p ^ 2)))

theorem reduce_det : reduce p M.det = ((reduce p).mapMatrix M).det := by
  rw [RingHom.map_det]

theorem lift_det (hp : p.Prime) (h : ((reduce p).mapMatrix M).det ≠ 0) :
    IsUnit M.det := by
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hn : ¬ p ∣ M.det.val := by
    intro hd
    apply h
    rw [← reduce_det]
    have hz := (ZMod.natCast_eq_zero_iff M.det.val p).mpr hd
    calc
      reduce p M.det = reduce p (M.det.val : ZMod (p ^ 2)) := by
        rw [ZMod.natCast_zmod_val]
      _ = 0 := by rw [map_natCast, hz]
  have hc : M.det.val.Coprime (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right 2
  have hu : IsUnit (M.det.val : ZMod (p ^ 2)) :=
    (ZMod.unitOfCoprime M.det.val hc).isUnit
  rwa [ZMod.natCast_zmod_val] at hu

end Q473.CE74.Minor1440
