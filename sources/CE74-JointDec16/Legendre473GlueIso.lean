import Legendre473GlueMap

noncomputable section
namespace Q473.Legendre473

theorem overlapMap_invX (b : Bool) :
    overlapMap b (invX (!b)) = ox b := by
  have h := congrArg (overlapMap b) (ox_invX (!b))
  rw [map_mul, overlapMap_X, map_one] at h
  calc
    _ = (ox b * invX b) * overlapMap b (invX (!b)) := by rw [ox_invX, one_mul]
    _ = ox b := by rw [mul_assoc, h, mul_one]

private theorem overlap_identity {b : Bool} (f : Overlap b →ₐ[ℚ] Overlap b)
    (hx : f (ox b) = ox b) (hy : f (oy b) = oy b) (z : Overlap b) :
    f z = z := by
  let i := IsScalarTower.toAlgHom ℚ (Chart b) (Overlap b)
  have h : f.comp i = i := chart_ext hx hy
  have e : f.toRingHom = RingHom.id (Overlap b) := by
    apply IsLocalization.ringHom_ext (M := .powers (x b))
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun h a
  exact DFunLike.congr_fun e z

private theorem overlap_false (z : Overlap false) :
    overlapMap false (overlapMap true z) = z := by
  apply overlap_identity ((overlapMap false).comp (overlapMap true))
  · exact (congrArg (overlapMap false) (overlapMap_X true)).trans (overlapMap_invX false)
  · change overlapMap false (overlapMap true (oy (!true))) = oy false
    rw [overlapMap_Y, map_mul, map_pow]
    change overlapMap false (oy (!false)) * overlapMap false (invX (!false)) ^ 2 = _
    rw [overlapMap_Y, overlapMap_invX, mul_assoc, ← mul_pow, mul_comm (invX false),
      ox_invX, one_pow, mul_one]

private theorem overlap_true (z : Overlap true) :
    overlapMap true (overlapMap false z) = z := by
  apply overlap_identity ((overlapMap true).comp (overlapMap false))
  · exact (congrArg (overlapMap true) (overlapMap_X false)).trans (overlapMap_invX true)
  · change overlapMap true (overlapMap false (oy (!false))) = oy true
    rw [overlapMap_Y, map_mul, map_pow]
    change overlapMap true (oy (!true)) * overlapMap true (invX (!true)) ^ 2 = _
    rw [overlapMap_Y, overlapMap_invX, mul_assoc, ← mul_pow, mul_comm (invX true),
      ox_invX, one_pow, mul_one]

def overlapEquiv (b : Bool) : Overlap (!b) ≃ₐ[ℚ] Overlap b := by
  cases b
  · exact AlgEquiv.ofAlgHom (overlapMap false) (overlapMap true)
      (AlgHom.ext overlap_false) (AlgHom.ext overlap_true)
  · exact AlgEquiv.ofAlgHom (overlapMap true) (overlapMap false)
      (AlgHom.ext overlap_true) (AlgHom.ext overlap_false)

end Q473.Legendre473
