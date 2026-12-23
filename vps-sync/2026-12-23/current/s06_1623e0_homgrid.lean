import Mathlib
import s06_1623e0_conditional
import s06_1623e0_castgrid

namespace Q473.HomGrid1623

variable {r m : ℕ} (H : Submodule ℤ (Matrix (Fin r) (Fin r) ℤ))
  (B : Module.Basis (Fin m) ℤ H)

theorem entry (c : Fin m → ℤ) (i j : Fin r) :
    (∑ k, c k • B k : H).val i j = ∑ k, c k * (B k).val i j := by
  change (H.subtype (∑ k, c k • B k)) i j = _
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, Matrix.smul_apply]
  exact smul_eq_mul _ _

theorem homgrid (_hr : 0 < r) (f : H) (g : Matrix (Fin r) (Fin r) ℤ)
    (n : ℤ) (hn : n ≠ 0) (hgf : g * f.val = n • (1 : Matrix (Fin r) (Fin r) ℤ)) :
    ∃ y : Fin m → Fin (r+1),
      (∑ k, ((y k).val : ℤ) • B k : H).val.det ≠ 0 ∧
      ∀ i j, (∑ k, ((y k).val : ℤ) • B k : H).val i j =
        CastGrid1623.integral (fun k => (B k).val) y i j := by
  have hf : f.val.det ≠ 0 := by
    have h := congrArg Matrix.det hgf
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
    intro e
    rw [e, mul_zero] at h
    exact pow_ne_zero _ hn h.symm
  let A := fun k => (B k).val
  let x := fun k => (B.repr f k : ℚ)
  have mat : Grid1623.matrixAt A x = (Int.castRingHom ℚ).mapMatrix f.val := by
    ext i j
    have e := entry H B (fun k => B.repr f k) i j
    rw [B.sum_repr] at e
    change (∑ k, (B.repr f k : ℚ) * ((B k).val i j : ℚ)) = (f.val i j : ℚ)
    rw [e]
    push_cast <;> rfl
  have nonzero : (Grid1623.matrixAt A x).det ≠ 0 := by
    rw [mat, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hf
  obtain ⟨z, hz, hd⟩ := Grid1623.grid A x nonzero
  have mem : (Grid1623.matrixAt A z).det ∈
      Set.range (fun y : Fin m → Fin (r+1) => ((CastGrid1623.integral A y).det : ℚ)) := by
    rw [← CastGrid1623.values]
    exact ⟨z, hz, rfl⟩
  obtain ⟨y, hy⟩ := mem
  have equal : (∑ k, ((y k).val : ℤ) • B k : H).val = CastGrid1623.integral A y := by
    ext i j
    exact entry H B (fun k => (y k).val) i j
  refine ⟨y, ?_, fun i j => congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i j) equal⟩
  rw [equal]
  intro h
  apply hd
  change ((CastGrid1623.integral A y).det : ℚ) = (Grid1623.matrixAt A z).det at hy
  rw [← hy, h, Int.cast_zero]

#print axioms homgrid

end Q473.HomGrid1623
