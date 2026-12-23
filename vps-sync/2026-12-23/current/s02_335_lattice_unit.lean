import Mathlib

namespace Q473Plus.Log335

open IsLocalRing

private theorem matrixUnit {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (r : R) (hr : r ∈ maximalIdeal R)
    (A : Matrix ι ι R) : IsUnit (1 + r • A) := by
  have hzero : residue R r = 0 := (residue_eq_zero_iff r).mpr hr
  have hred : (residue R).mapMatrix (1 + r • A) = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hzero, zero_mul, add_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det, hred, Matrix.det_one]
  exact one_ne_zero

/-- The local unit required by images, on the original lattice even for p = 2. -/
theorem lattice_unit (p : ℕ) [Fact p.Prime] (L : Type*)
    [AddCommGroup L] [Module (PadicInt p) L]
    [Module.Free (PadicInt p) L] [Module.Finite (PadicInt p) L] :
    ∀ a : Module.End (PadicInt p) L, IsUnit (1 + (p : PadicInt p) • a) := by
  classical
  intro a
  let E := LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis (PadicInt p) L)
  have hp : (p : PadicInt p) ∈ maximalIdeal (PadicInt p) := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  have hu : IsUnit (E (1 + (p : PadicInt p) • a)) := by
    rw [map_add, map_one, map_smul]
    exact matrixUnit _ hp (E a)
  simpa only [AlgEquiv.symm_apply_apply] using hu.map E.symm

end Q473Plus.Log335
