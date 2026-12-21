import TateGeo22

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Matrix

theorem perfect_pair_conjugacy36 {R N : Type} [CommRing R] [Fintype N] [DecidableEq N]
    (a b w : Matrix.GeneralLinearGroup N R) (c : R)
    (pair : a.val.transpose * w.val * b.val = c • w.val) :
    w.val * b.val * w.inv = c • a.inv.transpose := by
  have hi : a.inv.transpose * a.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, a.val_inv, Matrix.transpose_one]
  calc
    _ = a.inv.transpose * (a.val.transpose * w.val * b.val) * w.inv := by
      rw [← mul_assoc a.inv.transpose, ← mul_assoc a.inv.transpose, hi, one_mul]
    _ = _ := by
      rw [pair, mul_smul_comm, smul_mul_assoc, mul_assoc, w.val_inv, mul_one]

/-- The same perfect integral pairing conjugates all partner matrices
to the cyclotomic twist of the contragredient. -/
theorem partner_inverse_transpose36 {g d : ℕ} (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (B : AbelianVariety i.K)
    (dim : B.dim = i.variety.dim)
    (w : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (χ : Gal i.K →* ℤ_[p]ˣ)
    (pair : ∀ s, (tateRep analytic p i s).val.transpose * w.val *
      (partnerTateRep22 analytic p i B dim s).val = (χ s).val • w.val) :
    ∀ s, w.val * (partnerTateRep22 analytic p i B dim s).val * w.inv =
      (χ s).val • (tateRep analytic p i s).inv.transpose := by
  intro s
  exact perfect_pair_conjugacy36 (tateRep analytic p i s)
    (partnerTateRep22 analytic p i B dim s) w (χ s).val (pair s)

end Q473Plus
