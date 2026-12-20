import Q473Plus.Effect.ChartWedge
namespace Q473Plus.Effect.Payload
open Module exteriorPower
noncomputable section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

def frameRatio (b c : Basis (Fin n) R M) : Rˣ := (b.isUnit_det c).unit

theorem frameRatio_cocycle (b c d : Basis (Fin n) R M) :
    frameRatio b c * frameRatio c d = frameRatio b d := by
  apply Units.ext
  exact b.det_mul_det c d

theorem frameRatio_inverse (b c : Basis (Fin n) R M) :
    (frameRatio b c)⁻¹ = frameRatio c b := by
  apply Units.ext
  exact b.det_inv c

theorem wedgeFrame_transport (b c : Basis (Fin n) R M) (r : R) :
    wedgeFrame c r = wedgeFrame b ((frameRatio b c : R) * r) := by
  change r • ιMulti R n c = (b.det c * r) • ιMulti R n b
  rw [wedgeFrame_change b c, smul_smul, mul_comm]

theorem wedgeFrame_matrix (b : Basis (Fin n) R M) (v : Fin n → M) :
    (wedgeFrame b).symm (ιMulti R n v) =
      (Matrix.of fun i j => b.repr (v j) i).det := by
  change alternatingMapLinearEquiv b.det (ιMulti R n v) = _
  rw [alternatingMapLinearEquiv_apply_ιMulti, Basis.det_apply]
  rfl

variable {K : Type} [Field K] [Algebra K R]
theorem wedge_differential_matrix (b : Basis (Fin n) R (KaehlerDifferential K R))
    (x : Fin n → R) :
    (wedgeFrame b).symm (ιMulti R n (fun i => KaehlerDifferential.D K R (x i))) =
      (Matrix.of fun i j => b.repr (KaehlerDifferential.D K R (x j)) i).det :=
  wedgeFrame_matrix b _
end
end Q473Plus.Effect.Payload

