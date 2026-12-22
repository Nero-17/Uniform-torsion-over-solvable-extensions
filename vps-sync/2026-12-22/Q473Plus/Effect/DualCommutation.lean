import Q473Plus.Effect.ThetaTests
namespace Q473Plus.Effect.Atlas
open Matrix
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m : ℕ}

theorem dual_commutation (A B U V : Matrix (Fin r) (Fin r) Ω) (w : Ω)
    (a : A * Uᵀ = 1) (b : B * Vᵀ = 1) (comm : U * V = w • (V * U)) :
    B * A = w • (A * B) := by
  have t := congrArg Matrix.transpose comm
  rw [transpose_mul,transpose_smul,transpose_mul] at t
  have aa := mul_eq_one_comm.mp a
  have bb := mul_eq_one_comm.mp b
  calc
    B * A = (A * B) * (Vᵀ * Uᵀ) * (B * A) := by
      rw [← mul_assoc (A * B) Vᵀ, mul_assoc A B Vᵀ,b,mul_one,a,one_mul]
    _ = w • (A * B) := by
      rw [t, mul_smul_comm, smul_mul_assoc, mul_assoc (A * B),mul_assoc Uᵀ,
        ← mul_assoc Vᵀ,bb,one_mul,aa,mul_one]

def pointPairTests (one : R) (z : Fin m → Fin m → R) (a : Fin m → Fin r → Fin r → I) :=
  thetaTests one (fun i j => z j i) a

theorem pointPairTests_spec (c : R → k) (one : R) (z : Fin m → Fin m → R)
    (a : Fin m → Fin r → Fin r → I) (x : I → Ω) (d : ℕ) (hr : 0 < r)
    (hz : ∀ i j, c (z i j) ^ level d = 1)
    (w : Fin m → Fin m → Ω) (hw : ∀ i j, w i j ^ level d = 1)
    (U : Fin m → Matrix (Fin r) (Fin r) Ω)
    (dual : ∀ i, (Matrix.of fun l t => x (a i l t)) * (U i)ᵀ = 1)
    (comm : ∀ i j, U i * U j = w i j ^ 2 • (U j * U i)) :
    (pointPairTests one z a).holds c x ↔ ∀ i j, w i j = algebraMap k Ω (c (z i j)) := by
  unfold pointPairTests
  rw [thetaTests_level c one _ a x d hr (fun i j => hz j i) (fun i j => w j i)
    (fun i j => hw j i) (fun i => ⟨⟨_,(U i)ᵀ,dual i,mul_eq_one_comm.mp (dual i)⟩,rfl⟩)
    (fun i j => dual_commutation _ _ _ _ _ (dual j) (dual i) (comm j i))]
  exact forall_comm
end Q473Plus.Effect.Atlas
