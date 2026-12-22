import Q473Plus.Effect.LiftScalar
import Q473Plus.Effect.DualCommutation
namespace Q473Plus.Effect.Atlas
open Matrix Q473Plus.Effect.Payload
variable {R I k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m : ℕ} {S : Set X}

theorem projective_pair_tests (c : R → k) (one : R) (z : Fin m → Fin m → R)
    (a : Fin m → Fin r → Fin r → I) (x : I → Ω) (d : ℕ) (hr : 0 < r)
    (hz : ∀ i j, c (z i j) ^ level d = 1)
    (w : Fin m → Fin m → Ω) (hw : ∀ i j, w i j ^ level d = 1)
    (U : Fin m → Matrix (Fin r) (Fin r) Ω)
    (A B : Fin m → (Matrix (Fin r) (Fin r) Ω)ˣ)
    (entries : ∀ i, (Matrix.of fun l t => x (a i l t)) = (A i).val)
    (dual : ∀ i, (B i).val * (U i)ᵀ = 1)
    (comm : ∀ i j, U i * U j = w i j ^ 2 • (U j * U i))
    (v : X → Fin r → Ω) (irr : IsIrreducible S) (nz : ∀ y ∈ S, v y ≠ 0)
    (span : Submodule.span Ω (v '' S) = ⊤)
    (closed : ∀ f : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {y | f (v y) = 0})
    (same : ∀ i y, y ∈ S → ∃ u : Ω, (A i).val *ᵥ v y = u • ((B i).val *ᵥ v y)) :
    (pointPairTests one z a).holds c x ↔ ∀ i j, w i j = algebraMap k Ω (c (z i j)) := by
  choose t _ ht using fun i => lift_unique_scalar v irr nz span closed (A i) (B i) (same i)
  unfold pointPairTests
  rw [thetaTests_level c one _ a x d hr (fun i j => hz j i) (fun i j => w j i)
    (fun i j => hw j i) (fun i => by rw [entries]; exact (A i).isUnit) ?_]
  · exact forall_comm
  intro i j
  rw [entries,entries,ht,ht,smul_mul_assoc,mul_smul_comm,
    dual_commutation _ _ _ _ _ (dual j) (dual i) (comm j i),
    smul_mul_assoc,mul_smul_comm]
  simp only [smul_smul]
  congr 1
  ring
end Q473Plus.Effect.Atlas
