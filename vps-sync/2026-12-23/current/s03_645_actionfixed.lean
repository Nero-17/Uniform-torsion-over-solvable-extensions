import Q473Plus.Surface.Bracket
import s03_645_linear6
import s03_645_semi4

open Q473Plus.Surface Matrix
namespace Q473.ActionFixed645

noncomputable section
variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]
local notation "ι" => algebraMap R E

def encode (ω : E) (X : Fin 4 → R) : E × E :=
  (ι (X 0) + ι (X 2) * ω, ι (X 1) + ι (X 3) * ω)

private theorem six_apply (p : R) (u ω : E) (N L : ℕ) (v : Fin 6 → R) (x : E × E) :
    LinearSix.linearSix p u ω N L v x = LinearSix.act p u ω N L v x := rfl

private theorem four_apply (σ : E ≃+* E) (ω : E) (p : R) (L : ℕ)
    (v : Fin 4 → R) (x : E × E) :
    S03Semi4.coeff σ ω p L v x = S03Semi4.act σ ω p L v x := rfl

set_option maxHeartbeats 3000000 in
theorem linear_fixed (p D a b : R) (u ω : E) (N L : ℕ)
    (hw : ω ^ 2 = ι D) (hu : u ^ N = ι a + ι b * ω)
    (x X₁ y Y₁ z Z₁ : R) (X : Fin 4 → R) :
    encode ω ((linMat D a b x y z +
      linMat D (D*b*(p^L)^2) (a*(p^L)^2) X₁ Y₁ Z₁) *ᵥ X) =
    LinearSix.linearSix p u ω N L ![x, X₁, y, Y₁, z, Z₁] (encode ω X) := by
  have hp : (ι p)^(2*L) = ((ι p)^L)^2 := by rw [Nat.mul_comm 2 L, pow_mul]
  rw [six_apply]
  apply Prod.ext <;>
    simp [encode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, linMat,
      LinearSix.act, LinearSix.entry, hu, hp, ← hw] <;> ring

set_option maxHeartbeats 2000000 in
theorem semi_fixed (p D : R) (ω : E) (σ : E ≃+* E) (L : ℕ)
    (hw : ω ^ 2 = ι D) (hσ : σ ω = -ω) (hf : ∀ r : R, σ (ι r) = ι r)
    (i j k s : R) (X : Fin 4 → R) :
    encode ω (((p^L) • semiMat D i j k (p*s)) *ᵥ X) =
    S03Semi4.coeff σ ω p L ![i, j, k, s] (encode ω X) := by
  rw [four_apply]
  apply Prod.ext <;>
    simp [encode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, semiMat,
      smul_eq_mul, S03Semi4.act, hσ, hf, ← hw] <;> ring

end
end Q473.ActionFixed645
