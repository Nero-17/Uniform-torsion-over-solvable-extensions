import Q473Plus.Effect.MatrixTest
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r N : ℕ}

def thetaTest (one z : R) (a b : Fin r → Fin r → I) : Test R I :=
  matrixAll one fun i => matrixAll one fun j =>
    .zero (.sub (matrixSum one fun l => .mul (.var (a i l)) (.var (b l j)))
      (.mul (.mul (.coeff z) (.coeff z))
        (matrixSum one fun l => .mul (.var (b i l)) (.var (a l j)))))

theorem thetaTest_spec (c : R → k) (one z : R) (a b : Fin r → Fin r → I) (x : I → Ω) :
    (thetaTest one z a b).holds c x ↔
      (Matrix.of fun i j => x (a i j)) * (Matrix.of fun i j => x (b i j)) =
      (algebraMap k Ω (c z))^2 • ((Matrix.of fun i j => x (b i j)) *
        (Matrix.of fun i j => x (a i j))) := by
  rw [thetaTest,matrixAll_spec,← Matrix.ext_iff]
  apply forall_congr'
  intro i
  rw [matrixAll_spec]
  apply forall_congr'
  intro j
  rw [Test.holds, Formula.poly, map_sub, sub_eq_zero, matrixSum_spec, Formula.poly,
    map_mul, matrixSum_spec]
  simp [Matrix.mul_apply,Formula.poly,pow_two]

theorem odd_square_inj (hn : Odd N) {u v : Ω} (hu : u^N = 1) (hv : v^N = 1)
    (eq : u^2 = v^2) : u = v := by
  obtain ⟨m,rfl⟩ := hn
  have h : u^(2*m+2) = v^(2*m+2) := by rw [pow_add,pow_add,pow_mul,pow_mul,eq]
  rw [pow_succ u (2*m+1),pow_succ v (2*m+1),hu,hv,one_mul,one_mul] at h
  exact h

theorem thetaTest_pairing (c : R → k) (one z : R) (a b : Fin r → Fin r → I) (x : I → Ω)
    (hn : Odd N) (hz : c z ^ N = 1) (w : Ω) (hw : w ^ N = 1)
    (nonzero : (Matrix.of fun i j => x (b i j)) * (Matrix.of fun i j => x (a i j)) ≠ 0)
    (comm : (Matrix.of fun i j => x (a i j)) * (Matrix.of fun i j => x (b i j)) =
      w^2 • ((Matrix.of fun i j => x (b i j)) * (Matrix.of fun i j => x (a i j)))) :
    (thetaTest one z a b).holds c x ↔ w = algebraMap k Ω (c z) := by
  rw [thetaTest_spec,comm]
  constructor
  · intro h
    exact odd_square_inj hn hw (by rw [← map_pow,hz,map_one]) (smul_left_injective Ω nonzero h)
  · intro h
    rw [h]
end Q473Plus.Effect.Atlas
