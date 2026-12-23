import Mathlib
namespace ComposeD5

namespace Q473.Adjoint1312

open CategoryTheory

-- In the category over K the principal polarisation is an isomorphism.
-- The dual endomorphism and both arrows of this isomorphism are over K.
def rosatiOverBase {C : Type*} [Category C] {X Xdual : C}
    (pol : X ≅ Xdual) (dual : (X ⟶ X) → (Xdual ⟶ Xdual))
    (u : X ⟶ X) : X ⟶ X :=
  pol.hom ≫ dual u ≫ pol.inv

section Periods

-- Use R = ℤ for the period lattice and R = ℝ for real homology.
-- Contraction is in the second slot throughout.
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def riemann (pol : V ≃ₗ[R] Module.Dual R V) (x y : V) : R := pol y x

def mixed (ψ : V → V → R) (p q : V × V) : R :=
  ψ (p.1 + p.2) (q.1 + q.2) - ψ p.1 q.1 - ψ p.2 q.2

def poincare (x : V) (φ : Module.Dual R V) : R := φ x

theorem mixed_contraction (pol : V ≃ₗ[R] Module.Dual R V) (x y : V) :
    mixed (riemann pol) (x, 0) (0, y) = poincare x (pol y) := by
  simp [mixed, riemann, poincare]

theorem identify_contraction (ψ : V → V → R)
    (pol : V ≃ₗ[R] Module.Dual R V)
    (first : ∀ y, ψ 0 y = 0) (second : ∀ x, ψ x 0 = 0)
    (normalized : ∀ x y, mixed ψ (x, 0) (0, y) = poincare x (pol y)) :
    ψ = riemann pol := by
  funext x y
  simpa [mixed, first, second, poincare, riemann] using normalized x y

def pullback (u : V →ₗ[R] V) : Module.Dual R V →ₗ[R] Module.Dual R V where
  toFun φ := φ.comp u
  map_add' := by intro φ χ; ext x; rfl
  map_smul' := by intro a φ; ext x; rfl

def rosati (pol : V ≃ₗ[R] Module.Dual R V) (u : V →ₗ[R] V) : V →ₗ[R] V :=
  pol.symm.toLinearMap.comp ((pullback u).comp pol.toLinearMap)

theorem polarised_pullback (pol : V ≃ₗ[R] Module.Dual R V)
    (u : V →ₗ[R] V) (y : V) :
    pol (rosati pol u y) = pullback u (pol y) := by
  exact pol.apply_symm_apply (pullback u (pol y))

theorem adjoint (pol : V ≃ₗ[R] Module.Dual R V)
    (u : V →ₗ[R] V) (x y : V) :
    riemann pol (u x) y = riemann pol x (rosati pol u y) := by
  exact congrArg (fun φ : Module.Dual R V => φ x) (polarised_pullback pol u y).symm

theorem metric_adjoint (pol : V ≃ₗ[R] Module.Dual R V)
    (u J : V →ₗ[R] V) (complexLinear : ∀ x, J (u x) = u (J x)) (x y : V) :
    riemann pol (u x) y = riemann pol x (rosati pol u y) ∧
    riemann pol (J (u x)) y = riemann pol (J x) (rosati pol u y) := by
  refine ⟨adjoint pol u x y, ?_⟩
  rw [complexLinear]
  exact adjoint pol u (J x) y

end Periods
end Q473.Adjoint1312

namespace Q473Plus.Norm1312

open Matrix

theorem tracePair {E : Type*} [Ring E] (m : ℕ)
    (adj : E → E)
    (A : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℤ)
    (R : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (faithful : Function.Injective R)
    (P Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (inv : Q * P = 1)
    (basis : ∀ x, R x = P * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (orth : ∀ x, R (adj x) = (R x)ᵀ) :
    (∀ x y, trace (R (adj x) * R y) = (trace (A (adj x) * A y) : ℤ) • (1 : ℝ)) ∧
    (∀ x : E, x ≠ 0 → 0 < trace (R (adj x) * R x)) ∧
    trace (R (adj 1) * R 1) = (2 : ℝ) * m := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [← map_mul, ← map_mul, basis, Matrix.trace_mul_comm, ← mul_assoc, inv, one_mul]
    simp [Matrix.trace, Matrix.diag_apply]
  · intro x hx
    have exists_entry : ∃ i j, R x i j ≠ 0 := by
      by_contra! h
      apply hx
      apply faithful
      rw [map_zero]
      ext i j
      exact h i j
    obtain ⟨i, j, hij⟩ := exists_entry
    rw [orth]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => mul_self_nonneg _))
    refine ⟨j, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos' (fun b _ => mul_self_nonneg _)
    exact ⟨i, Finset.mem_univ _, mul_self_pos.mpr hij⟩
  · rw [orth]
    simp [Matrix.trace]

end Q473Plus.Norm1312

namespace Q473.CE74.Norm1312
variable {ι : Type*} [Fintype ι]

noncomputable def energy (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem energy_mul (A B : Matrix ι ι ℝ) :
    energy (A * B) ≤ energy A * energy B := by
  calc
    energy (A * B) ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * (∑ k, B k j ^ 2) := by
      unfold energy
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = energy A * energy B := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      unfold energy
      congr 1
      exact Finset.sum_comm

/-- The ordered orthogonal sum has four rows and four columns of blocks. -/
theorem energy_blocks (M : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ) :
    energy M = ∑ a : Fin 4, ∑ b : Fin 4,
      energy (M.submatrix (fun i : ι => (a,i)) (fun j : ι => (b,j))) := by
  simp only [energy, Fintype.sum_prod_type, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

theorem energy_directSum (A : Fin 4 → Matrix ι ι ℝ) :
    energy (Matrix.of fun i j : Fin 4 × ι =>
      if i.1 = j.1 then A i.1 i.2 j.2 else (0 : ℝ)) = ∑ a, energy (A a) := by
  simp [energy, Fintype.sum_prod_type]

end Q473.CE74.Norm1312

open Matrix Q473.Adjoint1312 Q473.CE74.Norm1312 Q473Plus.Norm1312

variable {E V : Type*} [Ring E] [AddCommGroup V] [Module ℝ V]

theorem adjProjection (pol : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (U : E → V →ₗ[ℝ] V) (J : V →ₗ[ℝ] V) (starE : E → E)
    (dual : ∀ x y, pol (U (starE x) y) = pullback (U x) (pol y))
    (linear : ∀ x y, J (U x y) = U x (J y)) :
    ∀ x a b, riemann pol (U x a) b = riemann pol a (U (starE x) b) ∧
      riemann pol (J (U x a)) b = riemann pol (J a) (U (starE x) b) := by
  intro x a b
  have h : U (starE x) b = rosati pol (U x) b :=
    pol.injective ((dual x b).trans (polarised_pullback pol (U x) b).symm)
  rw [h]
  exact metric_adjoint pol (U x) J (linear x) a b

theorem normProjection (pol : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (U : E → V →ₗ[ℝ] V) (J : V →ₗ[ℝ] V) (starE : E → E)
    (dual : ∀ x y, pol (U (starE x) y) = pullback (U x) (pol y))
    (linear : ∀ x y, J (U x y) = U x (J y))
    (m : ℕ) (e : Fin (2*m) → V)
    (A : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℤ)
    (R : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (faithful : Function.Injective R)
    (P Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (inv : Q * P = 1)
    (basis : ∀ x, R x = P * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (symm : ∀ a b, riemann pol (J a) b = riemann pol (J b) a)
    (coord : ∀ x i j, R x i j = riemann pol (J (U x (e j))) (e i)) :
    (∀ x y, trace (R (starE x) * R y) = (trace (A (starE x) * A y) : ℤ) • (1 : ℝ)) ∧
    (∀ x : E, x ≠ 0 → 0 < trace (R (starE x) * R x)) ∧
    (∀ x y, Real.sqrt (trace (R (starE (x*y)) * R (x*y))) ≤
      Real.sqrt (trace (R (starE x) * R x)) * Real.sqrt (trace (R (starE y) * R y))) ∧
    Real.sqrt (trace (R (starE 1) * R 1)) = Real.sqrt ((2 : ℝ) * m) := by
  have adj := adjProjection pol U J starE dual linear
  have orth : ∀ x, R (starE x) = (R x)ᵀ := by
    intro x
    ext i j
    rw [Matrix.transpose_apply, coord, coord, symm (U (starE x) (e j)) (e i)]
    exact (adj x (e i) (e j)).2.symm
  obtain ⟨hi, hp, hu⟩ := tracePair m starE A R faithful P Q inv basis orth
  refine ⟨hi, hp, ?_, congrArg Real.sqrt hu⟩
  have eq : ∀ x, trace (R (starE x) * R x) = energy (R x) := by
    intro x
    rw [orth]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, energy, pow_two]
    exact Finset.sum_comm
  intro x y
  rw [eq, eq, eq, map_mul]
  have hn : 0 ≤ energy (R x) := by
    unfold energy
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← Real.sqrt_mul hn]
  exact Real.sqrt_le_sqrt (energy_mul (R x) (R y))

end ComposeD5
