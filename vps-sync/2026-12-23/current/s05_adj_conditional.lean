import Mathlib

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
