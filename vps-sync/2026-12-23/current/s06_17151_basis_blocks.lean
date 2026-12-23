import Mathlib

noncomputable section
open scoped Classical

namespace Q473.BasisBlocks17151

variable {I C A R : Type*} [Fintype I] [AddCommGroup A] [Module ℚ A]
    [Ring R] [Algebra ℚ R] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (e : A ≃ₗ[ℚ] ((i : I) → V i)) (b : ∀ i, Module.Basis (J i) ℚ (V i))
    (ρ : R →ₐ[ℚ] Module.End ℚ A)

def adapted : Module.Basis (Σ i, J i) ℚ A := (Pi.basis b).map e.symm

theorem adapted_single (j : Σ i, J i) :
    e (adapted e b j) = Pi.single j.1 (b j.1 j.2) := by
  rw [adapted, Module.Basis.map_apply, e.apply_symm_apply, Pi.basis_apply]

theorem adapted_repr (a : A) (i : Σ k, J k) :
    (adapted e b).repr a i = (b i.1).repr (e a i.1) i.2 := by
  rw [adapted, Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]

def matrixRep : R →ₐ[ℚ] Matrix (Σ i, J i) (Σ i, J i) ℚ :=
  (LinearMap.toMatrixAlgEquiv (adapted e b)).toAlgHom.comp ρ

theorem matrix_entry (r : R) (i j : Σ k, J k) :
    matrixRep e b ρ r i j =
      (b i.1).repr (e (ρ r (adapted e b j)) i.1) i.2 := by
  change LinearMap.toMatrixAlgEquiv (adapted e b) (ρ r) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, adapted_repr]

theorem basis_blocks (l : I → C)
    (preserves : ∀ r : R, ∀ c : C, ∀ a : A, (∀ i, l i ≠ c → e a i = 0) →
      ∀ j, l j ≠ c → e (ρ r a) j = 0) :
    ∀ (r : R) (i j : Σ k, J k), l i.1 ≠ l j.1 → matrixRep e b ρ r i j = 0 := by
  intro r i j hij
  have supp (k : I) (hk : l k ≠ l j.1) : e (adapted e b j) k = 0 := by
    rw [adapted_single]
    exact Pi.single_eq_of_ne (fun h => hk (congrArg l h)) _
  rw [matrix_entry, preserves r (l j.1) (adapted e b j) supp i.1 hij,
    map_zero, Finsupp.zero_apply]

end Q473.BasisBlocks17151
