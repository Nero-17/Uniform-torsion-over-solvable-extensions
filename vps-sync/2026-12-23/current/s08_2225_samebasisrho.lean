import s08_2225_restrictliecoords
import s08_2225_subspacebasis

namespace Q473.SameBasis2225
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem same_basis_rho
    (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] {J D I : Type*}
    [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
    [LieRingModule L (J → K)] [LieModule K L (J → K)]
    (N : ℕ) (v : J → K) (hv : v ≠ 0)
    (hkill : ∀ z ∈ derivedSeries K L N, ⁅z, v⁆ = 0)
    (b : Module.Basis D K ↥(LieSubmodule.lieSpan K L ({v} : Set (J → K))))
    (x : I → L) (A : I → Matrix J J K)
    (hA : ∀ i, ∀ y : J → K, (A i).mulVec y = ⁅x i, y⁆) :
    let C := LieSubmodule.lieSpan K L ({v} : Set (J → K))
    let valid := fun (P : Matrix J D K) (Q : Matrix D J K) (B : I → Matrix D D K) =>
      Q * P = 1 ∧ (∀ i, A i * P = P * B i) ∧
        ∀ y : D → K, P.mulVec y = ((∑ d, y d • b d : C) : J → K)
    ∃ (ρ : L →ₗ⁅K⁆ Matrix D D K) (u : C),
      u.val = v ∧
      (∀ z : L, ∀ w : C, (ρ z).mulVec (b.equivFun w) = b.equivFun ⁅z, w⁆) ∧
      b.equivFun u ≠ 0 ∧
      (∀ z ∈ derivedSeries K L N, (ρ z).mulVec (b.equivFun u) = 0) ∧
      (∃ P Q B, valid P Q B) ∧
      ∀ P Q B, valid P Q B → ∀ i, B i = ρ (x i) := by
  intro C valid
  obtain ⟨ρ, u, hu, act, hn, hk⟩ :=
    Q473.RestrictLieCoords2225.cyclic_coordinates K L N v hv hkill b
  have stable : ∀ i, ∀ y ∈ C.toSubmodule, (A i).mulVec y ∈ C.toSubmodule := by
    intro i y hy
    rw [hA]
    exact (⁅x i, (⟨y, hy⟩ : C)⁆ : C).property
  refine ⟨ρ, u, hu, act, hn, hk,
    Q473.S08.SubspaceBasis.invariant_coordinates A C.toSubmodule b stable, ?_⟩
  intro P Q B h i
  obtain ⟨left, inter, coord⟩ := h
  have expand (w : C) : P.mulVec (b.equivFun w) = w.val := by
    rw [coord, ← b.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
  have compat : A i * P = P * ρ (x i) := by
    apply Matrix.ext_of_mulVec_single
    intro d
    obtain ⟨w, hw⟩ := b.equivFun.surjective (Pi.single d 1)
    rw [← hw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      act, expand, expand, hA] <;> rfl
  calc
    B i = Q * (P * B i) := by rw [← Matrix.mul_assoc, left, Matrix.one_mul]
    _ = Q * (P * ρ (x i)) := by rw [← inter i, compat]
    _ = ρ (x i) := by rw [← Matrix.mul_assoc, left, Matrix.one_mul]

#print axioms same_basis_rho
end Q473.SameBasis2225
