import Mathlib

namespace Q473Plus.Effect.RankTables
open Matrix Module

theorem ortho_betti {R U : Type} [Ring R] [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}
    (u : Basis (Fin n) ℝ U) (a : R →+* Module.End ℝ U)
    (faithful : Function.Injective a)
    (rosati : ∀ x v w, inner ℝ (a x v) w = inner ℝ v (a (star x) w)) :
    ∃ (w : Basis (Fin n) ℝ U) (f : R →ₐ[ℚ] Matrix (Fin n) (Fin n) ℝ),
      Function.Injective f ∧ (∀ x, f (star x) = (f x)ᴴ) ∧
      ∀ x, f x = LinearMap.toMatrix w w (a x) := by
  letI : FiniteDimensional ℝ U := Module.Finite.of_basis u
  let b := (stdOrthonormalBasis ℝ U).reindex
    (finCongr (show finrank ℝ U = n by rw [finrank_eq_card_basis u,Fintype.card_fin]))
  let g := (LinearMap.toMatrixAlgEquiv b.toBasis).toRingEquiv.toRingHom.comp a
  let f : R →ₐ[ℚ] Matrix (Fin n) (Fin n) ℝ := {
    __ := g
    commutes' := by
      intro q
      change g (algebraMap ℚ R q) = _
      rw [Algebra.algebraMap_eq_smul_one,map_rat_smul,map_one,Algebra.algebraMap_eq_smul_one] }
  refine ⟨b.toBasis,f,(LinearMap.toMatrixAlgEquiv b.toBasis).injective.comp faithful,?_,fun _ => rfl⟩
  intro x
  change LinearMap.toMatrix b.toBasis b.toBasis (a (star x)) =
    (LinearMap.toMatrix b.toBasis b.toBasis (a x))ᴴ
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]
  rw [← rosati,real_inner_comm]

end Q473Plus.Effect.RankTables
